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

public import Papers.arxiv_1907_07470.CenterVariational
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact


/-!
# Center-Case Second-Order Jet and Uniform Trapping (`arXiv:1907.07470`)

This module establishes the third-order calculus utilities, exact second-order Taylor jet of
`centerH` along parameter rays at $\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$, and uniform
compact trapping on $[T_0, +\infty)$ with $C^3$ derivative bounds used in the proof of Theorem 2
(`theo:center`, `main.tex:663-665`, Appendix `main.tex:876-1091`).

## Main declarations

* `Papers.arxiv_1907_07470.centerH_ray_taylor_jet`: exact value, first derivative, and second
  derivative of $t \mapsto H(u(\eta_0 + t v, \tau), \eta_0 + t v)$ at $t = 0$.
* `Papers.arxiv_1907_07470.center_uniform_trapping`: uniform compact trapping near
  $(\pi, \kappa_0, 0)$ with simultaneous $C^3$ bounds on `centerField` and `centerHFactor`.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology Set

/-! ### 1. Private Calculus, Taylor Remainder, and Higher-Derivative Helpers -/

/-- Second-order Taylor remainder bound on `[0, 1]` from a uniform bound on the third
derivative. -/
theorem abs_sub_quad_le_of_iteratedDeriv3_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (3 : ℕ) f t)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 3 f t| ≤ M) :
    |f 1 - (1 / 2 : ℝ) * iteratedDeriv 2 f 0| ≤ M := by
  let c2 : ℝ := iteratedDeriv 2 f 0
  let h : ℝ → ℝ := fun t ↦ f t - (1 / 2 : ℝ) * c2 * t ^ 2
  have hh_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (3 : ℕ) h t := fun t ht ↦
    (hf t ht).sub ((contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hh0 : h 0 = 0 := by simp [h, hf0]
  have hh1_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv h t = deriv f t - c2 * t := fun t ht ↦ by
    have hd1 := ((hf t ht).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * c2 * s ^ 2) (c2 * t) t :=
      (((hasDerivAt_id' t).pow 2).const_mul ((1 / 2 : ℝ) * c2)).congr_deriv (by ring)
    exact (hd1.sub hd2).deriv
  have hh1_0 : deriv h 0 = 0 := by rw [hh1_eq 0 ⟨le_rfl, zero_le_one⟩, hf1]; ring
  have hh2_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 h t = iteratedDeriv 2 f t - c2 := by
    intro t ht
    have hev : ∀ᶠ s in 𝓝 t, deriv h s = deriv f s - c2 * s := by
      filter_upwards [(hf t ht).eventually (by simp)] with s hfs
      have hd1 := (hfs.differentiableAt (by simp)).hasDerivAt
      have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * c2 * u ^ 2) (c2 * s) s :=
        (((hasDerivAt_id' s).pow 2).const_mul ((1 / 2 : ℝ) * c2)).congr_deriv (by ring)
      exact (hd1.sub hd2).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 := (((hf t ht).derivWithin (m := 2) (by norm_cast)).differentiableAt
      (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ c2 * s) c2 t := by
      simpa using (hasDerivAt_id t).const_mul c2
    exact ((hd1.sub hd2).congr_of_eventuallyEq hev).deriv
  have hh2_0 : iteratedDeriv 2 h 0 = 0 := by
    rw [hh2_eq 0 ⟨le_rfl, zero_le_one⟩]; simp [c2]
  have hh3_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 3 h t = iteratedDeriv 3 f t := by
    intro t ht
    have hev : ∀ᶠ s in 𝓝 t, iteratedDeriv 2 h s = iteratedDeriv 2 f s - c2 := by
      filter_upwards [(hf t ht).eventually (by simp)] with s hfs
      have hev1 : ∀ᶠ u in 𝓝 s, deriv h u = deriv f u - c2 * u := by
        filter_upwards [hfs.eventually (by simp)] with u hfu
        have hd1 := (hfu.differentiableAt (by simp)).hasDerivAt
        have hd2 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * c2 * w ^ 2) (c2 * u) u :=
          (((hasDerivAt_id' u).pow 2).const_mul ((1 / 2 : ℝ) * c2)).congr_deriv (by ring)
        exact (hd1.sub hd2).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 := ((hfs.derivWithin (m := 2) (by norm_cast)).differentiableAt
        (by simp)).hasDerivAt
      have hd2 : HasDerivAt (fun u : ℝ ↦ c2 * u) c2 s := by
        simpa using (hasDerivAt_id s).const_mul c2
      exact ((hd1.sub hd2).congr_of_eventuallyEq hev1).deriv
    rw [iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 2)]
    have h2_cd : ContDiffAt ℝ (1 : ℕ) (iteratedDeriv 2 f) t := by
      have h2eq : iteratedDeriv 2 f = deriv (deriv f) :=
        funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2eq]
      exact ((hf t ht).derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1) (by norm_cast)
    have hd1 := (h2_cd.differentiableAt (by simp)).hasDerivAt
    exact ((hd1.sub_const c2).congr_of_eventuallyEq hev).deriv
  have hd_h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (iteratedDeriv 2 h) (iteratedDeriv 3 h t) (Set.Icc 0 1) t := by
    intro t ht
    have h2eq : iteratedDeriv 2 h = deriv (deriv h) :=
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h2_cd : ContDiffAt ℝ (1 : ℕ) (iteratedDeriv 2 h) t := by
      rw [h2eq]
      exact ((hh_cd t ht).derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1) (by norm_cast)
    rw [iteratedDeriv_succ (n := 2)]
    exact (h2_cd.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
  have h2_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 h t| ≤ M := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := iteratedDeriv 2 h) (f' := iteratedDeriv 3 h) (s := Set.Icc 0 1) (C := M)
      hd_h2 (fun s hs ↦ by rw [Real.norm_eq_abs, hh3_eq s hs]; exact hbd s hs)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [hh2_0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
    exact hmv.trans (mul_le_of_le_one_right hM ht.2)
  have hd_h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (deriv h) (iteratedDeriv 2 h t) (Set.Icc 0 1) t := by
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hh_cd t ht).derivWithin (m := 2) (by norm_cast)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
  have h1_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv h t| ≤ M := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv h) (f' := iteratedDeriv 2 h) (s := Set.Icc 0 1) (C := M)
      hd_h1 (fun s hs ↦ by rw [Real.norm_eq_abs]; exact h2_bd s hs)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [hh1_0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
    exact hmv.trans (mul_le_of_le_one_right hM ht.2)
  have hd_h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h (deriv h t) (Set.Icc 0 1) t :=
    fun t ht ↦ ((hh_cd t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt
  have h0_bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := deriv h) (s := Set.Icc 0 1) (C := M)
    hd_h0 (fun s hs ↦ by rw [Real.norm_eq_abs]; exact h1_bd s hs)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [h, hh0, hf0, c2, Real.norm_eq_abs] using h0_bd

/-- Product rule for the third iterated derivative of a product of real-valued `C^3` functions. -/
theorem iteratedDeriv3_mul {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (3 : ℕ) f t) (hg : ContDiffAt ℝ (3 : ℕ) g t) :
    iteratedDeriv 3 (fun s ↦ f s * g s) t =
      iteratedDeriv 3 f t * g t + 3 * iteratedDeriv 2 f t * deriv g t +
        3 * deriv f t * iteratedDeriv 2 g t + f t * iteratedDeriv 3 g t := by
  have h1_ev : ∀ᶠ s in 𝓝 t,
      deriv (fun u ↦ f u * g u) s = deriv f s * g s + f s * deriv g s := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with s hfs hgs
    exact ((hfs.differentiableAt (by simp)).hasDerivAt.mul
      (hgs.differentiableAt (by simp)).hasDerivAt).deriv
  have h2_ev : ∀ᶠ s in 𝓝 t,
      iteratedDeriv 2 (fun u ↦ f u * g u) s =
        iteratedDeriv 2 f s * g s + 2 * deriv f s * deriv g s + f s * iteratedDeriv 2 g s := by
    filter_upwards [h1_ev.eventually_nhds, hf.eventually (by simp),
      hg.eventually (by simp)] with s h1s hfs hgs
    have hf1 := (hfs.differentiableAt (by simp)).hasDerivAt
    have hg1 := (hgs.differentiableAt (by simp)).hasDerivAt
    have hf2 := ((hfs.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
    have hg2 := ((hgs.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hf2.mul hg1).add (hf1.mul hg2)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq h1s).deriv
  have hf1 := (hf.differentiableAt (by simp)).hasDerivAt
  have hg1 := (hg.differentiableAt (by simp)).hasDerivAt
  have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hg.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hf3 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f t) t := by
    have heq : iteratedDeriv 2 f = deriv (deriv f) :=
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ (n := 2), heq]
    exact (((hf.derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hg3 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g t) t := by
    have heq : iteratedDeriv 2 g = deriv (deriv g) :=
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ (n := 2), heq]
    exact (((hg.derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ (n := 2)]
  have hd := (((hf3.mul hg1).add ((hf2.const_mul 2).mul hg2)).add
    (hf1.mul hg3)).congr_of_eventuallyEq h2_ev
  exact hd.deriv.trans (by ring)

/-- First, second, and third derivatives of `s ↦ 1 + cos (θ s)`. -/
theorem iteratedDeriv123_one_add_cos {θ : ℝ → ℝ} {t : ℝ}
    (hθ : ContDiffAt ℝ (3 : ℕ) θ t) :
    deriv (fun s ↦ 1 + Real.cos (θ s)) t = -Real.sin (θ t) * deriv θ t ∧
    iteratedDeriv 2 (fun s ↦ 1 + Real.cos (θ s)) t =
      -Real.cos (θ t) * deriv θ t ^ 2 - Real.sin (θ t) * iteratedDeriv 2 θ t ∧
    iteratedDeriv 3 (fun s ↦ 1 + Real.cos (θ s)) t =
      Real.sin (θ t) * deriv θ t ^ 3 - 3 * Real.cos (θ t) * deriv θ t * iteratedDeriv 2 θ t -
        Real.sin (θ t) * iteratedDeriv 3 θ t := by
  have h1_ev : ∀ᶠ s in 𝓝 t,
      deriv (fun u ↦ 1 + Real.cos (θ u)) s = -Real.sin (θ s) * deriv θ s := by
    filter_upwards [hθ.eventually (by simp)] with s hθs
    exact ((hθs.differentiableAt (by simp)).hasDerivAt.cos.const_add 1).deriv
  have h2_ev : ∀ᶠ s in 𝓝 t,
      iteratedDeriv 2 (fun u ↦ 1 + Real.cos (θ u)) s =
        -Real.cos (θ s) * deriv θ s ^ 2 - Real.sin (θ s) * iteratedDeriv 2 θ s := by
    filter_upwards [h1_ev.eventually_nhds, hθ.eventually (by simp)] with s h1s hθs
    have hθ1 := (hθs.differentiableAt (by simp)).hasDerivAt
    have hθ2 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hθs.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hθ1.sin.neg.mul hθ2).congr_deriv (by
      simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq h1s).deriv
  have hθ1 := (hθ.differentiableAt (by simp)).hasDerivAt
  have hθ2 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hθ.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  have hθ3 : HasDerivAt (iteratedDeriv 2 θ) (iteratedDeriv 3 θ t) t := by
    have heq : iteratedDeriv 2 θ = deriv (deriv θ) :=
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_succ (n := 2), heq]
    exact (((hθ.derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  refine ⟨h1_ev.self_of_nhds, h2_ev.self_of_nhds, ?_⟩
  rw [iteratedDeriv_succ (n := 2)]
  have hd := ((hθ1.cos.neg.mul (hθ2.pow 2)).sub (hθ1.sin.mul hθ3)).congr_of_eventuallyEq h2_ev
  exact hd.deriv.trans (by simp only [Pi.neg_apply, Pi.pow_apply]; ring)

/-- Schwarz symmetry for the first three `t`-derivatives of a `C^5` bivariate function `F(τ, t)`. -/
theorem hasDerivAt_iteratedDeriv_snd_123
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {τ t₀ : ℝ} (hF : ContDiffAt ℝ (5 : ℕ) F (τ, t₀)) :
    HasDerivAt (fun τ' ↦ deriv (fun t ↦ F (τ', t)) t₀)
      (deriv (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) t₀) τ ∧
    HasDerivAt (fun τ' ↦ iteratedDeriv 2 (fun t ↦ F (τ', t)) t₀)
      (iteratedDeriv 2 (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) t₀) τ ∧
    HasDerivAt (fun τ' ↦ iteratedDeriv 3 (fun t ↦ F (τ', t)) t₀)
      (iteratedDeriv 3 (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) t₀) τ := by
  have hF2_cd : ContDiffAt ℝ (2 : ℕ) F (τ, t₀) := hF.of_le (by norm_cast)
  have hF1 : ContDiffAt ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun t ↦ F (p.1, t)) p.2) (τ, t₀) :=
    contDiffAt_deriv_snd (n := 4) hF
  have hF2 : ContDiffAt ℝ (3 : ℕ)
      (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun t ↦ F (p.1, t)) p.2) (τ, t₀) := by
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun t ↦ F (p.1, t)) p.2) =
        (fun p : ℝ × ℝ ↦ deriv (fun t ↦ deriv (fun s ↦ F (p.1, s)) t) p.2) := by
      funext p; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]; exact contDiffAt_deriv_snd (n := 3) hF1
  have h1 := hasDerivAt_deriv_snd hF2_cd
  have h2_raw := hasDerivAt_deriv_snd (F := fun p : ℝ × ℝ ↦ deriv (fun t ↦ F (p.1, t)) p.2)
    (hF1.of_le (by norm_cast))
  have h2_lhs : (fun τ' ↦ iteratedDeriv 2 (fun t ↦ F (τ', t)) t₀) =
      (fun τ' ↦ deriv (fun t ↦ deriv (fun s ↦ F (τ', s)) t) t₀) :=
    funext fun τ' ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1_ev : (fun t ↦ deriv (fun τ' ↦ deriv (fun s ↦ F (τ', s)) t) τ) =ᶠ[𝓝 t₀]
      (fun t ↦ deriv (fun s ↦ deriv (fun τ' ↦ F (τ', s)) τ) t) := by
    have hF_ev := ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
      (hF2_cd.eventually (by simp))
    exact hF_ev.mono fun t ht ↦ (hasDerivAt_deriv_snd ht).deriv
  have h2 : HasDerivAt (fun τ' ↦ iteratedDeriv 2 (fun t ↦ F (τ', t)) t₀)
      (iteratedDeriv 2 (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) t₀) τ := by
    rw [h2_lhs, iteratedDeriv_succ, iteratedDeriv_one]
    rwa [h1_ev.deriv_eq] at h2_raw
  have h3_raw := hasDerivAt_deriv_snd
    (F := fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun t ↦ F (p.1, t)) p.2) (hF2.of_le (by norm_cast))
  have h3_lhs : (fun τ' ↦ iteratedDeriv 3 (fun t ↦ F (τ', t)) t₀) =
      (fun τ' ↦ deriv (fun t ↦ iteratedDeriv 2 (fun s ↦ F (τ', s)) t) t₀) :=
    funext fun τ' ↦ by rw [iteratedDeriv_succ (n := 2)]
  have h2_ev : (fun t ↦ deriv (fun τ' ↦ iteratedDeriv 2 (fun s ↦ F (τ', s)) t) τ) =ᶠ[𝓝 t₀]
      (fun t ↦ iteratedDeriv 2 (fun s ↦ deriv (fun τ' ↦ F (τ', s)) τ) t) := by
    have hF_ev := ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
      (hF.eventually (by simp))
    refine hF_ev.mono fun t ht ↦ ?_
    have ht1 : ContDiffAt ℝ (4 : ℕ) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (p.1, s)) p.2) (τ, t) :=
      contDiffAt_deriv_snd (n := 4) ht
    have ht2 := hasDerivAt_deriv_snd (F := fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (p.1, s)) p.2)
      (ht1.of_le (by norm_cast))
    have ht1_ev : (fun s ↦ deriv (fun τ' ↦ deriv (fun w ↦ F (τ', w)) s) τ) =ᶠ[𝓝 t]
        (fun s ↦ deriv (fun w ↦ deriv (fun τ' ↦ F (τ', w)) τ) s) := by
      have ht_ev := ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
        ((ht.of_le (m := (2 : ℕ)) (by norm_cast)).eventually (by simp))
      exact ht_ev.mono fun s hs ↦ (hasDerivAt_deriv_snd hs).deriv
    have hEq : (fun τ' ↦ iteratedDeriv 2 (fun s ↦ F (τ', s)) t) =
        (fun τ' ↦ deriv (fun s ↦ deriv (fun w ↦ F (τ', w)) s) t) :=
      funext fun τ' ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only
    rw [hEq, iteratedDeriv_succ, iteratedDeriv_one, ← ht1_ev.deriv_eq]
    exact ht2.deriv
  have h3 : HasDerivAt (fun τ' ↦ iteratedDeriv 3 (fun t ↦ F (τ', t)) t₀)
      (iteratedDeriv 3 (fun t ↦ deriv (fun τ' ↦ F (τ', t)) τ) t₀) τ := by
    rw [h3_lhs, iteratedDeriv_succ (n := 2)]
    rwa [h2_ev.deriv_eq] at h3_raw
  exact ⟨h1, h2, h3⟩

/-- Elementary trigonometric bound `|1 + cos θ| ≤ (π - θ)^2` for all `θ : ℝ`. -/
theorem abs_one_add_cos_le_sq (θ : ℝ) : |1 + Real.cos θ| ≤ (Real.pi - θ) ^ 2 := by
  have h1 : 1 + Real.cos θ = 2 * Real.sin ((Real.pi - θ) / 2) ^ 2 := by
    have hcos : Real.cos θ = -Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; ring
    have h2 := Real.cos_two_mul ((Real.pi - θ) / 2)
    have hcs := Real.cos_sq_add_sin_sq ((Real.pi - θ) / 2)
    rw [show 2 * ((Real.pi - θ) / 2) = Real.pi - θ by ring] at h2
    linarith
  rw [h1, abs_of_nonneg (by positivity)]
  have hsin := Real.abs_sin_le_abs (x := (Real.pi - θ) / 2)
  have hsq : Real.sin ((Real.pi - θ) / 2) ^ 2 ≤ ((Real.pi - θ) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((Real.pi - θ) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith [sq_nonneg (Real.pi - θ)]

/-- Elementary trigonometric bound `|sin θ| ≤ |π - θ|` for all `θ : ℝ`. -/
theorem abs_sin_le_abs_pi_sub (θ : ℝ) : |Real.sin θ| ≤ |Real.pi - θ| := by
  rw [← Real.sin_pi_sub]
  exact Real.abs_sin_le_abs

/-- Componentwise derivatives of a `C^3` curve into `ℝ × ℝ × ℝ` commute with `.1`. -/
theorem iteratedDeriv_fst_123 {u : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ (3 : ℕ) u t) :
    deriv (fun s ↦ (u s).1) t = (deriv u t).1 ∧
    iteratedDeriv 2 (fun s ↦ (u s).1) t = (iteratedDeriv 2 u t).1 ∧
    iteratedDeriv 3 (fun s ↦ (u s).1) t = (iteratedDeriv 3 u t).1 := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have h1_ev : ∀ᶠ s in 𝓝 t, deriv (fun r ↦ (u r).1) s = (deriv u s).1 := by
    filter_upwards [hu.eventually (by simp)] with s hus
    exact (L.hasFDerivAt.comp_hasDerivAt s (hus.differentiableAt (by simp)).hasDerivAt).deriv
  have h2_ev : ∀ᶠ s in 𝓝 t, iteratedDeriv 2 (fun r ↦ (u r).1) s = (iteratedDeriv 2 u s).1 := by
    filter_upwards [h1_ev.eventually_nhds, hu.eventually (by simp)] with s h1s hus
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd := ((hus.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
    exact ((L.hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq h1s).deriv
  refine ⟨h1_ev.self_of_nhds, h2_ev.self_of_nhds, ?_⟩
  have h2eq : iteratedDeriv 2 u = deriv (deriv u) :=
    funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd3 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
    rw [iteratedDeriv_succ (n := 2), h2eq]
    exact (((hu.derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ]
  exact ((L.hasFDerivAt.comp_hasDerivAt t hd3).congr_of_eventuallyEq h2_ev).deriv

/-- Derivative formulas for the affine-ray pair `s ↦ (u s, η₀ + s • v)`. -/
theorem iteratedDeriv_pair_ray_123 {u : ℝ → ℝ × ℝ × ℝ} {η₀ v : ℝ × ℝ × ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ (3 : ℕ) u t) :
    let x : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun s ↦ (u s, η₀ + s • v)
    ContDiffAt ℝ (3 : ℕ) x t ∧
    deriv x t = (deriv u t, v) ∧
    iteratedDeriv 2 x t = (iteratedDeriv 2 u t, 0) ∧
    iteratedDeriv 3 x t = (iteratedDeriv 3 u t, 0) := by
  intro x
  have hray : ContDiff ℝ (3 : ℕ) (fun s : ℝ ↦ η₀ + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hray1 : ∀ s, HasDerivAt (fun r : ℝ ↦ η₀ + r • v) v s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_add η₀
  have hx_cd : ContDiffAt ℝ (3 : ℕ) x t := hu.prodMk hray.contDiffAt
  have h1_ev : ∀ᶠ s in 𝓝 t, deriv x s = (deriv u s, v) := by
    filter_upwards [hu.eventually (by simp)] with s hus
    exact ((hus.differentiableAt (by simp)).hasDerivAt.prodMk (hray1 s)).deriv
  have h2_ev : ∀ᶠ s in 𝓝 t, iteratedDeriv 2 x s = (iteratedDeriv 2 u s, 0) := by
    filter_upwards [h1_ev.eventually_nhds, hu.eventually (by simp)] with s h1s hus
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd := ((hus.derivWithin (m := 2) (by norm_cast)).differentiableAt (by simp)).hasDerivAt
    exact ((hd.prodMk (hasDerivAt_const s v)).congr_of_eventuallyEq h1s).deriv
  refine ⟨hx_cd, h1_ev.self_of_nhds, h2_ev.self_of_nhds, ?_⟩
  have h2eq : iteratedDeriv 2 u = deriv (deriv u) :=
    funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd3 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
    rw [iteratedDeriv_succ (n := 2), h2eq]
    exact (((hu.derivWithin (m := 2) (by norm_cast)).derivWithin (m := 1)
      (by norm_cast)).differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ]
  exact ((hd3.prodMk (hasDerivAt_const t (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq h2_ev).deriv

/-! ### 2. Exact Second-Order Jet of `centerH` Along Rays at `η₀` -/

private lemma contDiffAt_centerParamMap {α₀ β₀ μ₀ : ℝ} {η : ℝ × ℝ × ℝ} (hη : 1 - η.1 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η := by
  rw [centerParamMap_def]; simp_rw [betaMinus_apply]
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ ↦ z.1) η := by fun_prop
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ ↦ z.2.1) η := by fun_prop
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ × ℝ ↦ z.2.2) η := by fun_prop
  exact h1.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
    (h3.prodMk (contDiffAt_const.prodMk (h2.prodMk ((((contDiffAt_const (c := β₀)).div
      ((contDiffAt_const (c := (1 : ℝ))).sub h1) hη).div_const α₀).add
        ((h2.pow 2).div_const 2)))))))

/-- Exact value, first derivative, and second derivative at `t = 0` of
`t ↦ centerH α₀ β₀ μ₀ (centerSol ... (η₀ + t • v) τ, η₀ + t • v)` for any fixed `τ ≥ 0`. -/
theorem centerH_ray_taylor_jet {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (v : ℝ × ℝ × ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    let h₀ := hUpperThreshold α₀ β₀ μ₀
    let κ₀ := Real.sqrt (-μ₀)
    let η₀ : ℝ × ℝ × ℝ := (0, 2 * κ₀ / α₀, h₀)
    let g : ℝ → ℝ := fun t ↦
      centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ, η₀ + t • v)
    g 0 = 0 ∧ deriv g 0 = 0 ∧
      (1 / 2 : ℝ) * iteratedDeriv 2 g 0 =
        -(α₀ / κ₀) *
          ((centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 - α₀ / 2 * v.2.1) ^ 2 +
            (centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 -
              (β₀ / (2 * κ₀) * v.1 + (2 + α₀ ^ 2) / 2 * v.2.1 - α₀ / (2 * κ₀) * v.2.2)) ^ 2) := by
  intro h₀ κ₀ η₀ g
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hκ2 : κ₀ ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
  set s₀ : ℝ := 2 * κ₀ / α₀
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  set hs₀_le := (s0Param_hUpperThreshold_pos hα₀ hμ₀).le
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hPm0 : centerParamMap α₀ β₀ μ₀ η₀ = P₀ := centerParamMap_base hα₀ hμ₀
  have hray_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ η₀ + t • v) 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η₀ :=
    contDiffAt_centerParamMap (by simp [η₀])
  have huL_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun η ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) η₀ := by
    have h0 := contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀_le 0
    change ContDiffAt _ _ _ P₀ at h0
    rw [← hPm0] at h0; exact h0.comp η₀ hP_cd
  have hhom_sol : IsCoherent2Sol α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀)
      (homDWProfile μ₀ 1) :=
    ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp (homDWProfile_one_isRightDomainWall hμ₀).1).1
  have hhom_solP₀ : IsCoherent2Sol P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1
      P₀.2.2.2.2.2.1 P₀.2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
    simpa only [P₀, baseParam7_apply] using hhom_sol
  have hflow_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
      (P₀, homDWProfile μ₀ 1 0, τ) :=
    (contDiffAt_rightFlowSol_of_hasDerivAt (P := P₀) (x₀ := homDWProfile μ₀ 1 0)
      (a := -1) (b := τ + 1) (by simp [P₀]) (by simp [min_eq_left hτ])
      (by simp [max_eq_right hτ]) rfl
      fun t _ ↦ (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hhom_solP₀ t).2
  have huL0 : leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le P₀ 0 = homDWProfile μ₀ 1 0 :=
    leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀_le le_rfl
  have hu_cd_η : ContDiffAt ℝ (⊤ : ℕ∞) (fun η ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ) η₀ := by
    have heq : (fun η ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ) =
        fun η ↦ rightFlowSol (centerParamMap α₀ β₀ μ₀ η)
          (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) τ :=
      funext fun η ↦ centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ η hτ
    rw [heq]
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun η ↦ (centerParamMap α₀ β₀ μ₀ η,
          leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0, τ)) η₀ :=
      hP_cd.prodMk (huL_cd.prodMk contDiffAt_const)
    have hval : (centerParamMap α₀ β₀ μ₀ η₀,
        leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η₀) 0, τ) =
        (P₀, homDWProfile μ₀ 1 0, τ) := by rw [hPm0, huL0]
    have hflow' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
        (centerParamMap α₀ β₀ μ₀ η₀,
          leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η₀) 0, τ) := by
      rw [hval]; exact hflow_cd
    exact hflow'.comp η₀ hcomp
  have hu_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ) (0 : ℝ) := by
    have hu' : ContDiffAt ℝ (⊤ : ℕ∞) (fun η ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ)
        (η₀ + (0 : ℝ) • v) := by simpa using hu_cd_η
    exact hu'.comp (0 : ℝ) hray_cd
  have hu0 : centerSol α₀ β₀ μ₀ hα₀ hμ₀ η₀ τ = homDWProfile μ₀ 1 τ :=
    centerSol_base hα₀ hμ₀ τ
  have hrad_val : h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2) =
      (s₀ / 2) ^ 2 := by
    simp only [h₀, hUpperThreshold_apply, betaMinus_apply, sub_zero, div_one, s₀]
    field_simp [hα₀.ne']; nlinarith [hκ2]
  let R2 : ℝ → ℝ := fun t ↦
    (η₀ + t • v).2.2 + μ₀ + (η₀ + t • v).2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
      (betaMinus β₀ (η₀ + t • v).1 / α₀ + (η₀ + t • v).2.1 ^ 2 / 2)
  have hR2_0 : R2 0 = (s₀ / 2) ^ 2 := by simpa [R2, η₀, s₀] using hrad_val
  have hs_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (η₀ + t • v).2.1) (0 : ℝ) :=
    ((contDiffAt_fst (n := (⊤ : ℕ∞))).comp _ contDiffAt_snd).comp (0 : ℝ) hray_cd
  have hR2_cd : ContDiffAt ℝ (⊤ : ℕ∞) R2 (0 : ℝ) := by
    simp_rw [R2, betaMinus_apply]
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (η₀ + t • v).1) (0 : ℝ) :=
      (contDiffAt_fst (n := (⊤ : ℕ∞))).comp (0 : ℝ) hray_cd
    have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (η₀ + t • v).2.2) (0 : ℝ) :=
      ((contDiffAt_snd (n := (⊤ : ℕ∞))).comp _ contDiffAt_snd).comp (0 : ℝ) hray_cd
    have hΩ := (((contDiffAt_const (c := β₀)).div ((contDiffAt_const (c := (1 : ℝ))).sub hc)
      (by simp [η₀])).div_const α₀).add ((hs_cd.pow 2).div_const 2)
    exact ((hh.add contDiffAt_const).add (((hs_cd.pow 2).div_const 4).mul contDiffAt_const)).sub hΩ
  have hR_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ Real.sqrt (R2 t)) (0 : ℝ) :=
    hR2_cd.sqrt (by rw [hR2_0]; positivity)
  have hR_0 : Real.sqrt (R2 0) = s₀ / 2 := by rw [hR2_0, Real.sqrt_sq (by positivity)]
  have hR2_d : HasDerivAt R2
      (v.2.2 - s₀ / 2 * (1 + α₀ ^ 2) * v.2.1 - β₀ / α₀ * v.1) 0 := by
    have hc : HasDerivAt (fun t : ℝ ↦ (η₀ + t • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add η₀.1
    have hs : HasDerivAt (fun t : ℝ ↦ (η₀ + t • v).2.1) v.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add η₀.2.1
    have hh : HasDerivAt (fun t : ℝ ↦ (η₀ + t • v).2.2) v.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add η₀.2.2
    have hbm : HasDerivAt (fun t : ℝ ↦ betaMinus β₀ (η₀ + t • v).1 / α₀) (β₀ / α₀ * v.1) 0 := by
      simp_rw [betaMinus_apply]
      refine (((hasDerivAt_const (0 : ℝ) β₀).div (hc.const_sub 1)
        (by simp [η₀])).div_const α₀).congr_deriv ?_
      simp [η₀]; ring
    have hs2 := hs.pow 2
    have h1 := ((hh.add_const μ₀).add ((hs2.div_const 4).mul_const (1 - α₀ ^ 2))).sub
      (hbm.add (hs2.div_const 2))
    refine h1.congr_deriv ?_
    simp [η₀, s₀]; ring
  have hR_d : HasDerivAt (fun t ↦ Real.sqrt (R2 t))
      (α₀ / (2 * κ₀) * v.2.2 - (1 + α₀ ^ 2) / 2 * v.2.1 - β₀ / (2 * κ₀) * v.1) 0 := by
    refine (hR2_d.sqrt (by rw [hR2_0]; positivity)).congr_deriv ?_
    rw [hR_0]; dsimp [s₀]; field_simp [hα₀.ne', hκ₀.ne']
  let a : ℝ → ℝ := fun t ↦
    (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2.1 - α₀ * (η₀ + t • v).2.1 / 2
  let b : ℝ → ℝ := fun t ↦
    (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2.2 - ((η₀ + t • v).2.1 / 2 - Real.sqrt (R2 t))
  let d : ℝ → ℝ := fun t ↦
    (η₀ + t • v).2.1 / 2 - (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2.2
  have ha0 : a 0 = 0 := by
    simp only [a, zero_smul, add_zero, hu0, homDWProfile_apply, η₀]
    field_simp [hα₀.ne']; ring
  have hb0 : b 0 = 0 := by
    simp only [b, zero_smul, add_zero, hu0, homDWProfile_apply, hR_0, η₀, s₀]; ring
  have hd0 : d 0 = κ₀ / α₀ := by
    simp only [d, zero_smul, add_zero, hu0, homDWProfile_apply, η₀]; ring
  have hd0_ne : d 0 ≠ 0 := by rw [hd0]; positivity
  have hpq_d : HasDerivAt (fun t : ℝ ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2)
      (centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2, centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2) (0 : ℝ) := by
    have hfd := ((hu_cd_η.snd).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ η₀ + t • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η₀
    have hcomp : HasDerivAt (fun t : ℝ ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2)
        (fderiv ℝ (fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ).2) η₀ v) (0 : ℝ) :=
      hfd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hval := fderiv_centerSol_pq_eq_centerVar (β₀ := β₀) hα₀ hμ₀ hτ v.1 v.2.1 v.2.2
    exact hcomp.congr_deriv hval
  have hp_d : HasDerivAt (fun t : ℝ ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2.1)
      (centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2) (0 : ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpq_d
  have hq_d : HasDerivAt (fun t : ℝ ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2.2)
      (centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2) (0 : ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpq_d
  have hs_d : HasDerivAt (fun t : ℝ ↦ (η₀ + t • v).2.1) v.2.1 (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add η₀.2.1
  have ha_d : deriv a 0 = centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 - α₀ / 2 * v.2.1 :=
    ((hp_d.sub ((hs_d.const_mul α₀).div_const 2)).congr_deriv (by ring)).deriv
  have hb_d : deriv b 0 = centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 -
      (β₀ / (2 * κ₀) * v.1 + (2 + α₀ ^ 2) / 2 * v.2.1 - α₀ / (2 * κ₀) * v.2.2) :=
    ((hq_d.sub ((hs_d.div_const 2).sub hR_d)).congr_deriv (by ring)).deriv
  have ha_cd : ContDiffAt ℝ (2 : ℕ) a 0 :=
    ((hu_cd.snd.fst).sub ((contDiffAt_const.mul hs_cd).div_const 2)).of_le (by simp)
  have hb_cd : ContDiffAt ℝ (2 : ℕ) b 0 :=
    ((hu_cd.snd.snd).sub ((hs_cd.div_const 2).sub hR_cd)).of_le (by simp)
  have hd_cd : ContDiffAt ℝ (2 : ℕ) d 0 :=
    ((hs_cd.div_const 2).sub hu_cd.snd.snd).of_le (by simp)
  have hg_ev : g =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ -(a t ^ 2 + b t ^ 2) / d t) := by
    have hd_ev := hd_cd.continuousAt.eventually (isOpen_ne.mem_nhds hd0_ne)
    have hR_ev := hR2_cd.continuousAt.eventually (Ioi_mem_nhds (by rw [hR2_0]; positivity))
    filter_upwards [hd_ev, hR_ev] with t hdt hRt
    have hqne : (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + t • v) τ).2.2 ≠ (η₀ + t • v).2.1 / 2 :=
      (sub_ne_zero.mp hdt).symm
    have hc : betaMinus β₀ (η₀ + t • v).1 / α₀ + (η₀ + t • v).2.1 ^ 2 / 2 <
        (η₀ + t • v).2.2 + μ₀ + (η₀ + t • v).2.1 ^ 2 / 4 * (1 - α₀ ^ 2) := sub_pos.mp hRt
    dsimp only [g, a, b, d]
    rw [centerH_apply, centerParamMap_apply]
    exact (center_hamiltonianPiDiff_eq hα₀ rfl hc).2.2.2.2 _ _ hqne
  obtain ⟨ht0, ht1, ht2⟩ := taylor_zero_sq_div ha_cd hb_cd hd_cd ha0 hb0 hd0_ne
  refine ⟨hg_ev.eq_of_nhds.trans ht0, (hg_ev.deriv_eq).trans ht1, ?_⟩
  have h2eq : iteratedDeriv 2 g 0 = iteratedDeriv 2 (fun t ↦ -(a t ^ 2 + b t ^ 2) / d t) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact Filter.EventuallyEq.deriv_eq
      (hg_ev.eventually_nhds.mono fun _ hs ↦ Filter.EventuallyEq.deriv_eq hs)
  rw [h2eq, ht2, hd0, ha_d, hb_d]
  field_simp [hα₀.ne', hκ₀.ne']

/-! ### 3. Uniform Trapping and Cubic Remainder Bound for `centerHamiltonianLim` -/

private lemma centerField_box_bounds {α₀ β₀ μ₀ M_z c_q δ₁ : ℝ} {η₀ : ℝ × ℝ × ℝ}
    (hc_q : 0 < c_q)
    (hη_ccp : ∀ y ∈ Metric.closedBall η₀ (δ₁ / 2), y.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    let K₀ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
      {x | x.1.1 ∈ Set.Icc 0 Real.pi ∧ |x.1.2.1| ≤ M_z ∧ |x.1.2.2| ≤ M_z ∧
        x.1.2.2 ≤ x.2.2.1 / 2 - c_q ∧ x.2 ∈ Metric.closedBall η₀ (δ₁ / 2)}
    ∃ B ≥ (1 : ℝ), ∀ x ∈ K₀,
      ContDiffAt ℝ (⊤ : ℕ∞) (centerField α₀ β₀ μ₀) x ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (centerHFactor α₀ β₀ μ₀) x ∧
      ‖fderiv ℝ (centerField α₀ β₀ μ₀) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))) x‖ ≤ B ∧
      |centerHFactor α₀ β₀ μ₀ x| ≤ B ∧
      ‖fderiv ℝ (centerHFactor α₀ β₀ μ₀) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (centerHFactor α₀ β₀ μ₀)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (centerHFactor α₀ β₀ μ₀))) x‖ ≤ B := by
  intro K₀
  have hK₀_cpt : IsCompact K₀ := by
    have hc1 : IsClosed {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | x.1.1 ∈ Set.Icc (0 : ℝ) Real.pi} :=
      isClosed_Icc.preimage (continuous_fst.comp continuous_fst)
    have hc2 : IsClosed {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | |x.1.2.1| ≤ M_z} :=
      isClosed_Iic.preimage (continuous_abs.comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    have hc3 : IsClosed {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | |x.1.2.2| ≤ M_z} :=
      isClosed_Iic.preimage (continuous_abs.comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have hc4 : IsClosed {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | x.1.2.2 ≤ x.2.2.1 / 2 - c_q} :=
      isClosed_le (continuous_snd.comp (continuous_snd.comp continuous_fst))
        (((continuous_fst.comp (continuous_snd.comp continuous_snd)).div_const 2).sub
          continuous_const)
    have hc5 : IsClosed {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | x.2 ∈ Metric.closedBall η₀ (δ₁ / 2)} :=
      Metric.isClosed_closedBall.preimage continuous_snd
    have hclosed : IsClosed K₀ := hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
    have hbdd : Bornology.IsBounded K₀ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).isBounded.prod
        ((isCompact_Icc (a := -M_z) (b := M_z)).isBounded.prod
          (isCompact_Icc (a := -M_z) (b := M_z)).isBounded)).prod
          Metric.isBounded_closedBall |>.subset fun x hx ↦
            ⟨⟨hx.1, abs_le.mp hx.2.1, abs_le.mp hx.2.2.1⟩, hx.2.2.2.2⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hK₀_cdF : ∀ x ∈ K₀, ContDiffAt ℝ (⊤ : ℕ∞) (centerField α₀ β₀ μ₀) x := fun x hx ↦ by
    have h := hη_ccp x.2 hx.2.2.2.2
    exact contDiffAt_centerField ⟨by linarith [h.1], by linarith [h.2]⟩
  have hK₀_cdHF : ∀ x ∈ K₀, ContDiffAt ℝ (⊤ : ℕ∞) (centerHFactor α₀ β₀ μ₀) x := fun x hx ↦ by
    have h := hη_ccp x.2 hx.2.2.2.2
    exact contDiffAt_centerHFactor ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [hx.2.2.2.1])
  obtain ⟨B1, hB1⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ ((hK₀_cdF x hx).fderiv_right
      (m := (0 : ℕ)) (by simp)).continuousAt.continuousWithinAt)
  obtain ⟨B2, hB2⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ (((hK₀_cdF x hx).fderiv_right (m := (1 : ℕ)) (by simp)).fderiv_right
      (m := (0 : ℕ)) (by norm_cast)).continuousAt.continuousWithinAt)
  obtain ⟨B3, hB3⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ ((((hK₀_cdF x hx).fderiv_right (m := (2 : ℕ)) (by simp)).fderiv_right
      (m := (1 : ℕ)) (by norm_cast)).fderiv_right
        (m := (0 : ℕ)) (by norm_cast)).continuousAt.continuousWithinAt)
  obtain ⟨B4, hB4⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ (hK₀_cdHF x hx).continuousAt.continuousWithinAt)
  obtain ⟨B5, hB5⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ ((hK₀_cdHF x hx).fderiv_right
      (m := (0 : ℕ)) (by simp)).continuousAt.continuousWithinAt)
  obtain ⟨B6, hB6⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ (((hK₀_cdHF x hx).fderiv_right (m := (1 : ℕ)) (by simp)).fderiv_right
      (m := (0 : ℕ)) (by norm_cast)).continuousAt.continuousWithinAt)
  obtain ⟨B7, hB7⟩ := hK₀_cpt.exists_bound_of_continuousOn
    (fun x hx ↦ ((((hK₀_cdHF x hx).fderiv_right (m := (2 : ℕ)) (by simp)).fderiv_right
      (m := (1 : ℕ)) (by norm_cast)).fderiv_right
        (m := (0 : ℕ)) (by norm_cast)).continuousAt.continuousWithinAt)
  set B : ℝ := max 1 (max (max B1 B2) (max (max B3 B4) (max B5 (max B6 B7))))
  refine ⟨B, le_max_left _ _, fun x hx ↦ ⟨hK₀_cdF x hx, hK₀_cdHF x hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hB1 _ hx).trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact (hB2 _ hx).trans (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact (hB3 _ hx).trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  · exact (Real.norm_eq_abs _ ▸ hB4 _ hx).trans (le_trans (le_max_right _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  · exact (hB5 _ hx).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))
  · exact (hB6 _ hx).trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  · exact (hB7 _ hx).trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma center_uniform_trapping_T0_cont {α₀ β₀ μ₀ T₀ : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) (hT₀_nn : 0 ≤ T₀) :
    let h₀ := hUpperThreshold α₀ β₀ μ₀
    let κ₀ := Real.sqrt (-μ₀)
    let η₀ : ℝ × ℝ × ℝ := (0, 2 * κ₀ / α₀, h₀)
    ContinuousAt (fun η ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀, η)) η₀ ∧
      centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η₀ T₀, η₀) = 0 := by
  intro h₀ κ₀ η₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hκ2 : κ₀ ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
  set s₀ : ℝ := 2 * κ₀ / α₀
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  set hs₀_le := (s0Param_hUpperThreshold_pos (β₀ := β₀) hα₀ hμ₀).le
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hPm0 : centerParamMap α₀ β₀ μ₀ η₀ = P₀ := centerParamMap_base hα₀ hμ₀
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η₀ :=
    contDiffAt_centerParamMap (by simp [η₀])
  have huL_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun η ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) η₀ := by
    have h0 := contDiffAt_leftManifoldSol (β₀ := β₀) hα₀ hμ₀ hs₀_le 0
    change ContDiffAt _ _ _ P₀ at h0
    rw [← hPm0] at h0; exact h0.comp η₀ hP_cd
  have huL0 : leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η₀) 0 =
      homDWProfile μ₀ 1 0 := by rw [hPm0]; exact leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀_le le_rfl
  have hrad_val : h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2) =
      (s₀ / 2) ^ 2 := by
    simp only [h₀, hUpperThreshold_apply, betaMinus_apply, sub_zero, div_one, s₀]
    field_simp [hα₀.ne']; nlinarith [hκ2]
  have hhom_sol : IsCoherent2Sol α₀ β₀ 0 h₀ μ₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀)
      (homDWProfile μ₀ 1) :=
    ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp (homDWProfile_one_isRightDomainWall hμ₀).1).1
  have hhom_solP₀ : IsCoherent2Sol P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1
      P₀.2.2.2.2.2.1 P₀.2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
    simpa only [P₀, baseParam7_apply] using hhom_sol
  have hflow_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
      (P₀, homDWProfile μ₀ 1 0, T₀) :=
    (contDiffAt_rightFlowSol_of_hasDerivAt (P := P₀) (x₀ := homDWProfile μ₀ 1 0)
      (a := -1) (b := T₀ + 1) (by simp [P₀]) (by simp [min_eq_left hT₀_nn])
      (by simp [max_eq_right hT₀_nn]) rfl
      fun t _ ↦ (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hhom_solP₀ t).2
  have hu_T0_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun η ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀) η₀ := by
    have heq : (fun η ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀) = fun η ↦
        rightFlowSol (centerParamMap α₀ β₀ μ₀ η)
          (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) T₀ :=
      funext fun η ↦ centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ η hT₀_nn
    rw [heq]
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun η ↦ (centerParamMap α₀ β₀ μ₀ η,
          leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0, T₀)) η₀ :=
      hP_cd.prodMk (huL_cd.prodMk contDiffAt_const)
    have hflow' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
        (centerParamMap α₀ β₀ μ₀ η₀,
          leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η₀) 0, T₀) := by
      rw [huL0, hPm0]; exact hflow_cd
    exact hflow'.comp η₀ hcomp
  have hu0 : centerSol α₀ β₀ μ₀ hα₀ hμ₀ η₀ T₀ = homDWProfile μ₀ 1 T₀ :=
    centerSol_base hα₀ hμ₀ T₀
  have hcenter0 : betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2 < h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) := by
    have : 0 < (s₀ / 2) ^ 2 := by positivity
    linarith [hrad_val]
  have hH_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerH α₀ β₀ μ₀)
      (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η₀ T₀, η₀) := by
    refine contDiffAt_centerH hα₀ (by simp [η₀]) ?_ hcenter0
    rw [hu0]; simp only [homDWProfile_apply, η₀]; positivity
  refine ⟨ContinuousAt.comp (f := fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀, η))
      (g := centerH α₀ β₀ μ₀) hH_cd.continuousAt
      (hu_T0_cd.continuousAt.prodMk continuousAt_id), ?_⟩
  rw [hu0, centerH_apply]
  have heq := (center_hamiltonianPiDiff_eq hα₀ rfl hcenter0).2.2.2.2 κ₀ 0 (by linarith [hs₀_pos])
  have hsqrt : Real.sqrt (h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) -
      (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2)) = s₀ / 2 := by
    rw [hrad_val, Real.sqrt_sq (by positivity)]
  simp only [homDWProfile_apply, centerParamMap_apply, η₀, one_mul]
  rw [heq, hsqrt]
  have hp0 : κ₀ - α₀ * s₀ / 2 = 0 := by dsimp [s₀]; field_simp [hα₀.ne']; ring
  simp [hp0]

private lemma center_uniform_trapping_pt_bounds
    {α₀ β₀ μ₀ κ₀ s₀ M_z M_q M_cross r_t ε C_tr cθ T₀ ξ : ℝ}
    {η u_val : ℝ × ℝ × ℝ}
    (hα₀ : 0 < α₀) (hκ₀ : 0 < κ₀) (hM_q : 0 < M_q) (hr_t : 0 < r_t) (hε : 0 < ε)
    (hC_tr : 0 < C_tr) (hcθ : 0 < cθ) (hM_cross : 0 < M_cross)
    (hM_q_def : |s₀| / 2 + 1 + M_z = M_q)
    (hM_cross_def : (1 + M_z ^ 2 + M_z ^ 2 + |μ₀|) + (4 * |β₀| + 2 * M_z ^ 2) + 1 = M_cross)
    (hccp_half : η.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hcenter : betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
      η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2))
    (hs_close : |η.2.1 - s₀| < 1)
    (hαs_close : |α₀ * η.2.1 / 2 - κ₀| < κ₀ / 8)
    (hT₀_half : C_tr * Real.exp (-cθ * T₀) < 1 / 2)
    (hT₀_cr : C_tr * Real.exp (-cθ * T₀) < ε / (4 * M_cross))
    (hT₀_diag : C_tr * Real.exp (-cθ * T₀) < Real.sqrt (ε / (16 * M_z + 1)))
    (hξ : T₀ ≤ ξ)
    (hθ_pos : 0 < Real.pi - u_val.1)
    (hθ_le : Real.pi - u_val.1 ≤ C_tr * Real.exp (-cθ * ξ))
    (hu_p : |u_val.2.1| ≤ M_z) (hu_q : |u_val.2.2| ≤ M_z) (hu_q_lt : u_val.2.2 < η.2.1 / 2)
    (hH_small : |centerH α₀ β₀ μ₀ (u_val, η)| < r_t ^ 2 / M_q)
    (hr_t_1 : r_t ≤ κ₀ / 8) (hr_t_2 : r_t ≤ ε / 32) :
    ContDiffAt ℝ (⊤ : ℕ∞) (centerH α₀ β₀ μ₀) (u_val, η) ∧
      Real.cos u_val.1 * u_val.2.1 ≤ -(κ₀ / 4) ∧
      (∀ w : ℝ × ℝ × ℝ,
        dot3 w (fderiv ℝ (centerField α₀ β₀ μ₀) (u_val, η) (w, 0)) ≤ (ε / 2) * sq3 w) := by
  have hccp_Ioo : η.1 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hccp_half.1], by linarith [hccp_half.2]⟩
  have hp_close : |u_val.2.1 - α₀ * η.2.1 / 2| ≤ r_t := by
    have hq_lt : 0 < η.2.1 / 2 - u_val.2.2 := by linarith
    have hq_le_Mq : η.2.1 / 2 - u_val.2.2 ≤ M_q := by
      have hs_abs : |η.2.1| ≤ |s₀| + 1 := by
        have := abs_sub_abs_le_abs_sub η.2.1 s₀; linarith
      have h1 : η.2.1 / 2 ≤ |s₀| / 2 + 1 / 2 := by
        have := le_abs_self η.2.1; linarith
      have h2 : -u_val.2.2 ≤ M_z := by linarith [(abs_le.mp hu_q).1]
      linarith
    have hH_eq := (center_hamiltonianPiDiff_eq hα₀ rfl hcenter).2.2.2.2
      u_val.2.1 u_val.2.2 (by linarith)
    have hH_neg : -centerH α₀ β₀ μ₀ (u_val, η) =
        (u_val.2.1 - α₀ * η.2.1 / 2) ^ 2 / (η.2.1 / 2 - u_val.2.2) +
        (u_val.2.2 - (η.2.1 / 2 - Real.sqrt (η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) -
          (betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2)))) ^ 2 / (η.2.1 / 2 - u_val.2.2) := by
      rw [centerH_apply]; dsimp only; rw [centerParamMap_apply]; dsimp only; rw [hH_eq]; ring
    have hsq_le : (u_val.2.1 - α₀ * η.2.1 / 2) ^ 2 ≤ r_t ^ 2 := by
      have h1 : (u_val.2.1 - α₀ * η.2.1 / 2) ^ 2 / (η.2.1 / 2 - u_val.2.2) ≤
          -centerH α₀ β₀ μ₀ (u_val, η) := by
        rw [hH_neg]; exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hq_lt.le)
      have h2 : -centerH α₀ β₀ μ₀ (u_val, η) ≤ |centerH α₀ β₀ μ₀ (u_val, η)| := neg_le_abs _
      have h3 : (u_val.2.1 - α₀ * η.2.1 / 2) ^ 2 ≤
          (η.2.1 / 2 - u_val.2.2) * (r_t ^ 2 / M_q) := by
        have := (div_le_iff₀ hq_lt).mp (h1.trans (h2.trans hH_small.le))
        linarith
      have h4 : (η.2.1 / 2 - u_val.2.2) * (r_t ^ 2 / M_q) ≤ M_q * (r_t ^ 2 / M_q) :=
        mul_le_mul_of_nonneg_right hq_le_Mq (by positivity)
      have h5 : M_q * (r_t ^ 2 / M_q) = r_t ^ 2 := mul_div_cancel₀ _ hM_q.ne'
      linarith
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_t.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hexp_mono : C_tr * Real.exp (-cθ * ξ) ≤ C_tr * Real.exp (-cθ * T₀) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC_tr.le
  have hθ_small_half : Real.pi - u_val.1 ≤ 1 / 2 :=
    hθ_le.trans (hexp_mono.trans hT₀_half.le)
  have hcos_le_neg_half : Real.cos u_val.1 ≤ -(1 / 2 : ℝ) := by
    have h1 := abs_one_add_cos_le_sq u_val.1
    have h2 : (Real.pi - u_val.1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hθ_pos.le hθ_small_half 2
    linarith [(abs_le.mp h1).2]
  have hp_ge_half : κ₀ / 2 ≤ u_val.2.1 := by
    have h1 := (abs_le.mp hp_close).1
    have h2 := (abs_lt.mp hαs_close).1
    linarith
  have hcos_p : Real.cos u_val.1 * u_val.2.1 ≤ -(κ₀ / 4) := by
    nlinarith only [hcos_le_neg_half, hp_ge_half, hκ₀]
  have hdiag : |-(α₀ * η.2.1) - 2 * u_val.2.1 * Real.cos u_val.1| ≤ (ε / 2) / 2 := by
    have hsplit : -(α₀ * η.2.1) - 2 * u_val.2.1 * Real.cos u_val.1 =
        2 * (u_val.2.1 - α₀ * η.2.1 / 2) - 2 * u_val.2.1 * (1 + Real.cos u_val.1) := by ring
    rw [hsplit]
    have h1 : |2 * (u_val.2.1 - α₀ * η.2.1 / 2)| ≤ ε / 16 := by
      rw [abs_mul, abs_of_pos two_pos]; linarith only [hp_close, hr_t_2]
    have h2 : |2 * u_val.2.1 * (1 + Real.cos u_val.1)| ≤ ε / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have hM_z_nn : 0 ≤ M_z := (abs_nonneg _).trans hu_p
      have hsq : (Real.pi - u_val.1) ^ 2 ≤ ε / (16 * M_z + 1) := by
        have hlt : Real.pi - u_val.1 ≤ Real.sqrt (ε / (16 * M_z + 1)) :=
          hθ_le.trans (hexp_mono.trans hT₀_diag.le)
        calc
          (Real.pi - u_val.1) ^ 2 ≤ Real.sqrt (ε / (16 * M_z + 1)) ^ 2 :=
            pow_le_pow_left₀ hθ_pos.le hlt 2
          _ = ε / (16 * M_z + 1) := Real.sq_sqrt (by positivity)
      have h3 : 2 * |u_val.2.1| * |1 + Real.cos u_val.1| ≤ 2 * M_z * (ε / (16 * M_z + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu_p two_pos.le)
          ((abs_one_add_cos_le_sq _).trans hsq) (abs_nonneg _) (by positivity)
      have h4 : 2 * M_z * (ε / (16 * M_z + 1)) ≤ ε / 8 := by
        rw [show 2 * M_z * (ε / (16 * M_z + 1)) = (2 * M_z * ε) / (16 * M_z + 1) by ring]
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hM_z_nn, hε]
      exact h3.trans h4
    exact (abs_sub _ _).trans (by linarith only [h1, h2, hε])
  have hcross : |Real.sin u_val.1| *
      (|1 + u_val.2.1 ^ 2 - u_val.2.2 ^ 2 + μ₀| +
        |-β₀ * η.1 / (1 + η.1 * Real.cos u_val.1) ^ 2 + 2 * u_val.2.1 * u_val.2.2|) ≤
      (ε / 2) / 2 := by
    have hM_z_nn : 0 ≤ M_z := (abs_nonneg _).trans hu_p
    have hsin_le : |Real.sin u_val.1| ≤ ε / (4 * M_cross) := by
      have h1 := abs_sin_le_abs_pi_sub u_val.1
      rw [abs_of_pos hθ_pos] at h1
      exact h1.trans (hθ_le.trans (hexp_mono.trans hT₀_cr.le))
    have hterm1 : |1 + u_val.2.1 ^ 2 - u_val.2.2 ^ 2 + μ₀| ≤
        1 + M_z ^ 2 + M_z ^ 2 + |μ₀| := by
      have hp2 : u_val.2.1 ^ 2 ≤ M_z ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_p 2
      have hq2 : u_val.2.2 ^ 2 ≤ M_z ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_q 2
      have h1 := abs_add_le (1 + u_val.2.1 ^ 2 - u_val.2.2 ^ 2) μ₀
      have h2 := abs_sub (1 + u_val.2.1 ^ 2) (u_val.2.2 ^ 2)
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 + u_val.2.1 ^ 2),
        abs_of_nonneg (sq_nonneg u_val.2.2)] at h2
      linarith only [h1, h2, hp2, hq2]
    have hterm2 : |-β₀ * η.1 / (1 + η.1 * Real.cos u_val.1) ^ 2 +
        2 * u_val.2.1 * u_val.2.2| ≤ 4 * |β₀| + 2 * M_z ^ 2 := by
      have hden_ge : (1 / 2 : ℝ) ≤ 1 + η.1 * Real.cos u_val.1 := by
        have h1 : |η.1 * Real.cos u_val.1| ≤ 1 / 2 := by
          rw [abs_mul]
          have hc_le : |η.1| ≤ 1 / 2 :=
            abs_le.mpr ⟨by linarith only [hccp_half.1], by linarith only [hccp_half.2]⟩
          exact (mul_le_mul hc_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
            (mul_one _)
        linarith only [(abs_le.mp h1).1]
      have hden_sq : (1 / 4 : ℝ) ≤ (1 + η.1 * Real.cos u_val.1) ^ 2 := by
        calc
          (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ (1 + η.1 * Real.cos u_val.1) ^ 2 := pow_le_pow_left₀ (by norm_num) hden_ge 2
      have hfrac : |-β₀ * η.1 / (1 + η.1 * Real.cos u_val.1) ^ 2| ≤ 4 * |β₀| := by
        rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (1 + η.1 * Real.cos u_val.1))]
        have hc_le : |η.1| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [hccp_half.1], by linarith only [hccp_half.2]⟩
        have hnum : |β₀| * |η.1| ≤ |β₀| := mul_le_of_le_one_right (abs_nonneg _) hc_le
        rw [div_le_iff₀ (by positivity)]
        calc
          |β₀| * |η.1| ≤ |β₀| := hnum
          _ = 4 * |β₀| * (1 / 4 : ℝ) := by ring
          _ ≤ 4 * |β₀| * (1 + η.1 * Real.cos u_val.1) ^ 2 :=
            mul_le_mul_of_nonneg_left hden_sq (by positivity)
      have hprod : |2 * u_val.2.1 * u_val.2.2| ≤ 2 * M_z ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc
          2 * |u_val.2.1| * |u_val.2.2| ≤ 2 * M_z * M_z :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu_p two_pos.le) hu_q
              (abs_nonneg _) (by positivity)
          _ = 2 * M_z ^ 2 := by ring
      exact (abs_add_le _ _).trans (add_le_add hfrac hprod)
    have hsum_le : |1 + u_val.2.1 ^ 2 - u_val.2.2 ^ 2 + μ₀| +
        |-β₀ * η.1 / (1 + η.1 * Real.cos u_val.1) ^ 2 + 2 * u_val.2.1 * u_val.2.2| ≤
        M_cross := by linarith only [hterm1, hterm2, hM_cross_def]
    calc
      _ ≤ (ε / (4 * M_cross)) * M_cross :=
        mul_le_mul hsin_le hsum_le (by positivity) (by positivity)
      _ = (ε / 2) / 2 := by field_simp [hM_cross.ne']; ring
  have hdot := fun w ↦ dot3_fderiv_centerField_u_le hccp_Ioo (by linarith) hdiag hcross (v := w)
  have hcdH : ContDiffAt ℝ (⊤ : ℕ∞) (centerH α₀ β₀ μ₀) (u_val, η) :=
    contDiffAt_centerH hα₀ hccp_Ioo hu_q_lt.ne hcenter
  exact ⟨hcdH, hcos_p, hdot⟩

/-- Tight trapping near `(π, κ₀, 0)` on `[T₀, +∞)` (`T₀ ≥ 1`) for center-case trajectories,
providing simultaneous uniform bounds on `centerField`, `centerHFactor`, and their first three
Fréchet derivatives, together with the one-sided growth bound `ε / 2` on `D_u centerField` and
strict transverse contraction `p cos θ ≤ -κ₀ / 4`. -/
theorem center_uniform_trapping {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    let h₀ := hUpperThreshold α₀ β₀ μ₀
    let κ₀ := Real.sqrt (-μ₀)
    let η₀ : ℝ × ℝ × ℝ := (0, 2 * κ₀ / α₀, h₀)
    let u := centerSol α₀ β₀ μ₀ hα₀ hμ₀
    ∃ δ > 0, ∃ T₀ ≥ (1 : ℝ), ∃ cθ > 0, ∃ C_tr > 0, ∃ ε > 0, ∃ lam > 0, ∃ B ≥ (1 : ℝ),
      ε ≤ min (cθ / 12) (lam / 12) ∧
      lam ≤ min (κ₀ / 8) (cθ / 2) ∧
      (∀ η ∈ Metric.ball η₀ δ,
        η.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
          η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) ∧
        (∃ H_lim : ℝ, H_lim ≤ 0 ∧
          Tendsto (fun ξ ↦ centerH α₀ β₀ μ₀ (u η ξ, η)) atTop (𝓝 H_lim)) ∧
        (∀ ξ ≥ T₀,
          HasDerivAt (u η) (centerField α₀ β₀ μ₀ (u η ξ, η)) ξ ∧
          ContDiffAt ℝ (5 : ℕ) (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ u q.2 q.1) (ξ, η) ∧
          ContDiffAt ℝ (⊤ : ℕ∞) (centerField α₀ β₀ μ₀) (u η ξ, η) ∧
          ContDiffAt ℝ (⊤ : ℕ∞) (centerHFactor α₀ β₀ μ₀) (u η ξ, η) ∧
          ContDiffAt ℝ (⊤ : ℕ∞) (centerH α₀ β₀ μ₀) (u η ξ, η) ∧
          HasDerivAt (fun τ ↦ centerH α₀ β₀ μ₀ (u η τ, η))
            ((1 + Real.cos (u η ξ).1) * centerHFactor α₀ β₀ μ₀ (u η ξ, η)) ξ ∧
          0 < Real.pi - (u η ξ).1 ∧
          Real.pi - (u η ξ).1 ≤ C_tr * Real.exp (-cθ * ξ) ∧
          Real.cos (u η ξ).1 * (u η ξ).2.1 ≤ -(κ₀ / 4) ∧
          (∀ w : ℝ × ℝ × ℝ,
            dot3 w (fderiv ℝ (centerField α₀ β₀ μ₀) (u η ξ, η) (w, 0)) ≤ (ε / 2) * sq3 w) ∧
          ‖fderiv ℝ (centerField α₀ β₀ μ₀) (u η ξ, η)‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (u η ξ, η)‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))) (u η ξ, η)‖ ≤ B ∧
          |centerHFactor α₀ β₀ μ₀ (u η ξ, η)| ≤ B ∧
          ‖fderiv ℝ (centerHFactor α₀ β₀ μ₀) (u η ξ, η)‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (centerHFactor α₀ β₀ μ₀)) (u η ξ, η)‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (centerHFactor α₀ β₀ μ₀))) (u η ξ, η)‖ ≤ B)) := by
  intro h₀ κ₀ η₀ u
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hκ2 : κ₀ ^ 2 = -μ₀ := Real.sq_sqrt (neg_pos.mpr hμ₀).le
  set s₀ : ℝ := 2 * κ₀ / α₀
  have hs₀_eq : s0Param α₀ β₀ h₀ μ₀ = s₀ := by
    simp only [s0Param_apply, h₀, hUpperThreshold_apply, s₀, κ₀]
    have hmul : (α₀ * (β₀ / α₀ - 2 * μ₀ / α₀ ^ 2 * (1 + α₀ ^ 2)) - β₀) /
        (Real.sqrt (-μ₀) * (1 + α₀ ^ 2)) =
        (-2 * μ₀ / α₀) / Real.sqrt (-μ₀) := by
      field_simp [hα₀.ne', hκ₀.ne', (by positivity : 1 + α₀ ^ 2 ≠ 0)]; ring
    have hsq : -2 * μ₀ / α₀ = 2 * (Real.sqrt (-μ₀) * Real.sqrt (-μ₀)) / α₀ := by
      rw [← sq (Real.sqrt (-μ₀)), hκ2]; ring
    rw [hmul, hsq]
    field_simp [hα₀.ne', hκ₀.ne']
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  set hs₀_le := (s0Param_hUpperThreshold_pos hα₀ hμ₀).le
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hPm0 : centerParamMap α₀ β₀ μ₀ η₀ = P₀ := centerParamMap_base hα₀ hμ₀
  obtain ⟨δP_rf, hδP_rf, δx_rf, hδx_rf, T_init, hT_init, cθ, hcθ, C_tr, hC_tr, c_q, hc_q,
    M_z, hM_z, hrf⟩ := rightFlow_center_dichotomy hα₀ hμ₀ hs₀_eq.symm.le
  set lam : ℝ := min (κ₀ / 8) (cθ / 2)
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  set ε : ℝ := min (cθ / 12) (lam / 12)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hP_cd : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η₀ :=
    contDiffAt_centerParamMap (by simp [η₀])
  have huL_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun η ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) η₀ := by
    have h0 := contDiffAt_leftManifoldSol hα₀ hμ₀ hs₀_le 0
    change ContDiffAt _ _ _ P₀ at h0
    rw [← hPm0] at h0; exact h0.comp η₀ hP_cd
  have huL0 : leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η₀) 0 =
      homDWProfile μ₀ 1 0 := by rw [hPm0]; exact leftManifoldSol_baseParam7 hα₀ hμ₀ hs₀_le le_rfl
  have hrad_val : h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2) =
      (s₀ / 2) ^ 2 := by
    simp only [h₀, hUpperThreshold_apply, betaMinus_apply, sub_zero, div_one, s₀]
    field_simp [hα₀.ne']; nlinarith [hκ2]
  have hrad_cont : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦
      η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2))
      η₀ := by
    simp_rw [betaMinus_apply]
    have h1 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.1) η₀ := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ :=
      (continuous_fst.comp continuous_snd).continuousAt
    have h3 : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.2) η₀ :=
      (continuous_snd.comp continuous_snd).continuousAt
    have hΩ := (((continuousAt_const (y := β₀)).div ((continuousAt_const (y := (1 : ℝ))).sub h1)
      (by simp [η₀])).div_const α₀).add ((h2.pow 2).div_const 2)
    exact ((h3.add continuousAt_const).add (((h2.pow 2).div_const 4).mul continuousAt_const)).sub hΩ
  have hev1 : ∀ᶠ η in 𝓝 η₀,
      centerParamMap α₀ β₀ μ₀ η ∈ Metric.ball P₀ δP_rf ∧
      leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0 ∈
        Metric.ball (homDWProfile μ₀ 1 0) δx_rf ∧
      η.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
        η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) ∧
      |η.2.1 - s₀| < 1 ∧
      |α₀ * η.2.1 / 2 - κ₀| < κ₀ / 8 ∧
      ContDiffAt ℝ (5 : ℕ)
        (fun η' ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η') 0) η := by
    have he1 : ∀ᶠ η in 𝓝 η₀, centerParamMap α₀ β₀ μ₀ η ∈ Metric.ball P₀ δP_rf :=
      hP_cd.continuousAt.eventually (by rw [hPm0]; exact Metric.ball_mem_nhds P₀ hδP_rf)
    have he2 : ∀ᶠ η in 𝓝 η₀,
        leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0 ∈
          Metric.ball (homDWProfile μ₀ 1 0) δx_rf :=
      huL_cd.continuousAt.eventually (by dsimp only; rw [huL0]; exact Metric.ball_mem_nhds _ hδx_rf)
    have he3 : ∀ᶠ η : ℝ × ℝ × ℝ in 𝓝 η₀, η.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by norm_num [η₀]) (by norm_num [η₀]))
    have he4 : ∀ᶠ η : ℝ × ℝ × ℝ in 𝓝 η₀,
        betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
          η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) :=
      (hrad_cont.eventually (Ioi_mem_nhds (by
        change 0 < h₀ + μ₀ + s₀ ^ 2 / 4 * (1 - α₀ ^ 2) - (betaMinus β₀ 0 / α₀ + s₀ ^ 2 / 2)
        rw [hrad_val]; positivity))).mono fun _ h ↦ sub_pos.mp h
    have hs_c : ContinuousAt (fun η : ℝ × ℝ × ℝ ↦ η.2.1) η₀ :=
      (continuous_fst.comp continuous_snd).continuousAt
    have he5 : ∀ᶠ η : ℝ × ℝ × ℝ in 𝓝 η₀, |η.2.1 - s₀| < 1 :=
      ((hs_c.sub continuousAt_const).abs).eventually (Iio_mem_nhds (by simp [η₀]))
    have he6 : ∀ᶠ η : ℝ × ℝ × ℝ in 𝓝 η₀, |α₀ * η.2.1 / 2 - κ₀| < κ₀ / 8 :=
      ((((hs_c.const_mul α₀).div_const 2).sub continuousAt_const).abs).eventually (Iio_mem_nhds (by
        change |α₀ * s₀ / 2 - κ₀| < κ₀ / 8
        rw [show α₀ * s₀ / 2 - κ₀ = 0 by dsimp [s₀]; field_simp [hα₀.ne']; ring, abs_zero]
        positivity))
    have he7 := (huL_cd.of_le (m := (5 : ℕ)) (by simp)).eventually (by simp)
    filter_upwards [he1, he2, he3, he4, he5, he6, he7] with η h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hev1
  -- Compact box `K₀` containing all trapped states `(u η ξ, η)` for `η ∈ closedBall η₀ (δ₁ / 2)`
  let K₀ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {x | x.1.1 ∈ Set.Icc 0 Real.pi ∧ |x.1.2.1| ≤ M_z ∧ |x.1.2.2| ≤ M_z ∧
      x.1.2.2 ≤ x.2.2.1 / 2 - c_q ∧ x.2 ∈ Metric.closedBall η₀ (δ₁ / 2)}
  obtain ⟨B, hB_ge, hK₀_bd⟩ := centerField_box_bounds (α₀ := α₀) (β₀ := β₀) (μ₀ := μ₀)
    (M_z := M_z) (δ₁ := δ₁) hc_q fun y hy ↦
      (hball₁ y (Metric.closedBall_subset_ball (by linarith) hy)).2.2.1
  have hB_pos : 0 < B := by linarith
  set M_q : ℝ := |s₀| / 2 + 1 + M_z
  have hM_q : 0 < M_q := by positivity
  set r_t : ℝ := min (κ₀ / 8) (ε / 32)
  have hr_t : 0 < r_t := lt_min (by positivity) (by positivity)
  set M_cross : ℝ := (1 + M_z ^ 2 + M_z ^ 2 + |μ₀|) + (4 * |β₀| + 2 * M_z ^ 2) + 1
  have hM_cross : 0 < M_cross := by positivity
  -- Choose `T₀ ≥ max T_init 1` sufficiently large for all asymptotic smallness conditions
  have htend_e1 : Tendsto (fun T : ℝ ↦
      B * C_tr ^ 2 / (2 * cθ) * Real.exp (-2 * cθ * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-2 * cθ * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h1.const_mul (B * C_tr ^ 2 / (2 * cθ))
  have htend_e2 : Tendsto (fun T : ℝ ↦ C_tr * Real.exp (-cθ * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-cθ * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using h1.const_mul C_tr
  have hT_ev := ((eventually_ge_atTop (max T_init 1)).and
    ((htend_e1.eventually (Iio_mem_nhds (show (0 : ℝ) < r_t ^ 2 / (2 * M_q) by positivity))).and
    ((htend_e2.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    ((htend_e2.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (4 * M_cross) by positivity))).and
    (htend_e2.eventually (Iio_mem_nhds (show (0 : ℝ) <
      Real.sqrt (ε / (16 * M_z + 1)) by positivity)))))))
  obtain ⟨T₀, hT₀_ge, hT₀_H, hT₀_half, hT₀_cr, hT₀_diag⟩ := hT_ev.exists
  have hT₀_init : T_init ≤ T₀ := (le_max_left _ _).trans hT₀_ge
  have hT₀_one : 1 ≤ T₀ := (le_max_right _ _).trans hT₀_ge
  have hT₀_nn : 0 ≤ T₀ := by linarith
  -- Continuity of `η ↦ centerH (u η T₀, η)` at `η₀` where its value is `0`
  obtain ⟨hH_T0_cont, hH_T0_zero⟩ := center_uniform_trapping_T0_cont (β₀ := β₀) hα₀ hμ₀ hT₀_nn
  have hH_ev : ∀ᶠ η in 𝓝 η₀, |centerH α₀ β₀ μ₀ (u η T₀, η)| < r_t ^ 2 / (2 * M_q) :=
    hH_T0_cont.abs.eventually (Iio_mem_nhds (by dsimp only; rw [hH_T0_zero, abs_zero]; positivity))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hH_ev
  refine ⟨min (δ₁ / 2) δ₂, lt_min (by positivity) hδ₂, T₀, hT₀_one, cθ, hcθ, C_tr, hC_tr,
    ε, hε, lam, hlam, B, hB_ge, le_rfl, le_rfl, fun η hη ↦ ?_⟩
  have hη1 : η ∈ Metric.ball η₀ δ₁ :=
    Metric.ball_subset_ball (by linarith [min_le_left (δ₁ / 2) δ₂]) hη
  have hη1_cb : η ∈ Metric.closedBall η₀ (δ₁ / 2) :=
    (Metric.mem_ball.mp hη).le.trans (min_le_left _ _)
  have hη2 : η ∈ Metric.ball η₀ δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) hη
  obtain ⟨hP_ball, hx_ball, hccp_half, hcenter, hs_close, hαs_close, huL_cd_η⟩ := hball₁ η hη1
  have hccp_Ioo : η.1 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hccp_half.1], by linarith [hccp_half.2]⟩
  obtain ⟨hsol_rf, hθ_Ioo, _, hθ_exp, htr_rf, hH_ex, _, _⟩ :=
    hrf (centerParamMap α₀ β₀ μ₀ η) hP_ball (by simp [centerParamMap_apply])
      (by simpa [centerParamMap_apply] using hcenter) _ hx_ball
  have hP_cd_η : ContDiffAt ℝ (⊤ : ℕ∞) (centerParamMap α₀ β₀ μ₀) η :=
    contDiffAt_centerParamMap (by linarith [hccp_Ioo.2])
  have hH_ex' : ∃ H_lim : ℝ, H_lim ≤ 0 ∧
      Tendsto (fun ξ ↦ centerH α₀ β₀ μ₀ (u η ξ, η)) atTop (𝓝 H_lim) := by
    obtain ⟨H_lim, hH_le, hH_tend⟩ := hH_ex
    refine ⟨H_lim, hH_le, hH_tend.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun ξ hξ ↦ ?_)⟩
    dsimp only [u]; rw [centerH_apply, centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ η hξ]
  -- Helper: `(u η ξ, η) ∈ K₀` for every `ξ ≥ T₀`
  have hmemK : ∀ ξ ≥ T₀, (u η ξ, η) ∈ K₀ := by
    intro ξ hξ
    have hξ_nn : 0 ≤ ξ := by linarith
    have hξ_init : T_init ≤ ξ := hT₀_init.trans hξ
    have hu_eq := centerSol_eq_rightFlowSol_of_nonneg (β₀ := β₀) hα₀ hμ₀ η hξ_nn
    obtain ⟨hq_le, hp_bd, hq_bd⟩ := htr_rf ξ hξ_init
    have hθ_mem := hθ_Ioo ξ hξ_nn
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, hη1_cb⟩
    · dsimp only [u]; rw [hu_eq]; exact hθ_mem.1.le
    · dsimp only [u]; rw [hu_eq]; exact hθ_mem.2.le
    · dsimp only [u]; rw [hu_eq]; exact hp_bd
    · dsimp only [u]; rw [hu_eq]; exact hq_bd
    · dsimp only [u]; rw [hu_eq]
      have hsub : (centerParamMap α₀ β₀ μ₀ η).2.2.2.2.2.1 / 2 - c_q = η.2.1 / 2 - c_q := by
        simp [centerParamMap_apply]
      exact hq_le.trans_eq hsub
  -- ODE derivative and `centerH` derivative for `ξ ≥ T₀`
  have hu_hd : ∀ ξ ≥ T₀, HasDerivAt (u η) (centerField α₀ β₀ μ₀ (u η ξ, η)) ξ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := by linarith
    have hev : u η =ᶠ[𝓝 ξ]
        rightFlowSol (centerParamMap α₀ β₀ μ₀ η)
          (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ η) 0) :=
      Filter.mem_of_superset (Ioi_mem_nhds hξ_pos) fun s hs ↦
        centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ η hs.le
    have h1 := (hsol_rf ξ hξ_pos.le).1.congr_of_eventuallyEq hev
    rw [← centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ η hξ_pos.le] at h1
    rwa [centerField_apply]
  have hH_hd : ∀ ξ ≥ T₀,
      HasDerivAt (fun τ ↦ centerH α₀ β₀ μ₀ (u η τ, η))
        ((1 + Real.cos (u η ξ).1) * centerHFactor α₀ β₀ μ₀ (u η ξ, η)) ξ := by
    intro ξ hξ
    have hqne : (u η ξ).2.2 ≠ η.2.1 / 2 := by linarith [(hmemK ξ hξ).2.2.2.1]
    have hhd := hu_hd ξ hξ
    rw [centerField_apply, centerParamMap_apply] at hhd
    have hres := hasDerivAt_hamiltonianPiDiff_along_coherent2 hα₀.ne' hccp_Ioo rfl hcenter hqne hhd
    dsimp only at hres
    rw [Real.sq_sqrt (sub_pos.mpr hcenter).le] at hres
    simpa only [centerH_apply, centerHFactor_apply, centerParamMap_apply] using hres
  -- Uniform bound `|centerH (u η ξ, η)| < r_t^2 / M_q` for all `ξ ≥ T₀`
  have hH_small : ∀ ξ ≥ T₀, |centerH α₀ β₀ μ₀ (u η ξ, η)| < r_t ^ 2 / M_q := by
    intro ξ hξ
    have hincr := abs_sub_le_of_hasDerivAt_abs_le_exp (T₀ := T₀) (M := B * C_tr ^ 2)
      (lam := 2 * cθ) (by positivity) (by positivity) hH_hd (fun s hs ↦ by
        rw [abs_mul]
        have hcos_le : |1 + Real.cos (u η s).1| ≤ C_tr ^ 2 * Real.exp (-(2 * cθ) * s) := by
          have h1 := abs_one_add_cos_le_sq (u η s).1
          have hs_nn : 0 ≤ s := by linarith
          have hu_eq := centerSol_eq_rightFlowSol_of_nonneg (β₀ := β₀) hα₀ hμ₀ η hs_nn
          obtain ⟨hpos, hle⟩ := hθ_exp s (hT₀_init.trans hs)
          rw [← hu_eq] at hpos hle
          have hsq : (Real.pi - (u η s).1) ^ 2 ≤ (C_tr * Real.exp (-cθ * s)) ^ 2 :=
            pow_le_pow_left₀ hpos.le hle 2
          refine h1.trans (hsq.trans_eq ?_)
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have hHF_le : |centerHFactor α₀ β₀ μ₀ (u η s, η)| ≤ B :=
          (hK₀_bd _ (hmemK s hs)).2.2.2.2.2.1
        calc
          |1 + Real.cos (u η s).1| * |centerHFactor α₀ β₀ μ₀ (u η s, η)|
            ≤ (C_tr ^ 2 * Real.exp (-(2 * cθ) * s)) * B :=
              mul_le_mul hcos_le hHF_le (abs_nonneg _) (by positivity)
          _ = B * C_tr ^ 2 * Real.exp (-(2 * cθ) * s) := by ring) hξ
    have hT0_lt : |centerH α₀ β₀ μ₀ (u η T₀, η)| < r_t ^ 2 / (2 * M_q) := hball₂ η hη2
    have h1 : |centerH α₀ β₀ μ₀ (u η ξ, η)| ≤
        |centerH α₀ β₀ μ₀ (u η ξ, η) - centerH α₀ β₀ μ₀ (u η T₀, η)| +
        |centerH α₀ β₀ μ₀ (u η T₀, η)| := by
      simpa using abs_add_le (centerH α₀ β₀ μ₀ (u η ξ, η) - centerH α₀ β₀ μ₀ (u η T₀, η))
        (centerH α₀ β₀ μ₀ (u η T₀, η))
    have h2 : B * C_tr ^ 2 / (2 * cθ) * Real.exp (-(2 * cθ) * T₀) < r_t ^ 2 / (2 * M_q) := by
      simpa [neg_mul] using hT₀_H
    have hhalf : r_t ^ 2 / (2 * M_q) + r_t ^ 2 / (2 * M_q) = r_t ^ 2 / M_q := by
      field_simp [hM_q.ne']; ring
    linarith
  refine ⟨hccp_half, hcenter, hH_ex', fun ξ hξ ↦ ?_⟩
  have hξ_nn : 0 ≤ ξ := by linarith
  have hξ_pos : 0 < ξ := by linarith
  have hξ_init : T_init ≤ ξ := hT₀_init.trans hξ
  have hu_eq := centerSol_eq_rightFlowSol_of_nonneg (β₀ := β₀) hα₀ hμ₀ η hξ_nn
  have hxK := hmemK ξ hξ
  obtain ⟨hθ_pos, hθ_le⟩ := hθ_exp ξ hξ_init
  rw [← hu_eq] at hθ_pos hθ_le
  -- Smoothness of `(ξ', η') ↦ u η' ξ'` at `(ξ, η)`
  have hu_cd_bi : ContDiffAt ℝ (5 : ℕ) (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ u q.2 q.1) (ξ, η) := by
    have hev : (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ u q.2 q.1) =ᶠ[𝓝 (ξ, η)]
        fun q : ℝ × (ℝ × ℝ × ℝ) ↦ rightFlowSol (centerParamMap α₀ β₀ μ₀ q.2)
          (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ q.2) 0) q.1 := by
      filter_upwards [(continuous_fst.continuousAt.eventually (Ioi_mem_nhds hξ_pos))] with q hq
      exact centerSol_eq_rightFlowSol_of_nonneg hα₀ hμ₀ q.2 hq.le
    have hcomp : ContDiffAt ℝ (5 : ℕ)
        (fun q : ℝ × (ℝ × ℝ × ℝ) ↦ (centerParamMap α₀ β₀ μ₀ q.2,
          leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_le (centerParamMap α₀ β₀ μ₀ q.2) 0, q.1))
        (ξ, η) :=
      ((hP_cd_η.of_le (by simp)).comp (ξ, η) contDiffAt_snd).prodMk
        ((huL_cd_η.comp (ξ, η) contDiffAt_snd).prodMk contDiffAt_fst)
    exact (ContDiffAt.comp
      (g := fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
      (ξ, η) ((hsol_rf ξ hξ_nn).2.of_le (by simp)) hcomp).congr_of_eventuallyEq hev
  obtain ⟨hcdH, hcos_p, hdot⟩ := center_uniform_trapping_pt_bounds hα₀ hκ₀ hM_q hr_t hε
    hC_tr hcθ hM_cross rfl rfl hccp_half hcenter hs_close hαs_close hT₀_half hT₀_cr hT₀_diag
    hξ hθ_pos hθ_le hxK.2.1 hxK.2.2.1 (by linarith [hxK.2.2.2.1]) (hH_small ξ hξ)
    (min_le_left _ _) (min_le_right _ _)
  obtain ⟨hcdF, hcdHF, hbd1, hbd2, hbd3, hbd4, hbd5, hbd6, hbd7⟩ := hK₀_bd _ hxK
  exact ⟨hu_hd ξ hξ, hu_cd_bi, hcdF, hcdHF, hcdH, hH_hd ξ hξ,
    hθ_pos, hθ_le, hcos_p, hdot, hbd1, hbd2, hbd3, hbd4, hbd5, hbd6, hbd7⟩


end Papers.arxiv_1907_07470
end
