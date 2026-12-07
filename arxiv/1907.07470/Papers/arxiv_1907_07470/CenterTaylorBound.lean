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

public import Papers.arxiv_1907_07470.CenterTrapping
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactness.Compact


/-!
# Center-Case Uniform Cubic-Remainder Energy Expansion (`arXiv:1907.07470`)

This module proves `Papers.arxiv_1907_07470.centerHamiltonianLim_taylor_bound`, establishing the
uniform cubic-remainder expansion (`eq:second order approx`, `main.tex:1079-1084`):
$$|H_{\lim}(\eta) - Q_{\mathrm{center}}(s - s_0, h - h_0)| \le C \|\eta - \eta_0\|^3$$
for all $\eta = (c_p, s, h)$ in a neighborhood of $\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$,
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology Set

private lemma norm_add3_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h1 := norm_add_le (a + b) c
  have h2 := norm_add_le a b
  linarith only [h1, h2]

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b + c) d
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le a b
  linarith only [h1, h2, h3]

private lemma norm_add5_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_add_le (a + b + c + d) e
  have h2 := norm_add4_le a b c d
  linarith only [h1, h2]

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  norm_add4_le a b c d

private lemma clm3_opNorm_le
    (L : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ]
      ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ × ℝ × ℝ)
    (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖L u u u‖ ≤ ‖L‖ * ‖u‖ * ‖u‖ * ‖u‖ := by
  have h1 : ‖(L u u) u‖ ≤ ‖L u u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (L u u) u
  have h2 : ‖(L u) u‖ ≤ ‖L u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (L u) u
  have h3 : ‖L u‖ ≤ ‖L‖ * ‖u‖ := ContinuousLinearMap.le_opNorm L u
  have hnu : 0 ≤ ‖u‖ := norm_nonneg u
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 hnu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hnu) hnu))

private lemma clm2_opNorm_real_le
    (L : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ)
    (u v : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖L u v‖ ≤ ‖L‖ * ‖u‖ * ‖v‖ :=
  ((L u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg v))

private lemma clm3_opNorm_real_le
    (L : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ]
      ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ)
    (u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖L u u u‖ ≤ ‖L‖ * ‖u‖ * ‖u‖ * ‖u‖ := by
  have h1 : ‖(L u u) u‖ ≤ ‖L u u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (L u u) u
  have h2 : ‖(L u) u‖ ≤ ‖L u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (L u) u
  have h3 : ‖L u‖ ≤ ‖L‖ * ‖u‖ := ContinuousLinearMap.le_opNorm L u
  have hnu : 0 ≤ ‖u‖ := norm_nonneg u
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 hnu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hnu) hnu))

private lemma bound_centerHFactor_derivs
    {HF : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ}
    {U_fn : ℝ → ℝ × ℝ × ℝ} {η₀ v : ℝ × ℝ × ℝ} {t B A₁ A₂ A₃ nv ε s : ℝ}
    (hB_pos : 0 < B) (hA1 : 0 ≤ A₁ + 1) (hA2 : 0 ≤ A₂) (_hA3 : 0 ≤ A₃) (hnv : 0 ≤ nv)
    (hHF0 : ‖fderiv ℝ HF (U_fn t, η₀ + t • v)‖ ≤ B)
    (hHF1 : ‖fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v)‖ ≤ B)
    (hHF2 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ HF)) (U_fn t, η₀ + t • v)‖ ≤ B)
    (hpair : ‖(deriv U_fn t, v)‖ ≤ (A₁ + 1) * nv * Real.exp (ε * s))
    (hpair2 : ‖(iteratedDeriv 2 U_fn t, (0 : ℝ × ℝ × ℝ))‖ ≤ A₂ * nv ^ 2 * Real.exp (2 * ε * s))
    (hpair3 : ‖(iteratedDeriv 3 U_fn t, (0 : ℝ × ℝ × ℝ))‖ ≤ A₃ * nv ^ 3 * Real.exp (3 * ε * s))
    (hf1 : deriv (fun r ↦ HF (U_fn r, η₀ + r • v)) t =
      fderiv ℝ HF (U_fn t, η₀ + t • v) (deriv U_fn t, v))
    (hf2 : iteratedDeriv 2 (fun r ↦ HF (U_fn r, η₀ + r • v)) t =
      fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (deriv U_fn t, v) +
        fderiv ℝ HF (U_fn t, η₀ + t • v) (iteratedDeriv 2 U_fn t, 0))
    (hf3 : iteratedDeriv 3 (fun r ↦ HF (U_fn r, η₀ + r • v)) t =
      fderiv ℝ (fderiv ℝ (fderiv ℝ HF)) (U_fn t, η₀ + t • v)
          (deriv U_fn t, v) (deriv U_fn t, v) (deriv U_fn t, v) +
        fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (iteratedDeriv 2 U_fn t, 0) (deriv U_fn t, v) +
        fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (iteratedDeriv 2 U_fn t, 0) +
        fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (iteratedDeriv 2 U_fn t, 0) +
        fderiv ℝ HF (U_fn t, η₀ + t • v) (iteratedDeriv 3 U_fn t, 0)) :
    |deriv (fun r ↦ HF (U_fn r, η₀ + r • v)) t| ≤ B * (A₁ + 1) * nv * Real.exp (ε * s) ∧
    |iteratedDeriv 2 (fun r ↦ HF (U_fn r, η₀ + r • v)) t| ≤
      B * ((A₁ + 1) ^ 2 + A₂) * nv ^ 2 * Real.exp (2 * ε * s) ∧
    |iteratedDeriv 3 (fun r ↦ HF (U_fn r, η₀ + r • v)) t| ≤
      B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃) * nv ^ 3 * Real.exp (3 * ε * s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.norm_eq_abs, hf1]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hHF0 hpair (norm_nonneg _) hB_pos.le)).trans_eq (by ring)
  · rw [← Real.norm_eq_abs, hf2]
    have hexp2 : Real.exp (ε * s) * Real.exp (ε * s) = Real.exp (2 * ε * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha : ‖fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (deriv U_fn t, v)‖ ≤
        B * (A₁ + 1) ^ 2 * nv ^ 2 * Real.exp (2 * ε * s) := by
      have h1 := clm2_opNorm_real_le
        (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v)) (deriv U_fn t, v) (deriv U_fn t, v)
      have h2 := mul_le_mul (mul_le_mul hHF1 hpair (norm_nonneg _) hB_pos.le)
        hpair (norm_nonneg _) (by positivity)
      exact h1.trans (h2.trans_eq (by rw [← hexp2]; ring))
    have hb : ‖fderiv ℝ HF (U_fn t, η₀ + t • v) (iteratedDeriv 2 U_fn t, 0)‖ ≤
        B * A₂ * nv ^ 2 * Real.exp (2 * ε * s) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hHF0 hpair2 (norm_nonneg _) hB_pos.le)).trans_eq (by ring)
    have htri := norm_add_le
      (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (deriv U_fn t, v))
      (fderiv ℝ HF (U_fn t, η₀ + t • v) (iteratedDeriv 2 U_fn t, 0))
    have hrhs : B * (A₁ + 1) ^ 2 * nv ^ 2 * Real.exp (2 * ε * s) +
        B * A₂ * nv ^ 2 * Real.exp (2 * ε * s) =
        B * ((A₁ + 1) ^ 2 + A₂) * nv ^ 2 * Real.exp (2 * ε * s) := by ring
    linarith only [htri, ha, hb, hrhs]
  · rw [← Real.norm_eq_abs, hf3]
    have hexp3 : Real.exp (ε * s) * Real.exp (ε * s) * Real.exp (ε * s) =
        Real.exp (3 * ε * s) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp21 : Real.exp (2 * ε * s) * Real.exp (ε * s) = Real.exp (3 * ε * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ HF)) (U_fn t, η₀ + t • v)
        (deriv U_fn t, v) (deriv U_fn t, v) (deriv U_fn t, v)‖ ≤
        B * (A₁ + 1) ^ 3 * nv ^ 3 * Real.exp (3 * ε * s) := by
      have h1 := clm3_opNorm_real_le
        (fderiv ℝ (fderiv ℝ (fderiv ℝ HF)) (U_fn t, η₀ + t • v)) (deriv U_fn t, v)
      have h2 := mul_le_mul (mul_le_mul (mul_le_mul hHF2 hpair
        (norm_nonneg _) hB_pos.le) hpair (norm_nonneg _) (by positivity))
        hpair (norm_nonneg _) (by positivity)
      exact h1.trans (h2.trans_eq (by rw [← hexp3]; ring))
    have hb : ‖fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v)
        (iteratedDeriv 2 U_fn t, 0) (deriv U_fn t, v)‖ ≤
        B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * s) := by
      have h1 := clm2_opNorm_real_le
        (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v)) (iteratedDeriv 2 U_fn t, 0) (deriv U_fn t, v)
      have h2 := mul_le_mul (mul_le_mul hHF1 hpair2
        (norm_nonneg _) hB_pos.le) hpair (norm_nonneg _) (by positivity)
      exact h1.trans (h2.trans_eq (by rw [← hexp21]; ring))
    have hc : ‖fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v)
        (deriv U_fn t, v) (iteratedDeriv 2 U_fn t, 0)‖ ≤
        B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * s) := by
      have h1 := clm2_opNorm_real_le
        (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v)) (deriv U_fn t, v) (iteratedDeriv 2 U_fn t, 0)
      have h2 := mul_le_mul (mul_le_mul hHF1 hpair
        (norm_nonneg _) hB_pos.le) hpair2 (norm_nonneg _) (by positivity)
      exact h1.trans (h2.trans_eq (by rw [← hexp21]; ring))
    have hd : ‖fderiv ℝ HF (U_fn t, η₀ + t • v) (iteratedDeriv 3 U_fn t, 0)‖ ≤
        B * A₃ * nv ^ 3 * Real.exp (3 * ε * s) :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hHF0 hpair3 (norm_nonneg _) hB_pos.le)).trans_eq (by ring)
    have htri := norm_add5_le
      (fderiv ℝ (fderiv ℝ (fderiv ℝ HF)) (U_fn t, η₀ + t • v)
        (deriv U_fn t, v) (deriv U_fn t, v) (deriv U_fn t, v))
      (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (iteratedDeriv 2 U_fn t, 0) (deriv U_fn t, v))
      (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (iteratedDeriv 2 U_fn t, 0))
      (fderiv ℝ (fderiv ℝ HF) (U_fn t, η₀ + t • v) (deriv U_fn t, v) (iteratedDeriv 2 U_fn t, 0))
      (fderiv ℝ HF (U_fn t, η₀ + t • v) (iteratedDeriv 3 U_fn t, 0))
    have hrhs : B * (A₁ + 1) ^ 3 * nv ^ 3 * Real.exp (3 * ε * s) +
        B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * s) +
        B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * s) +
        B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * s) +
        B * A₃ * nv ^ 3 * Real.exp (3 * ε * s) =
        B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃) * nv ^ 3 * Real.exp (3 * ε * s) := by ring
    linarith only [htri, ha, hb, hc, hd, hrhs]

private lemma leibniz3_exp_bound
    {c0 c1 c2 c3 f0 f1 f2 f3 C_tr A_θ1 A₂ A₃ B F₁ F₂ F₃ nv cθ ε lam γ s : ℝ}
    (hcθ : 0 < cθ) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hε_c : ε ≤ cθ / 12) (hε_l : ε ≤ lam / 12) (hγ_c : γ ≤ cθ / 2) (hγ_l : γ ≤ lam / 2)
    (hC_tr : 0 ≤ C_tr) (hA1 : 0 ≤ A_θ1) (hA2 : 0 ≤ A₂) (hA3 : 0 ≤ A₃) (hB : 0 ≤ B)
    (hF1 : 0 ≤ F₁) (hF2 : 0 ≤ F₂) (hF3 : 0 ≤ F₃) (hnv : 0 ≤ nv)
    (hc0 : |c0| ≤ C_tr ^ 2 * Real.exp (-2 * cθ * s))
    (hc1 : |c1| ≤ C_tr * Real.exp (-cθ * s) * (A_θ1 * nv * Real.exp (-lam * s)))
    (hc2 : |c2| ≤ A_θ1 ^ 2 * nv ^ 2 * Real.exp (-2 * lam * s) +
      C_tr * Real.exp (-cθ * s) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)))
    (hc3 : |c3| ≤ C_tr * Real.exp (-cθ * s) * (A_θ1 ^ 3 * nv ^ 3 * Real.exp (-3 * lam * s)) +
      3 * (A_θ1 * nv * Real.exp (-lam * s)) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)) +
      C_tr * Real.exp (-cθ * s) * (A₃ * nv ^ 3 * Real.exp (3 * ε * s)))
    (hf0 : |f0| ≤ B)
    (hf1 : |f1| ≤ F₁ * nv * Real.exp (ε * s))
    (hf2 : |f2| ≤ F₂ * nv ^ 2 * Real.exp (2 * ε * s))
    (hf3 : |f3| ≤ F₃ * nv ^ 3 * Real.exp (3 * ε * s)) :
    |c3 * f0 + 3 * c2 * f1 + 3 * c1 * f2 + c0 * f3| ≤
      ((C_tr * A_θ1 ^ 3 + 3 * A_θ1 * A₂ + C_tr * A₃) * B +
        3 * (A_θ1 ^ 2 + C_tr * A₂) * F₁ +
        3 * (C_tr * A_θ1) * F₂ +
        C_tr ^ 2 * F₃) * nv ^ 3 * Real.exp (-γ * s) := by
  have hexp_le : ∀ e : ℝ, e ≤ -γ → Real.exp (e * s) ≤ Real.exp (-γ * s) := fun e he ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hs)
  have hP4 : |c0 * f3| ≤ C_tr ^ 2 * F₃ * nv ^ 3 * Real.exp (-γ * s) := by
    rw [abs_mul]
    have h1 := mul_le_mul hc0 hf3 (abs_nonneg _) (by positivity)
    have h2 : Real.exp (-2 * cθ * s) * Real.exp (3 * ε * s) ≤ Real.exp (-γ * s) := by
      rw [← Real.exp_add, show -2 * cθ * s + 3 * ε * s = (-2 * cθ + 3 * ε) * s by ring]
      exact hexp_le _ (by linarith only [hcθ, hε_c, hγ_c])
    have h3 : 0 ≤ C_tr ^ 2 * F₃ * nv ^ 3 := by positivity
    calc
      _ ≤ C_tr ^ 2 * F₃ * nv ^ 3 * (Real.exp (-2 * cθ * s) * Real.exp (3 * ε * s)) := by
        linarith only [h1]
      _ ≤ C_tr ^ 2 * F₃ * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2 h3
  have hP3 : |3 * c1 * f2| ≤ 3 * (C_tr * A_θ1) * F₂ * nv ^ 3 * Real.exp (-γ * s) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hc1' : 3 * |c1| ≤ 3 * (C_tr * Real.exp (-cθ * s) * (A_θ1 * nv * Real.exp (-lam * s))) :=
      mul_le_mul_of_nonneg_left hc1 (by norm_num)
    have h1 := mul_le_mul hc1' hf2 (abs_nonneg f2) (by positivity)
    have h2 : Real.exp (-cθ * s) * Real.exp (-lam * s) * Real.exp (2 * ε * s) ≤
        Real.exp (-γ * s) := by
      rw [← Real.exp_add, ← Real.exp_add,
        show -cθ * s + -lam * s + 2 * ε * s = (-cθ - lam + 2 * ε) * s by ring]
      exact hexp_le _ (by linarith only [hcθ, hlam, hε_c, hγ_c])
    have h3 : 0 ≤ 3 * (C_tr * A_θ1) * F₂ * nv ^ 3 := by positivity
    calc
      _ ≤ 3 * (C_tr * A_θ1) * F₂ * nv ^ 3 *
          (Real.exp (-cθ * s) * Real.exp (-lam * s) * Real.exp (2 * ε * s)) := by
        linarith only [h1]
      _ ≤ 3 * (C_tr * A_θ1) * F₂ * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2 h3
  have hP2 : |3 * c2 * f1| ≤ 3 * (A_θ1 ^ 2 + C_tr * A₂) * F₁ * nv ^ 3 * Real.exp (-γ * s) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hprod := mul_le_mul hc2 hf1 (abs_nonneg _) (by positivity)
    have h2a : Real.exp (-2 * lam * s) * Real.exp (ε * s) ≤ Real.exp (-γ * s) := by
      rw [← Real.exp_add, show -2 * lam * s + ε * s = (-2 * lam + ε) * s by ring]
      exact hexp_le _ (by linarith only [hlam, hε_l, hγ_l])
    have h2b : Real.exp (-cθ * s) * Real.exp (2 * ε * s) * Real.exp (ε * s) ≤
        Real.exp (-γ * s) := by
      rw [← Real.exp_add, ← Real.exp_add,
        show -cθ * s + 2 * ε * s + ε * s = (-cθ + 3 * ε) * s by ring]
      exact hexp_le _ (by linarith only [hcθ, hε_c, hγ_c])
    have ha : A_θ1 ^ 2 * nv ^ 2 * Real.exp (-2 * lam * s) * (F₁ * nv * Real.exp (ε * s)) ≤
        A_θ1 ^ 2 * F₁ * nv ^ 3 * Real.exp (-γ * s) := by
      have h3 : 0 ≤ A_θ1 ^ 2 * F₁ * nv ^ 3 := by positivity
      calc
        _ = A_θ1 ^ 2 * F₁ * nv ^ 3 * (Real.exp (-2 * lam * s) * Real.exp (ε * s)) := by ring
        _ ≤ A_θ1 ^ 2 * F₁ * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2a h3
    have hb : C_tr * Real.exp (-cθ * s) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)) *
        (F₁ * nv * Real.exp (ε * s)) ≤
        C_tr * A₂ * F₁ * nv ^ 3 * Real.exp (-γ * s) := by
      have h3 : 0 ≤ C_tr * A₂ * F₁ * nv ^ 3 := by positivity
      calc
        _ = C_tr * A₂ * F₁ * nv ^ 3 *
            (Real.exp (-cθ * s) * Real.exp (2 * ε * s) * Real.exp (ε * s)) := by ring
        _ ≤ C_tr * A₂ * F₁ * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2b h3
    have hsplit : (A_θ1 ^ 2 * nv ^ 2 * Real.exp (-2 * lam * s) +
        C_tr * Real.exp (-cθ * s) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s))) *
        (F₁ * nv * Real.exp (ε * s)) =
        A_θ1 ^ 2 * nv ^ 2 * Real.exp (-2 * lam * s) * (F₁ * nv * Real.exp (ε * s)) +
        C_tr * Real.exp (-cθ * s) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)) *
          (F₁ * nv * Real.exp (ε * s)) := by ring
    linarith only [hprod, hsplit, ha, hb]
  have hP1 : |c3 * f0| ≤
      (C_tr * A_θ1 ^ 3 + 3 * A_θ1 * A₂ + C_tr * A₃) * B * nv ^ 3 * Real.exp (-γ * s) := by
    rw [abs_mul]
    have hprod := mul_le_mul hc3 hf0 (abs_nonneg _) (by positivity)
    have h2a : Real.exp (-cθ * s) * Real.exp (-3 * lam * s) ≤ Real.exp (-γ * s) := by
      rw [← Real.exp_add, show -cθ * s + -3 * lam * s = (-cθ - 3 * lam) * s by ring]
      exact hexp_le _ (by linarith only [hcθ, hlam, hγ_c])
    have h2b : Real.exp (-lam * s) * Real.exp (2 * ε * s) ≤ Real.exp (-γ * s) := by
      rw [← Real.exp_add, show -lam * s + 2 * ε * s = (-lam + 2 * ε) * s by ring]
      exact hexp_le _ (by linarith only [hlam, hε_l, hγ_l])
    have h2c : Real.exp (-cθ * s) * Real.exp (3 * ε * s) ≤ Real.exp (-γ * s) := by
      rw [← Real.exp_add, show -cθ * s + 3 * ε * s = (-cθ + 3 * ε) * s by ring]
      exact hexp_le _ (by linarith only [hcθ, hε_c, hγ_c])
    have ha : C_tr * Real.exp (-cθ * s) * (A_θ1 ^ 3 * nv ^ 3 * Real.exp (-3 * lam * s)) * B ≤
        C_tr * A_θ1 ^ 3 * B * nv ^ 3 * Real.exp (-γ * s) := by
      have h3 : 0 ≤ C_tr * A_θ1 ^ 3 * B * nv ^ 3 := by positivity
      calc
        _ = C_tr * A_θ1 ^ 3 * B * nv ^ 3 * (Real.exp (-cθ * s) * Real.exp (-3 * lam * s)) := by
          ring
        _ ≤ C_tr * A_θ1 ^ 3 * B * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2a h3
    have hb : 3 * (A_θ1 * nv * Real.exp (-lam * s)) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)) * B ≤
        3 * A_θ1 * A₂ * B * nv ^ 3 * Real.exp (-γ * s) := by
      have h3 : 0 ≤ 3 * A_θ1 * A₂ * B * nv ^ 3 := by positivity
      calc
        _ = 3 * A_θ1 * A₂ * B * nv ^ 3 * (Real.exp (-lam * s) * Real.exp (2 * ε * s)) := by ring
        _ ≤ 3 * A_θ1 * A₂ * B * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2b h3
    have hc : C_tr * Real.exp (-cθ * s) * (A₃ * nv ^ 3 * Real.exp (3 * ε * s)) * B ≤
        C_tr * A₃ * B * nv ^ 3 * Real.exp (-γ * s) := by
      have h3 : 0 ≤ C_tr * A₃ * B * nv ^ 3 := by positivity
      calc
        _ = C_tr * A₃ * B * nv ^ 3 * (Real.exp (-cθ * s) * Real.exp (3 * ε * s)) := by ring
        _ ≤ C_tr * A₃ * B * nv ^ 3 * Real.exp (-γ * s) := mul_le_mul_of_nonneg_left h2c h3
    have hsplit : (C_tr * Real.exp (-cθ * s) * (A_θ1 ^ 3 * nv ^ 3 * Real.exp (-3 * lam * s)) +
        3 * (A_θ1 * nv * Real.exp (-lam * s)) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)) +
        C_tr * Real.exp (-cθ * s) * (A₃ * nv ^ 3 * Real.exp (3 * ε * s))) * B =
        C_tr * Real.exp (-cθ * s) * (A_θ1 ^ 3 * nv ^ 3 * Real.exp (-3 * lam * s)) * B +
        3 * (A_θ1 * nv * Real.exp (-lam * s)) * (A₂ * nv ^ 2 * Real.exp (2 * ε * s)) * B +
        C_tr * Real.exp (-cθ * s) * (A₃ * nv ^ 3 * Real.exp (3 * ε * s)) * B := by ring
    linarith only [hprod, hsplit, ha, hb, hc]
  have htri := abs_add4_le (c3 * f0) (3 * c2 * f1) (3 * c1 * f2) (c0 * f3)
  linarith only [htri, hP1, hP2, hP3, hP4]

private lemma pair_u1_norm_le {u₁ v : ℝ × ℝ × ℝ} {A₁ ε r : ℝ}
    (hu1 : ‖u₁‖ ≤ A₁ * ‖v‖ * Real.exp (ε * r)) (hA1 : 0 ≤ A₁) (her : 0 ≤ ε * r) :
    ‖(u₁, v)‖ ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * r) := by
  rw [Prod.norm_def]
  have he1 : (1 : ℝ) ≤ Real.exp (ε * r) := Real.one_le_exp her
  have hnv : 0 ≤ ‖v‖ := norm_nonneg v
  have hexp : 0 ≤ Real.exp (ε * r) := (Real.exp_pos _).le
  have h2 : A₁ * ‖v‖ * Real.exp (ε * r) ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * r) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only) hnv) hexp
  have h3 : ‖v‖ ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * r) := by
    calc
      ‖v‖ = 1 * ‖v‖ * 1 := by ring
      _ ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * r) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hA1]) hnv)
          he1 zero_le_one (by positivity)
  exact max_le (hu1.trans h2) h3

private lemma bound1_step {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) →
    ℝ × ℝ × ℝ} {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {u v : ℝ × ℝ × ℝ} {ε B r : ℝ}
    (h1 : dot3 u (fderiv ℝ F x (u, 0)) ≤ ε / 2 * sq3 u)
    (hB : ‖fderiv ℝ F x‖ ≤ B)
    (hB_pos : 0 < B) (hr_nn : 0 ≤ ε * r) :
    2 * dot3 u (fderiv ℝ F x (u, 0) + fderiv ℝ F x (0, v)) ≤
      2 * (ε / 2) * sq3 u + 2 * Real.sqrt (sq3 u) * (2 * B * ‖v‖ * Real.exp (ε * r)) := by
  have hdot_add : dot3 u (fderiv ℝ F x (u, 0) + fderiv ℝ F x (0, v)) =
      dot3 u (fderiv ℝ F x (u, 0)) + dot3 u (fderiv ℝ F x (0, v)) := by
    simp [dot3_apply]; ring
  rw [hdot_add]
  have h2 := dot3_le_sqrt_mul_sqrt u (fderiv ℝ F x (0, v))
  have hnorm_f : ‖fderiv ℝ F x (0, v)‖ ≤ B * ‖v‖ := by
    have h3 := ContinuousLinearMap.le_opNorm (fderiv ℝ F x) ((0 : ℝ × ℝ × ℝ), v)
    have h4 : ‖((0 : ℝ × ℝ × ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hsqrt_f : Real.sqrt (sq3 (fderiv ℝ F x (0, v))) ≤ 2 * B * ‖v‖ * Real.exp (ε * r) := by
    have h3 := (sqrt_sq3_le_two_mul_norm _).trans (mul_le_mul_of_nonneg_left hnorm_f two_pos.le)
    have h4 : (1 : ℝ) ≤ Real.exp (ε * r) := Real.one_le_exp hr_nn
    have h5 : 0 ≤ 2 * (B * ‖v‖) := by positivity
    calc
      Real.sqrt (sq3 (fderiv ℝ F x (0, v))) ≤ 2 * (B * ‖v‖) * 1 := by linarith only [h3]
      _ ≤ 2 * (B * ‖v‖) * Real.exp (ε * r) := mul_le_mul_of_nonneg_left h4 h5
      _ = 2 * B * ‖v‖ * Real.exp (ε * r) := by ring
  have hmul : 2 * dot3 u (fderiv ℝ F x (0, v)) ≤
      2 * Real.sqrt (sq3 u) * (2 * B * ‖v‖ * Real.exp (ε * r)) := by
    have ha := mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left hsqrt_f (Real.sqrt_nonneg (sq3 u)))) two_pos.le
    linarith only [ha]
  linarith only [h1, hmul]

private lemma bound2_step {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) →
    ℝ × ℝ × ℝ} {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {u : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {u₂ : ℝ × ℝ × ℝ} {ε B A₁ nv r : ℝ}
    (h1 : dot3 u₂ (fderiv ℝ F x (u₂, 0)) ≤ ε / 2 * sq3 u₂)
    (hB2 : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B) (hB_pos : 0 < B)
    (hpair : ‖u‖ ≤ (A₁ + 1) * nv * Real.exp (ε * r)) (hnv : 0 ≤ nv) (hA1 : 0 ≤ A₁ + 1) :
    2 * dot3 u₂ (fderiv ℝ F x (u₂, 0) + fderiv ℝ (fderiv ℝ F) x u u) ≤
      2 * (ε / 2) * sq3 u₂ +
        2 * Real.sqrt (sq3 u₂) * (2 * B * (A₁ + 1) ^ 2 * nv ^ 2 * Real.exp (2 * ε * r)) := by
  have hdot_add : dot3 u₂ (fderiv ℝ F x (u₂, 0) + fderiv ℝ (fderiv ℝ F) x u u) =
      dot3 u₂ (fderiv ℝ F x (u₂, 0)) + dot3 u₂ (fderiv ℝ (fderiv ℝ F) x u u) := by
    simp [dot3_apply]; ring
  rw [hdot_add]
  have h2 := dot3_le_sqrt_mul_sqrt u₂ (fderiv ℝ (fderiv ℝ F) x u u)
  have hnorm_f : ‖fderiv ℝ (fderiv ℝ F) x u u‖ ≤
    B * (A₁ + 1) ^ 2 * nv ^ 2 * Real.exp (2 * ε * r) := by
    have h3 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) x u) u).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) x) u)
        (norm_nonneg _))
    have h4 : ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖u‖ * ‖u‖ ≤
        B * ((A₁ + 1) * nv * Real.exp (ε * r)) * ((A₁ + 1) * nv * Real.exp (ε * r)) :=
      mul_le_mul (mul_le_mul hB2 hpair (norm_nonneg _) hB_pos.le)
        hpair (norm_nonneg _) (by positivity)
    refine h3.trans (h4.trans_eq ?_)
    have hexp2 : Real.exp (ε * r) * Real.exp (ε * r) = Real.exp (2 * ε * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      B * ((A₁ + 1) * nv * Real.exp (ε * r)) * ((A₁ + 1) * nv * Real.exp (ε * r))
        = B * (A₁ + 1) ^ 2 * nv ^ 2 * (Real.exp (ε * r) * Real.exp (ε * r)) := by ring
      _ = B * (A₁ + 1) ^ 2 * nv ^ 2 * Real.exp (2 * ε * r) := by rw [hexp2]
  have hsqrt_f : Real.sqrt (sq3 (fderiv ℝ (fderiv ℝ F) x u u)) ≤
      2 * B * (A₁ + 1) ^ 2 * nv ^ 2 * Real.exp (2 * ε * r) :=
    (sqrt_sq3_le_two_mul_norm _).trans (by linarith only [hnorm_f])
  have hmul := mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left hsqrt_f (Real.sqrt_nonneg (sq3 u₂)))) two_pos.le
  linarith only [h1, hmul]

private lemma bound3_step {F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) →
    ℝ × ℝ × ℝ} {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    {u₁v u₂0 : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {u₃ : ℝ × ℝ × ℝ} {ε B B3 A₁ A₂ nv r : ℝ}
    (h1 : dot3 u₃ (fderiv ℝ F x (u₃, 0)) ≤ ε / 2 * sq3 u₃)
    (hB2 : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B)
    (hB3 : B3 ≤ B) (hB_pos : 0 < B)
    (ht1_op : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u₁v u₁v u₁v‖ ≤ B3 * ‖u₁v‖ * ‖u₁v‖ * ‖u₁v‖)
    (hpair : ‖u₁v‖ ≤ (A₁ + 1) * nv * Real.exp (ε * r))
    (hpair2 : ‖u₂0‖ ≤ A₂ * nv ^ 2 * Real.exp (2 * ε * r))
    (hnv : 0 ≤ nv) (hA1 : 0 ≤ A₁ + 1) (hA2 : 0 ≤ A₂) :
    2 * dot3 u₃ (fderiv ℝ F x (u₃, 0) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u₁v u₁v u₁v +
          fderiv ℝ (fderiv ℝ F) x u₂0 u₁v +
          fderiv ℝ (fderiv ℝ F) x u₁v u₂0 +
          fderiv ℝ (fderiv ℝ F) x u₁v u₂0)) ≤
      2 * (ε / 2) * sq3 u₃ +
        2 * Real.sqrt (sq3 u₃) *
          (2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) * nv ^ 3 * Real.exp (3 * ε * r)) := by
  set rem : ℝ × ℝ × ℝ :=
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u₁v u₁v u₁v +
      fderiv ℝ (fderiv ℝ F) x u₂0 u₁v +
      fderiv ℝ (fderiv ℝ F) x u₁v u₂0 +
      fderiv ℝ (fderiv ℝ F) x u₁v u₂0
  have hdot_add : dot3 u₃ (fderiv ℝ F x (u₃, 0) + rem) =
      dot3 u₃ (fderiv ℝ F x (u₃, 0)) + dot3 u₃ rem := by simp [dot3_apply]; ring
  rw [hdot_add]
  have h2 := dot3_le_sqrt_mul_sqrt u₃ rem
  have hexp3 : Real.exp (ε * r) * Real.exp (ε * r) * Real.exp (ε * r) =
      Real.exp (3 * ε * r) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp21 : Real.exp (2 * ε * r) * Real.exp (ε * r) = Real.exp (3 * ε * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u₁v u₁v u₁v‖ ≤
      B * (A₁ + 1) ^ 3 * nv ^ 3 * Real.exp (3 * ε * r) := by
    have hb : B3 * ‖u₁v‖ * ‖u₁v‖ * ‖u₁v‖ ≤
        B * ((A₁ + 1) * nv * Real.exp (ε * r)) * ((A₁ + 1) * nv * Real.exp (ε * r)) *
          ((A₁ + 1) * nv * Real.exp (ε * r)) :=
      mul_le_mul (mul_le_mul (mul_le_mul hB3 hpair (norm_nonneg _) hB_pos.le)
        hpair (norm_nonneg _) (by positivity)) hpair (norm_nonneg _) (by positivity)
    exact ht1_op.trans (hb.trans_eq (by rw [← hexp3]; ring))
  have ht2 : ‖fderiv ℝ (fderiv ℝ F) x u₂0 u₁v‖ ≤
      B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * r) := by
    have ha := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) x u₂0) u₁v).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) x) u₂0)
        (norm_nonneg _))
    have hb : ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖u₂0‖ * ‖u₁v‖ ≤
        B * (A₂ * nv ^ 2 * Real.exp (2 * ε * r)) * ((A₁ + 1) * nv * Real.exp (ε * r)) :=
      mul_le_mul (mul_le_mul hB2 hpair2 (norm_nonneg _) hB_pos.le)
        hpair (norm_nonneg _) (by positivity)
    exact ha.trans (hb.trans_eq (by rw [← hexp21]; ring))
  have ht3 : ‖fderiv ℝ (fderiv ℝ F) x u₁v u₂0‖ ≤
      B * A₂ * (A₁ + 1) * nv ^ 3 * Real.exp (3 * ε * r) := by
    have ha := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) x u₁v) u₂0).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ F) x) u₁v)
        (norm_nonneg _))
    have hb : ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖u₁v‖ * ‖u₂0‖ ≤
        B * ((A₁ + 1) * nv * Real.exp (ε * r)) * (A₂ * nv ^ 2 * Real.exp (2 * ε * r)) :=
      mul_le_mul (mul_le_mul hB2 hpair (norm_nonneg _) hB_pos.le)
        hpair2 (norm_nonneg _) (by positivity)
    exact ha.trans (hb.trans_eq (by rw [← hexp21]; ring))
  have hrem_norm : ‖rem‖ ≤
      B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) * nv ^ 3 * Real.exp (3 * ε * r) := by
    have htri := norm_add4_le (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u₁v u₁v u₁v)
      (fderiv ℝ (fderiv ℝ F) x u₂0 u₁v)
      (fderiv ℝ (fderiv ℝ F) x u₁v u₂0)
      (fderiv ℝ (fderiv ℝ F) x u₁v u₂0)
    change ‖rem‖ ≤ _ at htri
    linarith only [htri, ht1, ht2, ht3]
  have hsqrt_f : Real.sqrt (sq3 rem) ≤
      2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) * nv ^ 3 * Real.exp (3 * ε * r) :=
    (sqrt_sq3_le_two_mul_norm _).trans (by linarith only [hrem_norm])
  have hmul := mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left hsqrt_f (Real.sqrt_nonneg (sq3 u₃)))) two_pos.le
  linarith only [h1, hmul]

private lemma centerHamiltonianLim_taylor_unif3
    {α₀ β₀ μ₀ δ_tr T₀ cθ C_tr ε lam B M_u0 M_H0 : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hT₀_nn : 0 ≤ T₀) (hcθ : 0 < cθ) (hC_tr : 0 < C_tr)
    (hε : 0 < ε) (hlam : 0 < lam) (hB_pos : 0 < B)
    (hε_le : ε ≤ min (cθ / 12) (lam / 12))
    (hlam_le : lam ≤ min (Real.sqrt (-μ₀) / 8) (cθ / 2))
    (hM_u0 : 0 < M_u0)
    (htrap : ∀ η ∈ Metric.ball ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) δ_tr,
      η.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      betaMinus β₀ η.1 / α₀ + η.2.1 ^ 2 / 2 <
        η.2.2 + μ₀ + η.2.1 ^ 2 / 4 * (1 - α₀ ^ 2) ∧
      (∃ H_lim : ℝ, H_lim ≤ 0 ∧
        Tendsto (fun ξ ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η))
          atTop (𝓝 H_lim)) ∧
      (∀ ξ ≥ T₀,
        HasDerivAt (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η)
          (centerField α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)) ξ ∧
        ContDiffAt ℝ (5 : ℕ) (fun q : ℝ × (ℝ × ℝ × ℝ) ↦
          centerSol α₀ β₀ μ₀ hα₀ hμ₀ q.2 q.1) (ξ, η) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (centerField α₀ β₀ μ₀)
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (centerHFactor α₀ β₀ μ₀)
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) (centerH α₀ β₀ μ₀)
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η) ∧
        HasDerivAt (fun τ ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ, η))
          ((1 + Real.cos (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ).1) *
            centerHFactor α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)) ξ ∧
        0 < Real.pi - (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ).1 ∧
        Real.pi - (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ).1 ≤ C_tr * Real.exp (-cθ * ξ) ∧
        Real.cos (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ).1 *
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ).2.1 ≤ -(Real.sqrt (-μ₀) / 4) ∧
        (∀ w : ℝ × ℝ × ℝ,
          dot3 w (fderiv ℝ (centerField α₀ β₀ μ₀)
            (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η) (w, 0)) ≤ (ε / 2) * sq3 w) ∧
        ‖fderiv ℝ (centerField α₀ β₀ μ₀) (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)))
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)‖ ≤ B ∧
        |centerHFactor α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)| ≤ B ∧
        ‖fderiv ℝ (centerHFactor α₀ β₀ μ₀) (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (centerHFactor α₀ β₀ μ₀))
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (centerHFactor α₀ β₀ μ₀)))
          (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)‖ ≤ B))
    {v : ℝ × ℝ × ℝ}
    (hηr_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + t • v ∈
        Metric.ball ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) δ_tr)
    (hbd_u0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (3 : ℕ) (fun s ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀) t ∧
      ‖deriv (fun s ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀) t‖ ≤
        M_u0 * ‖v‖ ∧
      ‖iteratedDeriv 2 (fun s ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀) t‖ ≤
        M_u0 * ‖v‖ ^ 2 ∧
      ‖iteratedDeriv 3 (fun s ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀) t‖ ≤
        M_u0 * ‖v‖ ^ 3)
    (hbd_H0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (3 : ℕ) (fun s ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀,
        ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v)) t ∧
      ‖deriv (fun s ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀,
        ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v)) t‖ ≤
        M_H0 * ‖v‖ ∧
      ‖iteratedDeriv 2 (fun s ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀,
        ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v)) t‖ ≤
        M_H0 * ‖v‖ ^ 2 ∧
      ‖iteratedDeriv 3 (fun s ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀
        (((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v) T₀,
        ((0 : ℝ), 2 * Real.sqrt (-μ₀) / α₀, hUpperThreshold α₀ β₀ μ₀) + s • v)) t‖ ≤
        M_H0 * ‖v‖ ^ 3) :
    let κ₀ := Real.sqrt (-μ₀)
    let η₀ : ℝ × ℝ × ℝ := (0, 2 * κ₀ / α₀, hUpperThreshold α₀ β₀ μ₀)
    let A₁ := Real.exp (-ε * T₀) * (2 * M_u0) + 2 * B / (ε / 2) + 1
    let A₂ := Real.exp (-2 * ε * T₀) * (2 * M_u0) + 2 * B * (A₁ + 1) ^ 2 / (3 * ε / 2) + 1
    let A₃ := Real.exp (-3 * ε * T₀) * (2 * M_u0) +
      2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) / (5 * ε / 2) + 1
    let A_θ1 := Real.exp (lam * T₀) * M_u0 + C_tr * A₁ / (κ₀ / 4 - lam) + 1
    let F₁ := B * (A₁ + 1)
    let F₂ := B * ((A₁ + 1) ^ 2 + A₂)
    let F₃ := B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃)
    let γ := min (cθ / 2) (lam / 2)
    let M_tail :=
      (C_tr * A_θ1 ^ 3 + 3 * A_θ1 * A₂ + C_tr * A₃) * B +
      3 * (A_θ1 ^ 2 + C_tr * A₂) * F₁ +
      3 * (C_tr * A_θ1) * F₂ +
      C_tr ^ 2 * F₃
    let M_unif := M_H0 + M_tail / γ
    ∀ τ ≥ T₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (3 : ℕ) (fun s ↦
        centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s • v) τ, η₀ + s • v)) t ∧
      |iteratedDeriv 3 (fun s ↦
        centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s • v) τ, η₀ + s • v)) t| ≤
        M_unif * ‖v‖ ^ 3 := by
  intro κ₀ η₀ A₁ A₂ A₃ A_θ1 F₁ F₂ F₃ γ M_tail M_unif τ hτ t ht
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hA₁ : 1 ≤ A₁ := le_add_of_nonneg_left (by positivity)
  have hA₂ : 1 ≤ A₂ := by
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    exact le_add_of_nonneg_left (by positivity)
  have hA₃ : 1 ≤ A₃ := by
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    have hA2_nn : 0 ≤ A₂ := by linarith only [hA₂]
    exact le_add_of_nonneg_left (by positivity)
  have hlam_lt : lam < κ₀ / 4 := by linarith [hlam_le.trans (min_le_left _ _)]
  have hA_θ1 : 1 ≤ A_θ1 := by
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    have hsub : 0 < κ₀ / 4 - lam := sub_pos.mpr hlam_lt
    exact le_add_of_nonneg_left (by positivity)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  let ηr : ℝ → ℝ × ℝ × ℝ := fun s ↦ η₀ + s • v
  let U : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ (ηr p.2) p.1
  let G : ℝ × ℝ → ℝ := fun p ↦ centerH α₀ β₀ μ₀ (U p, ηr p.2)
  have hU_cd : ∀ s ≥ T₀, ∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (5 : ℕ) U (s, r) := by
    intro s hs r hr
    have hbi := ((htrap (ηr r) (hηr_ball r hr)).2.2.2 s hs).2.1
    have hmap : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (p.1, ηr p.2)) (s, r) :=
      contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const))
    exact ContDiffAt.comp
      (g := fun q : ℝ × (ℝ × ℝ × ℝ) ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ q.2 q.1)
      (s, r) hbi (hmap.of_le (by simp))
  have hG_cd : ∀ s ≥ T₀, ∀ r ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (5 : ℕ) G (s, r) := by
    intro s hs r hr
    have hHcd := ((htrap (ηr r) (hηr_ball r hr)).2.2.2 s hs).2.2.2.2.1
    have hη_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ηr p.2) (s, r) :=
      contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
    exact ContDiffAt.comp (g := centerH α₀ β₀ μ₀) (f := fun p ↦ (U p, ηr p.2))
      (s, r) (hHcd.of_le (by simp)) ((hU_cd s hs r hr).prodMk (hη_cd.of_le (by simp)))
  have hg_cd3 : ContDiffAt ℝ (3 : ℕ) (fun s ↦ G (τ, s)) t := by
    have hpair : ContDiffAt ℝ (5 : ℕ) (fun s : ℝ ↦ (τ, s)) t :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (ContDiffAt.comp t (hG_cd τ hτ t ht) hpair).of_le (by norm_cast)
  refine ⟨hg_cd3, ?_⟩
  let u₁ : ℝ → ℝ × ℝ × ℝ := fun s ↦ deriv (fun r ↦ U (s, r)) t
  let u₂ : ℝ → ℝ × ℝ × ℝ := fun s ↦ iteratedDeriv 2 (fun r ↦ U (s, r)) t
  let u₃ : ℝ → ℝ × ℝ × ℝ := fun s ↦ iteratedDeriv 3 (fun r ↦ U (s, r)) t
  have hu123_ode : ∀ s ≥ T₀,
      HasDerivAt u₁ (fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (u₁ s, 0) +
        fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (0, v)) s ∧
      HasDerivAt u₂ (fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (u₂ s, 0) +
        fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t) (u₁ s, v) (u₁ s, v)) s ∧
      HasDerivAt u₃ (fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (u₃ s, 0) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))) (U (s, t), ηr t)
            (u₁ s, v) (u₁ s, v) (u₁ s, v) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t) (u₂ s, 0) (u₁ s, v) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t) (u₁ s, v) (u₂ s, 0) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t)
            (u₁ s, v) (u₂ s, 0))) s := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hasDerivAt_iteratedDeriv_snd_123 (hU_cd s hs t ht)
    have hU_ev : (fun r ↦ deriv (fun s' ↦ U (s', r)) s) =ᶠ[𝓝 t]
        (fun r ↦ centerField α₀ β₀ μ₀ (U (s, r), ηr r)) := by
      have hball_ev : ∀ᶠ r in 𝓝 t, ηr r ∈ Metric.ball η₀ δ_tr := by
        have hc : ContinuousAt ηr t :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        exact hc.eventually (Metric.isOpen_ball.mem_nhds (hηr_ball t ht))
      exact hball_ev.mono fun r hr ↦ ((htrap (ηr r) hr).2.2.2 s hs).1.deriv
    have hu_cd3 : ContDiffAt ℝ (3 : ℕ) (fun r ↦ U (s, r)) t := by
      have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ (s, r)) t :=
        contDiffAt_const.prodMk contDiffAt_id
      exact ((hU_cd s hs t ht).comp t (hpair.of_le (by simp))).of_le (by norm_cast)
    have hF_cd3 : ContDiffAt ℝ (3 : ℕ) (centerField α₀ β₀ μ₀) (U (s, t), ηr t) :=
      (((htrap (ηr t) (hηr_ball t ht)).2.2.2 s hs).2.2.1).of_le (by simp)
    obtain ⟨hx_cd, hx1, hx2, hx3⟩ := iteratedDeriv_pair_ray_123 (η₀ := η₀) (v := v) hu_cd3
    obtain ⟨hc1, hc2, hc3⟩ := hasDerivAt_iteratedDeriv_comp_123 hF_cd3 hx_cd
    have h1_eq : deriv (fun r ↦ deriv (fun s' ↦ U (s', r)) s) t =
        fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (u₁ s, 0) +
        fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (0, v) := by
      rw [Filter.EventuallyEq.deriv_eq hU_ev]
      change deriv (centerField α₀ β₀ μ₀ ∘ fun r ↦ (U (s, r), ηr r)) t = _
      rw [hc1, hx1, show (u₁ s, v) = (u₁ s, 0) + (0, v) by simp, map_add]
    have h2_eq : iteratedDeriv 2 (fun r ↦ deriv (fun s' ↦ U (s', r)) s) t =
        fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (u₂ s, 0) +
        fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t) (u₁ s, v) (u₁ s, v) := by
      have hEq2 : iteratedDeriv 2 (fun r ↦ deriv (fun s' ↦ U (s', r)) s) t =
          iteratedDeriv 2 (centerField α₀ β₀ μ₀ ∘ fun r ↦ (U (s, r), ηr r)) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        exact Filter.EventuallyEq.deriv_eq
          (Filter.Eventually.mono (Filter.Eventually.eventually_nhds hU_ev) fun r hr ↦
            Filter.EventuallyEq.deriv_eq hr)
      rw [hEq2, hc2, hx1, hx2, add_comm]
    have h3_eq : iteratedDeriv 3 (fun r ↦ deriv (fun s' ↦ U (s', r)) s) t =
        fderiv ℝ (centerField α₀ β₀ μ₀) (U (s, t), ηr t) (u₃ s, 0) +
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))) (U (s, t), ηr t)
            (u₁ s, v) (u₁ s, v) (u₁ s, v) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t) (u₂ s, 0) (u₁ s, v) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t) (u₁ s, v) (u₂ s, 0) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (s, t), ηr t)
            (u₁ s, v) (u₂ s, 0)) := by
      have hEq3 : iteratedDeriv 3 (fun r ↦ deriv (fun s' ↦ U (s', r)) s) t =
          iteratedDeriv 3 (centerField α₀ β₀ μ₀ ∘ fun r ↦ (U (s, r), ηr r)) t := by
        rw [iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 2)]
        have h1_ev : (fun r ↦ deriv (fun r' ↦ deriv (fun s' ↦ U (s', r')) s) r) =ᶠ[𝓝 t]
            (fun r ↦ deriv (centerField α₀ β₀ μ₀ ∘ fun r' ↦ (U (s, r'), ηr r')) r) := by
          filter_upwards [Filter.Eventually.eventually_nhds hU_ev] with r hr
          exact Filter.EventuallyEq.deriv_eq hr
        have h2_ev : (fun r ↦ iteratedDeriv 2 (fun r' ↦ deriv (fun s' ↦ U (s', r')) s) r) =ᶠ[𝓝 t]
            (fun r ↦ iteratedDeriv 2 (centerField α₀ β₀ μ₀ ∘ fun r' ↦ (U (s, r'), ηr r')) r) := by
          filter_upwards [Filter.Eventually.eventually_nhds h1_ev] with r hr
          rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
          exact Filter.EventuallyEq.deriv_eq hr
        exact Filter.EventuallyEq.deriv_eq h2_ev
      rw [hEq3, hc3, hx1, hx2, hx3]; abel
    exact ⟨h1_eq ▸ h1, h2_eq ▸ h2, h3_eq ▸ h3⟩
  obtain ⟨_, hu0_1, hu0_2, hu0_3⟩ := hbd_u0 t ht
  have hu1_bd : ∀ s ≥ T₀, ‖u₁ s‖ ≤ A₁ * ‖v‖ * Real.exp (ε * s) := by
    intro s hs
    have hsq_d : ∀ r ≥ T₀, HasDerivAt (fun w ↦ sq3 (u₁ w))
        (2 * dot3 (u₁ r) (fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t) (u₁ r, 0) +
          fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t) (0, v))) r :=
      fun r hr ↦ hasDerivAt_sq3 (hu123_ode r hr).1
    have hcmp := sqrt_le_exp_of_hasDerivAt_le (T₀ := T₀) (a := ε / 2) (b := ε)
      (C_g := 2 * B * ‖v‖) (by linarith only [hε]) (by positivity)
      (fun r _ ↦ sq3_nonneg _) hsq_d (fun r hr ↦ ?_) hs
    · have h0 : Real.sqrt (sq3 (u₁ T₀)) ≤ 2 * M_u0 * ‖v‖ := by
        change Real.sqrt (sq3 (deriv (fun s' ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s' • v) T₀) t)) ≤
          _
        exact (sqrt_sq3_le_two_mul_norm _).trans
          ((mul_le_mul_of_nonneg_left hu0_1 two_pos.le).trans_eq (by ring))
      have hcoef : Real.exp (-ε * T₀) * Real.sqrt (sq3 (u₁ T₀)) +
          2 * B * ‖v‖ / (ε - ε / 2) ≤ A₁ * ‖v‖ := by
        have h1 : Real.exp (-ε * T₀) * Real.sqrt (sq3 (u₁ T₀)) ≤
            Real.exp (-ε * T₀) * (2 * M_u0 * ‖v‖) :=
          mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        have h2 : 2 * B * ‖v‖ / (ε - ε / 2) = 2 * B / (ε / 2) * ‖v‖ := by
          field_simp [hε.ne']; ring
        have h3 : 0 ≤ ‖v‖ := norm_nonneg v
        dsimp [A₁]; linarith only [h1, h2, h3]
      exact (norm_le_sqrt_sq3 _).trans
        (hcmp.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le))
    · have htr := (htrap (ηr t) (hηr_ball t ht)).2.2.2 r hr
      have her : 0 ≤ ε * r := mul_nonneg hε.le (hT₀_nn.trans hr)
      exact bound1_step (v := v) (htr.2.2.2.2.2.2.2.2.2.1 (u₁ r))
        htr.2.2.2.2.2.2.2.2.2.2.1 hB_pos her
  have hu2_bd : ∀ s ≥ T₀, ‖u₂ s‖ ≤ A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s) := by
    intro s hs
    have hsq_d : ∀ r ≥ T₀, HasDerivAt (fun w ↦ sq3 (u₂ w))
        (2 * dot3 (u₂ r) (fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t) (u₂ r, 0) +
          fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (r, t), ηr t) (u₁ r, v) (u₁ r, v))) r :=
      fun r hr ↦ hasDerivAt_sq3 (hu123_ode r hr).2.1
    have hcmp := sqrt_le_exp_of_hasDerivAt_le (T₀ := T₀) (a := ε / 2) (b := 2 * ε)
      (C_g := 2 * B * (A₁ + 1) ^ 2 * ‖v‖ ^ 2) (by linarith only [hε]) (by positivity)
      (fun r _ ↦ sq3_nonneg _) hsq_d (fun r hr ↦ ?_) hs
    · have h0 : Real.sqrt (sq3 (u₂ T₀)) ≤ 2 * M_u0 * ‖v‖ ^ 2 := by
        change Real.sqrt (sq3 (iteratedDeriv 2
          (fun s' ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s' • v) T₀) t)) ≤ _
        exact (sqrt_sq3_le_two_mul_norm _).trans
          ((mul_le_mul_of_nonneg_left hu0_2 two_pos.le).trans_eq (by ring))
      have hcoef : Real.exp (-(2 * ε) * T₀) * Real.sqrt (sq3 (u₂ T₀)) +
          2 * B * (A₁ + 1) ^ 2 * ‖v‖ ^ 2 / (2 * ε - ε / 2) ≤ A₂ * ‖v‖ ^ 2 := by
        have h1 : Real.exp (-(2 * ε) * T₀) * Real.sqrt (sq3 (u₂ T₀)) ≤
            Real.exp (-2 * ε * T₀) * (2 * M_u0 * ‖v‖ ^ 2) := by
          rw [show -(2 * ε) * T₀ = -2 * ε * T₀ by ring]
          exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        have h2 : 2 * B * (A₁ + 1) ^ 2 * ‖v‖ ^ 2 / (2 * ε - ε / 2) =
            2 * B * (A₁ + 1) ^ 2 / (3 * ε / 2) * ‖v‖ ^ 2 := by
          field_simp [hε.ne']; ring
        have h3 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
        dsimp [A₂]; linarith only [h1, h2, h3]
      exact (norm_le_sqrt_sq3 _).trans
        (hcmp.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le))
    · have htr := (htrap (ηr t) (hηr_ball t ht)).2.2.2 r hr
      have hpair : ‖(u₁ r, v)‖ ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * r) :=
        pair_u1_norm_le (hu1_bd r hr) (by linarith only [hA₁])
          (mul_nonneg hε.le (hT₀_nn.trans hr))
      exact bound2_step (u := (u₁ r, v)) (htr.2.2.2.2.2.2.2.2.2.1 (u₂ r))
        htr.2.2.2.2.2.2.2.2.2.2.2.1 hB_pos hpair (norm_nonneg _) (by linarith only [hA₁])
  have hu3_bd : ∀ s ≥ T₀, ‖u₃ s‖ ≤ A₃ * ‖v‖ ^ 3 * Real.exp (3 * ε * s) := by
    intro s hs
    have hsq_d : ∀ r ≥ T₀, HasDerivAt (fun w ↦ sq3 (u₃ w))
        (2 * dot3 (u₃ r) (fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t) (u₃ r, 0) +
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))) (U (r, t), ηr t)
              (u₁ r, v) (u₁ r, v) (u₁ r, v) +
            fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (r, t), ηr t) (u₂ r, 0) (u₁ r, v) +
            fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (r, t), ηr t) (u₁ r, v) (u₂ r, 0) +
            fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀)) (U (r, t), ηr t)
              (u₁ r, v) (u₂ r, 0)))) r :=
      fun r hr ↦ hasDerivAt_sq3 (hu123_ode r hr).2.2
    have hcmp := sqrt_le_exp_of_hasDerivAt_le (T₀ := T₀) (a := ε / 2) (b := 3 * ε)
      (C_g := 2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) * ‖v‖ ^ 3)
      (by linarith only [hε]) (by positivity) (fun r _ ↦ sq3_nonneg _) hsq_d (fun r hr ↦ ?_) hs
    · have h0 : Real.sqrt (sq3 (u₃ T₀)) ≤ 2 * M_u0 * ‖v‖ ^ 3 := by
        change Real.sqrt (sq3 (iteratedDeriv 3
          (fun s' ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s' • v) T₀) t)) ≤ _
        exact (sqrt_sq3_le_two_mul_norm _).trans
          ((mul_le_mul_of_nonneg_left hu0_3 two_pos.le).trans_eq (by ring))
      have hcoef : Real.exp (-(3 * ε) * T₀) * Real.sqrt (sq3 (u₃ T₀)) +
          2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) * ‖v‖ ^ 3 / (3 * ε - ε / 2) ≤
          A₃ * ‖v‖ ^ 3 := by
        have h1 : Real.exp (-(3 * ε) * T₀) * Real.sqrt (sq3 (u₃ T₀)) ≤
            Real.exp (-3 * ε * T₀) * (2 * M_u0 * ‖v‖ ^ 3) := by
          rw [show -(3 * ε) * T₀ = -3 * ε * T₀ by ring]
          exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        have h2 : 2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) * ‖v‖ ^ 3 / (3 * ε - ε / 2) =
            2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) / (5 * ε / 2) * ‖v‖ ^ 3 := by
          field_simp [hε.ne']; ring
        have h3 : 0 ≤ ‖v‖ ^ 3 := pow_nonneg (norm_nonneg v) 3
        dsimp [A₃]; linarith only [h1, h2, h3]
      exact (norm_le_sqrt_sq3 _).trans
        (hcmp.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le))
    · have htr := (htrap (ηr t) (hηr_ball t ht)).2.2.2 r hr
      have hpair : ‖(u₁ r, v)‖ ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * r) :=
        pair_u1_norm_le (hu1_bd r hr) (by linarith only [hA₁])
          (mul_nonneg hε.le (hT₀_nn.trans hr))
      have hpair2 : ‖(u₂ r, (0 : ℝ × ℝ × ℝ))‖ ≤ A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * r) := by
        simpa [Prod.norm_def] using hu2_bd r hr
      have ht1_op := clm3_opNorm_le
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (centerField α₀ β₀ μ₀))) (U (r, t), ηr t)) (u₁ r, v)
      exact bound3_step (htr.2.2.2.2.2.2.2.2.2.1 (u₃ r))
        htr.2.2.2.2.2.2.2.2.2.2.2.1 htr.2.2.2.2.2.2.2.2.2.2.2.2.1 hB_pos
        ht1_op hpair hpair2 (norm_nonneg _) (by linarith only [hA₁]) (by linarith only [hA₂])
  have hθ1_bd : ∀ s ≥ T₀, |(u₁ s).1| ≤ A_θ1 * ‖v‖ * Real.exp (-lam * s) := by
    intro s hs
    have hθ1_ode : ∀ r ≥ T₀, HasDerivAt (fun w ↦ (u₁ w).1)
        (Real.cos (U (r, t)).1 * (U (r, t)).2.1 * (u₁ r).1 +
          Real.sin (U (r, t)).1 * (u₁ r).2.1) r := by
      intro r hr
      have htr := (htrap (ηr t) (hηr_ball t ht)).2.2.2 r hr
      have hccp := (htrap (ηr t) (hηr_ball t ht)).1
      have hccp_Ioo : (ηr t).1 ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith only [hccp.1], by linarith only [hccp.2]⟩
      have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r
        (hu123_ode r hr).1
      have h0v : (fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t) (0, v)).1 = 0 := by
        have hline : HasDerivAt (fun w : ℝ ↦ (U (r, t), ηr t + w • v)) (0, v) 0 :=
          (hasDerivAt_const 0 (U (r, t))).prodMk
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ηr t))
        have hfst : HasFDerivAt
            (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ (centerField α₀ β₀ μ₀ q).1)
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
              (fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t)))
            (U (r, t), ηr t) :=
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp (U (r, t), ηr t)
            (htr.2.2.1.differentiableAt (by simp)).hasFDerivAt
        have hfst0 : HasFDerivAt
            (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ (centerField α₀ β₀ μ₀ q).1)
            ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
              (fderiv ℝ (centerField α₀ β₀ μ₀) (U (r, t), ηr t)))
            (U (r, t), ηr t + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hfst
        have hd := hfst0.comp_hasDerivAt 0 hline
        have hconst : (fun w : ℝ ↦ (centerField α₀ β₀ μ₀ (U (r, t), ηr t + w • v)).1) =
            fun _ ↦ Real.sin (U (r, t)).1 * (U (r, t)).2.1 := by
          funext w; simp [centerField_apply, coherent2Field_apply]
        have hd0 : HasDerivAt (fun w : ℝ ↦ (centerField α₀ β₀ μ₀ (U (r, t), ηr t + w • v)).1)
            0 0 := by rw [hconst]; exact hasDerivAt_const 0 _
        exact hd.unique hd0
      have hu1_val := fderiv_centerField_u (α₀ := α₀) (β₀ := β₀) (μ₀ := μ₀)
        (u := U (r, t)) (η := ηr t) (v := u₁ r) hccp_Ioo
      refine h1.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_fst', Prod.fst_add, h0v, add_zero, hu1_val]
    have hV_d : ∀ r ≥ T₀, HasDerivAt (fun w ↦ (u₁ w).1 ^ 2)
        (2 * (u₁ r).1 * (Real.cos (U (r, t)).1 * (U (r, t)).2.1 * (u₁ r).1 +
          Real.sin (U (r, t)).1 * (u₁ r).2.1)) r :=
      fun r hr ↦ ((hθ1_ode r hr).pow 2).congr_deriv (by ring)
    have hcmp := sqrt_le_exp_of_hasDerivAt_le (T₀ := T₀) (a := -(κ₀ / 4)) (b := -lam)
      (C_g := C_tr * A₁ * ‖v‖) (by linarith only [hκ₀, hlam_lt]) (by positivity)
      (fun r _ ↦ sq_nonneg _) hV_d (fun r hr ↦ ?_) hs
    · rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at hcmp
      have h0 : |(u₁ T₀).1| ≤ M_u0 * ‖v‖ := by
        change |(deriv (fun s' ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s' • v) T₀) t).1| ≤ _
        exact (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hu0_1
      have hcoef : Real.exp (-(-lam) * T₀) * |(u₁ T₀).1| +
          C_tr * A₁ * ‖v‖ / (-lam - -(κ₀ / 4)) ≤ A_θ1 * ‖v‖ := by
        have h1 : Real.exp (-(-lam) * T₀) * |(u₁ T₀).1| ≤
            Real.exp (lam * T₀) * (M_u0 * ‖v‖) := by
          rw [neg_neg]; exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        have h2 : C_tr * A₁ * ‖v‖ / (-lam - -(κ₀ / 4)) =
            C_tr * A₁ / (κ₀ / 4 - lam) * ‖v‖ := by
          have hne : κ₀ / 4 - lam ≠ 0 := by linarith only [hlam_lt]
          field_simp [hne]; ring
        have h3 : 0 ≤ ‖v‖ := norm_nonneg v
        dsimp [A_θ1]; linarith only [h1, h2, h3]
      exact hcmp.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
    · have htr := (htrap (ηr t) (hηr_ball t ht)).2.2.2 r hr
      rw [Real.sqrt_sq_eq_abs]
      have hcos_p := htr.2.2.2.2.2.2.2.2.1
      have hsin_le : |Real.sin (U (r, t)).1| ≤ C_tr * Real.exp (-cθ * r) := by
        have h1 := abs_sin_le_abs_pi_sub (U (r, t)).1
        rw [abs_of_pos htr.2.2.2.2.2.2.1] at h1
        exact h1.trans htr.2.2.2.2.2.2.2.1
      have hp1_le : |(u₁ r).2.1| ≤ A₁ * ‖v‖ * Real.exp (ε * r) :=
        ((Real.norm_eq_abs _ ▸ norm_fst_le (u₁ r).2).trans (norm_snd_le (u₁ r))).trans
          (hu1_bd r hr)
      have hr_nn : 0 ≤ r := hT₀_nn.trans hr
      have hprod_le : |Real.sin (U (r, t)).1 * (u₁ r).2.1| ≤
          C_tr * A₁ * ‖v‖ * Real.exp (-lam * r) := by
        rw [abs_mul]
        have h1 := mul_le_mul hsin_le hp1_le (abs_nonneg _) (by positivity)
        have h2 : Real.exp (-cθ * r) * Real.exp (ε * r) ≤ Real.exp (-lam * r) := by
          rw [← Real.exp_add, show -cθ * r + ε * r = (-cθ + ε) * r by ring]
          have hc1 : ε ≤ cθ / 12 := hε_le.trans (min_le_left _ _)
          have hl1 : lam ≤ cθ / 2 := hlam_le.trans (min_le_right _ _)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith only [hcθ, hc1, hl1]) hr_nn)
        have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
        have h3 : 0 ≤ C_tr * A₁ * ‖v‖ := by positivity
        calc
          |Real.sin (U (r, t)).1| * |(u₁ r).2.1|
            ≤ C_tr * A₁ * ‖v‖ * (Real.exp (-cθ * r) * Real.exp (ε * r)) := by linarith only [h1]
          _ ≤ C_tr * A₁ * ‖v‖ * Real.exp (-lam * r) := mul_le_mul_of_nonneg_left h2 h3
      have hcross_le : (u₁ r).1 * (Real.sin (U (r, t)).1 * (u₁ r).2.1) ≤
          |(u₁ r).1| * (C_tr * A₁ * ‖v‖ * Real.exp (-lam * r)) :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)))
      have hquad_le : (u₁ r).1 * (Real.cos (U (r, t)).1 * (U (r, t)).2.1 * (u₁ r).1) ≤
          -(κ₀ / 4) * (u₁ r).1 ^ 2 := by
        have hsq : (u₁ r).1 * (Real.cos (U (r, t)).1 * (U (r, t)).2.1 * (u₁ r).1) =
            (Real.cos (U (r, t)).1 * (U (r, t)).2.1) * (u₁ r).1 ^ 2 := by ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_right hcos_p (sq_nonneg (u₁ r).1)
      linarith only [hcross_le, hquad_le]
  have hG3_tail : ∀ s ≥ T₀,
      HasDerivAt (fun s' ↦ iteratedDeriv 3 (fun r ↦ G (s', r)) t)
        (iteratedDeriv 3 (fun r ↦ (1 + Real.cos (U (s, r)).1) *
          centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t) s := by
    intro s hs
    have h3 := (hasDerivAt_iteratedDeriv_snd_123 (hG_cd s hs t ht)).2.2
    have hG_ev : (fun r ↦ deriv (fun s' ↦ G (s', r)) s) =ᶠ[𝓝 t]
        (fun r ↦ (1 + Real.cos (U (s, r)).1) * centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) := by
      have hball_ev : ∀ᶠ r in 𝓝 t, ηr r ∈ Metric.ball η₀ δ_tr :=
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).eventually
          (Metric.isOpen_ball.mem_nhds (hηr_ball t ht))
      exact hball_ev.mono fun r hr ↦ ((htrap (ηr r) hr).2.2.2 s hs).2.2.2.2.2.1.deriv
    have hEq3 : iteratedDeriv 3 (fun r ↦ deriv (fun s' ↦ G (s', r)) s) t =
        iteratedDeriv 3 (fun r ↦ (1 + Real.cos (U (s, r)).1) *
          centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t := by
      rw [iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 2)]
      have h1_ev :
          (fun r ↦ deriv (fun r' ↦ deriv (fun s' ↦ G (s', r')) s) r) =ᶠ[𝓝 t]
          (fun r ↦ deriv (fun r' ↦ (1 + Real.cos (U (s, r')).1) *
            centerHFactor α₀ β₀ μ₀ (U (s, r'), ηr r')) r) := by
        filter_upwards [Filter.Eventually.eventually_nhds hG_ev] with r hr
        exact Filter.EventuallyEq.deriv_eq hr
      have h2_ev :
          (fun r ↦ iteratedDeriv 2 (fun r' ↦ deriv (fun s' ↦ G (s', r')) s) r) =ᶠ[𝓝 t]
          (fun r ↦ iteratedDeriv 2 (fun r' ↦ (1 + Real.cos (U (s, r')).1) *
            centerHFactor α₀ β₀ μ₀ (U (s, r'), ηr r')) r) := by
        filter_upwards [Filter.Eventually.eventually_nhds h1_ev] with r hr
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        exact Filter.EventuallyEq.deriv_eq hr
      exact Filter.EventuallyEq.deriv_eq h2_ev
    exact hEq3 ▸ h3
  have hG3_deriv_bd : ∀ s ≥ T₀,
      |iteratedDeriv 3 (fun r ↦ (1 + Real.cos (U (s, r)).1) *
        centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t| ≤
        M_tail * ‖v‖ ^ 3 * Real.exp (-γ * s) := by
    intro s hs
    have htr := (htrap (ηr t) (hηr_ball t ht)).2.2.2 s hs
    have hu_cd3 : ContDiffAt ℝ (3 : ℕ) (fun r ↦ U (s, r)) t := by
      have hpair : ContDiffAt ℝ (5 : ℕ) (fun r : ℝ ↦ (s, r)) t :=
        (contDiffAt_const (c := s)).prodMk contDiffAt_id
      exact ContDiffAt.of_le (m := (3 : ℕ)) (n := (5 : ℕ)) ((hU_cd s hs t ht).comp t hpair)
        (by norm_cast)
    have hθ_cd3 : ContDiffAt ℝ (3 : ℕ) (fun r ↦ (U (s, r)).1) t := hu_cd3.fst
    have hcos_cd3 : ContDiffAt ℝ (3 : ℕ) (fun r ↦ 1 + Real.cos (U (s, r)).1) t :=
      contDiffAt_const.add (Real.contDiff_cos.contDiffAt.comp t hθ_cd3)
    obtain ⟨hx_cd, hx1, hx2, hx3⟩ := iteratedDeriv_pair_ray_123 (η₀ := η₀) (v := v) hu_cd3
    have hHF_cd3 : ContDiffAt ℝ (3 : ℕ) (centerHFactor α₀ β₀ μ₀) (U (s, t), ηr t) :=
      ContDiffAt.of_le (m := (3 : ℕ)) (n := (⊤ : ℕ∞)) htr.2.2.2.1 (by simp)
    have hHF_comp_cd3 : ContDiffAt ℝ (3 : ℕ)
        (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t := hHF_cd3.comp t hx_cd
    rw [iteratedDeriv3_mul hcos_cd3 hHF_comp_cd3]
    obtain ⟨hθ1_eq, hθ2_eq, hθ3_eq⟩ := iteratedDeriv_fst_123 hu_cd3
    obtain ⟨hc1, hc2, hc3⟩ := iteratedDeriv123_one_add_cos hθ_cd3
    obtain ⟨hf1, hf2, hf3⟩ := hasDerivAt_iteratedDeriv_comp_123 hHF_cd3 hx_cd
    have hpair : ‖(u₁ s, v)‖ ≤ (A₁ + 1) * ‖v‖ * Real.exp (ε * s) :=
      pair_u1_norm_le (hu1_bd s hs) (by linarith only [hA₁]) (mul_nonneg hε.le (hT₀_nn.trans hs))
    have hpair2 : ‖(u₂ s, (0 : ℝ × ℝ × ℝ))‖ ≤ A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s) := by
      simpa [Prod.norm_def] using hu2_bd s hs
    have hpair3 : ‖(u₃ s, (0 : ℝ × ℝ × ℝ))‖ ≤ A₃ * ‖v‖ ^ 3 * Real.exp (3 * ε * s) := by
      simpa [Prod.norm_def] using hu3_bd s hs
    have hsin_le : |Real.sin (U (s, t)).1| ≤ C_tr * Real.exp (-cθ * s) := by
      have h1 := abs_sin_le_abs_pi_sub (U (s, t)).1
      rw [abs_of_pos htr.2.2.2.2.2.2.1] at h1
      exact h1.trans htr.2.2.2.2.2.2.2.1
    have hcos1_le : |1 + Real.cos (U (s, t)).1| ≤ C_tr ^ 2 * Real.exp (-2 * cθ * s) := by
      have h1 := (abs_one_add_cos_le_sq (U (s, t)).1).trans
        (pow_le_pow_left₀ htr.2.2.2.2.2.2.1.le htr.2.2.2.2.2.2.2.1 2)
      refine h1.trans_eq ?_; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hθ1_le : |(u₁ s).1| ≤ A_θ1 * ‖v‖ * Real.exp (-lam * s) := hθ1_bd s hs
    have hθ2_le : |(u₂ s).1| ≤ A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s) :=
      (Real.norm_eq_abs _ ▸ norm_fst_le (u₂ s)).trans (hu2_bd s hs)
    have hθ3_le : |(u₃ s).1| ≤ A₃ * ‖v‖ ^ 3 * Real.exp (3 * ε * s) :=
      (Real.norm_eq_abs _ ▸ norm_fst_le (u₃ s)).trans (hu3_bd s hs)
    have hF0_le : |centerHFactor α₀ β₀ μ₀ (U (s, t), ηr t)| ≤ B :=
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hF1_raw, hF2_raw, hF3_raw⟩ := bound_centerHFactor_derivs
      (HF := centerHFactor α₀ β₀ μ₀) (U_fn := fun r ↦ U (s, r))
      (η₀ := η₀) (v := v) (t := t) (B := B) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)
      (nv := ‖v‖) (ε := ε) (s := s)
      hB_pos (by linarith only [hA₁]) (by linarith only [hA₂]) (by linarith only [hA₃])
      (norm_nonneg v)
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      hpair hpair2 hpair3 (hf1.trans (by rw [hx1]))
      (hf2.trans (by rw [hx1, hx2])) (hf3.trans (by rw [hx1, hx2, hx3]))
    have hF1_le : |deriv (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t| ≤
        F₁ * ‖v‖ * Real.exp (ε * s) := by
      have hEq : F₁ = B * (A₁ + 1) := rfl
      rw [hEq]; exact hF1_raw
    have hF2_le : |iteratedDeriv 2 (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t| ≤
        F₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s) := by
      have hEq : F₂ = B * ((A₁ + 1) ^ 2 + A₂) := rfl
      rw [hEq]; exact hF2_raw
    have hF3_le : |iteratedDeriv 3 (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t| ≤
        F₃ * ‖v‖ ^ 3 * Real.exp (3 * ε * s) := by
      have hEq : F₃ = B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃) := rfl
      rw [hEq]; exact hF3_raw
    have hε_c : ε ≤ cθ / 12 := hε_le.trans (min_le_left _ _)
    have hε_l : ε ≤ lam / 12 := hε_le.trans (min_le_right _ _)
    have hγ_c : γ ≤ cθ / 2 := min_le_left _ _
    have hγ_l : γ ≤ lam / 2 := min_le_right _ _
    have hs_nn : 0 ≤ s := by linarith only [hT₀_nn, hs]
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    have hA2_nn : 0 ≤ A₂ := by linarith only [hA₂]
    have hA3_nn : 0 ≤ A₃ := by linarith only [hA₃]
    have hAt_nn : 0 ≤ A_θ1 := by linarith only [hA_θ1]
    have hF1_nn : 0 ≤ F₁ := by change 0 ≤ B * (A₁ + 1); positivity
    have hF2_nn : 0 ≤ F₂ := by change 0 ≤ B * ((A₁ + 1) ^ 2 + A₂); positivity
    have hF3_nn : 0 ≤ F₃ := by change 0 ≤ B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃); positivity
    have hc1_bd : |deriv (fun r ↦ 1 + Real.cos (U (s, r)).1) t| ≤
        C_tr * Real.exp (-cθ * s) * (A_θ1 * ‖v‖ * Real.exp (-lam * s)) := by
      rw [hc1, hθ1_eq, abs_mul, abs_neg]
      exact mul_le_mul hsin_le hθ1_le (abs_nonneg _) (by positivity)
    have hc2_bd : |iteratedDeriv 2 (fun r ↦ 1 + Real.cos (U (s, r)).1) t| ≤
        A_θ1 ^ 2 * ‖v‖ ^ 2 * Real.exp (-2 * lam * s) +
        C_tr * Real.exp (-cθ * s) * (A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s)) := by
      rw [hc2, hθ1_eq, hθ2_eq]
      have ha : |-Real.cos (U (s, t)).1 * (u₁ s).1 ^ 2| ≤
          A_θ1 ^ 2 * ‖v‖ ^ 2 * Real.exp (-2 * lam * s) := by
        rw [abs_mul, abs_neg, abs_pow]
        have hsq : |(u₁ s).1| ^ 2 ≤ A_θ1 ^ 2 * ‖v‖ ^ 2 * Real.exp (-2 * lam * s) := by
          refine (pow_le_pow_left₀ (abs_nonneg _) hθ1_le 2).trans_eq ?_
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        exact (mul_le_of_le_one_left (sq_nonneg |(u₁ s).1|)
          (Real.abs_cos_le_one (U (s, t)).1)).trans hsq
      have hb : |Real.sin (U (s, t)).1 * (u₂ s).1| ≤
          C_tr * Real.exp (-cθ * s) * (A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s)) := by
        rw [abs_mul]
        exact mul_le_mul hsin_le hθ2_le (abs_nonneg _) (by positivity)
      have hsub := abs_sub (-Real.cos (U (s, t)).1 * (u₁ s).1 ^ 2)
        (Real.sin (U (s, t)).1 * (u₂ s).1)
      linarith only [hsub, ha, hb]
    have hc3_bd : |iteratedDeriv 3 (fun r ↦ 1 + Real.cos (U (s, r)).1) t| ≤
        C_tr * Real.exp (-cθ * s) * (A_θ1 ^ 3 * ‖v‖ ^ 3 * Real.exp (-3 * lam * s)) +
        3 * (A_θ1 * ‖v‖ * Real.exp (-lam * s)) * (A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s)) +
        C_tr * Real.exp (-cθ * s) * (A₃ * ‖v‖ ^ 3 * Real.exp (3 * ε * s)) := by
      rw [hc3, hθ1_eq, hθ2_eq, hθ3_eq]
      have ht1 : |Real.sin (U (s, t)).1 * (u₁ s).1 ^ 3| ≤
          C_tr * Real.exp (-cθ * s) * (A_θ1 ^ 3 * ‖v‖ ^ 3 * Real.exp (-3 * lam * s)) := by
        rw [abs_mul, abs_pow]
        have hcu : |(u₁ s).1| ^ 3 ≤ A_θ1 ^ 3 * ‖v‖ ^ 3 * Real.exp (-3 * lam * s) := by
          refine (pow_le_pow_left₀ (abs_nonneg _) hθ1_le 3).trans_eq ?_
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        exact mul_le_mul hsin_le hcu (by positivity) (by positivity)
      have ht2 : |3 * Real.cos (U (s, t)).1 * (u₁ s).1 * (u₂ s).1| ≤
          3 * (A_θ1 * ‖v‖ * Real.exp (-lam * s)) * (A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hcos : 3 * |Real.cos (U (s, t)).1| * |(u₁ s).1| ≤ 3 * |(u₁ s).1| := by
          have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (U (s, t)).1)
            (by norm_num : (0 : ℝ) ≤ 3)
          rw [mul_one] at h1
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (u₁ s).1)
        have hprod : 3 * |(u₁ s).1| * |(u₂ s).1| ≤
            3 * (A_θ1 * ‖v‖ * Real.exp (-lam * s)) * (A₂ * ‖v‖ ^ 2 * Real.exp (2 * ε * s)) := by
          have h1 := mul_le_mul hθ1_le hθ2_le (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)
          linarith only [h2]
        exact (mul_le_mul_of_nonneg_right hcos (abs_nonneg (u₂ s).1)).trans hprod
      have ht3 : |Real.sin (U (s, t)).1 * (u₃ s).1| ≤
          C_tr * Real.exp (-cθ * s) * (A₃ * ‖v‖ ^ 3 * Real.exp (3 * ε * s)) := by
        rw [abs_mul]
        exact mul_le_mul hsin_le hθ3_le (abs_nonneg _) (by positivity)
      have h1 := abs_sub (Real.sin (U (s, t)).1 * (u₁ s).1 ^ 3 -
        3 * Real.cos (U (s, t)).1 * (u₁ s).1 * (u₂ s).1) (Real.sin (U (s, t)).1 * (u₃ s).1)
      have h2 := abs_sub (Real.sin (U (s, t)).1 * (u₁ s).1 ^ 3)
        (3 * Real.cos (U (s, t)).1 * (u₁ s).1 * (u₂ s).1)
      linarith only [h1, h2, ht1, ht2, ht3]
    have hres := leibniz3_exp_bound
      (c0 := 1 + Real.cos (U (s, t)).1)
      (c1 := deriv (fun r ↦ 1 + Real.cos (U (s, r)).1) t)
      (c2 := iteratedDeriv 2 (fun r ↦ 1 + Real.cos (U (s, r)).1) t)
      (c3 := iteratedDeriv 3 (fun r ↦ 1 + Real.cos (U (s, r)).1) t)
      (f0 := centerHFactor α₀ β₀ μ₀ (U (s, t), ηr t))
      (f1 := deriv (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t)
      (f2 := iteratedDeriv 2 (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t)
      (f3 := iteratedDeriv 3 (fun r ↦ centerHFactor α₀ β₀ μ₀ (U (s, r), ηr r)) t)
      (C_tr := C_tr) (A_θ1 := A_θ1) (A₂ := A₂) (A₃ := A₃) (B := B)
      (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) (nv := ‖v‖) (cθ := cθ) (ε := ε) (lam := lam) (γ := γ)
      (s := s)
      hcθ hlam hs_nn hε_c hε_l hγ_c hγ_l hC_tr.le hAt_nn hA2_nn hA3_nn hB_pos.le
      hF1_nn hF2_nn hF3_nn (norm_nonneg v)
      hcos1_le hc1_bd hc2_bd hc3_bd hF0_le hF1_le hF2_le hF3_le
    have hM_eq : M_tail =
        (C_tr * A_θ1 ^ 3 + 3 * A_θ1 * A₂ + C_tr * A₃) * B +
        3 * (A_θ1 ^ 2 + C_tr * A₂) * F₁ +
        3 * (C_tr * A_θ1) * F₂ +
        C_tr ^ 2 * F₃ := rfl
    rw [hM_eq]
    exact hres
  have hincr := abs_sub_le_of_hasDerivAt_abs_le_exp (T₀ := T₀) (M := M_tail * ‖v‖ ^ 3)
    (lam := γ) hγ (by positivity) hG3_tail hG3_deriv_bd hτ
  have hG3_T0 : |iteratedDeriv 3 (fun r ↦ G (T₀, r)) t| ≤ M_H0 * ‖v‖ ^ 3 := by
    have h3 := (hbd_H0 t ht).2.2.2
    rw [Real.norm_eq_abs] at h3
    exact h3
  have hexp_le1 : Real.exp (-γ * T₀) ≤ 1 := by
    rw [neg_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le hT₀_nn))
  have htail_le : M_tail * ‖v‖ ^ 3 / γ * Real.exp (-γ * T₀) ≤ (M_tail / γ) * ‖v‖ ^ 3 := by
    have h1 : M_tail * ‖v‖ ^ 3 / γ * Real.exp (-γ * T₀) ≤ M_tail * ‖v‖ ^ 3 / γ * 1 :=
      mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
    have h2 : M_tail * ‖v‖ ^ 3 / γ * 1 = M_tail / γ * ‖v‖ ^ 3 := by ring
    linarith only [h1, h2]
  have htri : |iteratedDeriv 3 (fun r ↦ G (τ, r)) t| ≤
      |iteratedDeriv 3 (fun r ↦ G (τ, r)) t - iteratedDeriv 3 (fun r ↦ G (T₀, r)) t| +
      |iteratedDeriv 3 (fun r ↦ G (T₀, r)) t| := by
    have hadd := abs_add_le
      (iteratedDeriv 3 (fun r ↦ G (τ, r)) t - iteratedDeriv 3 (fun r ↦ G (T₀, r)) t)
      (iteratedDeriv 3 (fun r ↦ G (T₀, r)) t)
    rw [sub_add_cancel] at hadd
    exact hadd
  have hM_eq : M_unif = M_H0 + M_tail / γ := rfl
  rw [hM_eq]
  have hM_eq2 : (M_H0 + M_tail / γ) * ‖v‖ ^ 3 = M_H0 * ‖v‖ ^ 3 + M_tail / γ * ‖v‖ ^ 3 := by ring
  linarith only [htri, hincr, hG3_T0, htail_le, hM_eq2]

/-- Uniform cubic-remainder asymptotic energy expansion (`eq:second order approx`,
`main.tex:1079-1084`) for `centerHamiltonianLim` on a neighborhood of
$\eta_0 = (0, 2\sqrt{-\mu_0}/\alpha_0, h^\ast)$. -/
theorem centerHamiltonianLim_taylor_bound {α₀ β₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) :
    let h₀ := hUpperThreshold α₀ β₀ μ₀
    let κ₀ := Real.sqrt (-μ₀)
    let η₀ : ℝ × ℝ × ℝ := (0, 2 * κ₀ / α₀, h₀)
    ∃ δ > 0, ∃ C > 0, ∀ η ∈ Metric.ball η₀ δ,
      Tendsto (fun ξ ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η ξ, η)) atTop
        (𝓝 (centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η)) ∧
      centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η ≤ 0 ∧
      |centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η -
          centerQuadForm α₀ μ₀ (η.2.1 - η₀.2.1) (η.2.2 - η₀.2.2)| ≤
        C * ‖η - η₀‖ ^ 3 := by
  intro h₀ κ₀ η₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  obtain ⟨δ_tr, hδ_tr, T₀, hT₀_one, cθ, hcθ, C_tr, hC_tr, ε, hε, lam, hlam, B, hB_ge,
    hε_le, hlam_le, htrap⟩ := center_uniform_trapping (β₀ := β₀) hα₀ hμ₀
  have hT₀_nn : 0 ≤ T₀ := by linarith
  have hB_pos : 0 < B := by linarith
  have hu_T0_cd : ContDiffAt ℝ (3 : ℕ) (fun η ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀) η₀ := by
    have h1 := ((htrap η₀ (Metric.mem_ball_self hδ_tr)).2.2.2 T₀ le_rfl).2.1
    have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun η : ℝ × ℝ × ℝ ↦ (T₀, η)) η₀ :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (ContDiffAt.comp
      (g := fun q : ℝ × (ℝ × ℝ × ℝ) ↦ centerSol α₀ β₀ μ₀ hα₀ hμ₀ q.2 q.1)
      η₀ h1 (hpair.of_le (by simp))).of_le (by norm_cast)
  have hH_T0_cd : ContDiffAt ℝ (3 : ℕ)
      (fun η ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀, η)) η₀ := by
    have h1 := ((htrap η₀ (Metric.mem_ball_self hδ_tr)).2.2.2 T₀ le_rfl).2.2.2.2.1
    exact ContDiffAt.comp (g := centerH α₀ β₀ μ₀)
      (f := fun η ↦ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η T₀, η))
      η₀ (h1.of_le (by simp)) (hu_T0_cd.prodMk contDiffAt_id)
  obtain ⟨δ_u0, hδ_u0, M_u0, hM_u0, hbd_u0⟩ := exists_ball_deriv3_bounds_affine hu_T0_cd
  obtain ⟨δ_H0, hδ_H0, M_H0, hM_H0, hbd_H0⟩ := exists_ball_deriv3_bounds_affine hH_T0_cd
  let A₁ : ℝ := Real.exp (-ε * T₀) * (2 * M_u0) + 2 * B / (ε / 2) + 1
  have hA₁ : 1 ≤ A₁ := le_add_of_nonneg_left (by positivity)
  let A₂ : ℝ := Real.exp (-2 * ε * T₀) * (2 * M_u0) + 2 * B * (A₁ + 1) ^ 2 / (3 * ε / 2) + 1
  have hA₂ : 1 ≤ A₂ := by
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    exact le_add_of_nonneg_left (by positivity)
  let A₃ : ℝ := Real.exp (-3 * ε * T₀) * (2 * M_u0) +
    2 * B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1)) / (5 * ε / 2) + 1
  have hA₃ : 1 ≤ A₃ := by
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    have hA2_nn : 0 ≤ A₂ := by linarith only [hA₂]
    exact le_add_of_nonneg_left (by positivity)
  let A_θ1 : ℝ := Real.exp (lam * T₀) * M_u0 + C_tr * A₁ / (κ₀ / 4 - lam) + 1
  have hlam_lt : lam < κ₀ / 4 := by linarith [hlam_le.trans (min_le_left _ _)]
  have hA_θ1 : 1 ≤ A_θ1 := by
    have hA1_nn : 0 ≤ A₁ := by linarith only [hA₁]
    have hsub : 0 < κ₀ / 4 - lam := sub_pos.mpr hlam_lt
    exact le_add_of_nonneg_left (by positivity)
  let F₁ : ℝ := B * (A₁ + 1)
  let F₂ : ℝ := B * ((A₁ + 1) ^ 2 + A₂)
  let F₃ : ℝ := B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃)
  let γ : ℝ := min (cθ / 2) (lam / 2)
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  let M_tail : ℝ :=
    (C_tr * A_θ1 ^ 3 + 3 * A_θ1 * A₂ + C_tr * A₃) * B +
    3 * (A_θ1 ^ 2 + C_tr * A₂) * F₁ +
    3 * (C_tr * A_θ1) * F₂ +
    C_tr ^ 2 * F₃
  have hM_tail_nn : 0 ≤ M_tail := by
    have h1 : 0 ≤ A₁ := by linarith only [hA₁]
    have h2 : 0 ≤ A₂ := by linarith only [hA₂]
    have h3 : 0 ≤ A₃ := by linarith only [hA₃]
    have h4 : 0 ≤ A_θ1 := by linarith only [hA_θ1]
    change 0 ≤ (C_tr * A_θ1 ^ 3 + 3 * A_θ1 * A₂ + C_tr * A₃) * B +
      3 * (A_θ1 ^ 2 + C_tr * A₂) * (B * (A₁ + 1)) +
      3 * (C_tr * A_θ1) * (B * ((A₁ + 1) ^ 2 + A₂)) +
      C_tr ^ 2 * (B * ((A₁ + 1) ^ 3 + 3 * A₂ * (A₁ + 1) + A₃))
    positivity
  let M_unif : ℝ := M_H0 + M_tail / γ
  have hM_unif : 0 < M_unif := add_pos_of_pos_of_nonneg hM_H0 (div_nonneg hM_tail_nn hγ.le)
  let δ : ℝ := min δ_tr (min δ_u0 δ_H0)
  have hδ : 0 < δ := lt_min hδ_tr (lt_min hδ_u0 hδ_H0)
  refine ⟨δ, hδ, M_unif, hM_unif, fun η hη ↦ ?_⟩
  have hη_tr : η ∈ Metric.ball η₀ δ_tr := Metric.ball_subset_ball (min_le_left _ _) hη
  obtain ⟨H_lim, hH_le, hH_tend⟩ := (htrap η hη_tr).2.2.1
  have hHlim_eq : centerHamiltonianLim α₀ β₀ μ₀ hα₀ hμ₀ η = H_lim := by
    rw [centerHamiltonianLim_apply]
    have hH_tend' : Tendsto (fun ξ ↦
        let P := centerParamMap α₀ β₀ μ₀ η
        let u := centerSol α₀ β₀ μ₀ hα₀ hμ₀ η
        hamiltonianPiDiff P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
          P.2.2.2.2.2.2 (u ξ).2.1 (u ξ).2.2) atTop (𝓝 H_lim) := by
      simpa only [centerH_apply] using hH_tend
    exact hH_tend'.limUnder_eq
  rw [hHlim_eq]
  refine ⟨hH_tend, hH_le, ?_⟩
  set v : ℝ × ℝ × ℝ := η - η₀
  have hv_lt_tr : ‖v‖ < δ_tr := by
    simpa [v, dist_eq_norm] using Metric.mem_ball.mp hη_tr
  have hv_lt_u0 : ‖v‖ < δ_u0 := by
    have h1 : η ∈ Metric.ball η₀ δ_u0 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hη
    simpa [v, dist_eq_norm] using Metric.mem_ball.mp h1
  have hv_lt_H0 : ‖v‖ < δ_H0 := by
    have h1 : η ∈ Metric.ball η₀ δ_H0 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hη
    simpa [v, dist_eq_norm] using Metric.mem_ball.mp h1
  have hηr_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, η₀ + t • v ∈ Metric.ball η₀ δ_tr := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv_lt_tr
  have hunif := centerHamiltonianLim_taylor_unif3 (β₀ := β₀) (δ_tr := δ_tr) (T₀ := T₀)
    (cθ := cθ) (C_tr := C_tr) (ε := ε) (lam := lam) (B := B) (M_u0 := M_u0) (M_H0 := M_H0)
    hα₀ hμ₀ hT₀_nn hcθ hC_tr hε hlam hB_pos hε_le hlam_le hM_u0 htrap
    hηr_ball (hbd_u0 v hv_lt_u0) (hbd_H0 v hv_lt_H0)
  have htau_bd : ∀ τ ≥ T₀,
      |centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ, η) -
        (-(α₀ / κ₀) *
          ((centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 - α₀ / 2 * v.2.1) ^ 2 +
            (centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 -
              (β₀ / (2 * κ₀) * v.1 + (2 + α₀ ^ 2) / 2 * v.2.1 -
                α₀ / (2 * κ₀) * v.2.2)) ^ 2))| ≤
        M_unif * ‖v‖ ^ 3 := by
    intro τ hτ
    have hτ_nn : 0 ≤ τ := hT₀_nn.trans hτ
    obtain ⟨hj0, hj1, hj2⟩ := centerH_ray_taylor_jet (β₀ := β₀) hα₀ hμ₀ v hτ_nn
    have hrem := abs_sub_quad_le_of_iteratedDeriv3_le
      (f := fun s ↦ centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + s • v) τ, η₀ + s • v))
      (M := M_unif * ‖v‖ ^ 3) (by positivity)
      (fun t ht ↦ (hunif τ hτ t ht).1) hj0 hj1 (fun t ht ↦ (hunif τ hτ t ht).2)
    have hG1 : centerSol α₀ β₀ μ₀ hα₀ hμ₀ (η₀ + (1 : ℝ) • v) τ =
        centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ := by
      dsimp only [v]; rw [one_smul, add_sub_cancel]
    have hG2 : η₀ + (1 : ℝ) • v = η := by
      dsimp only [v]; rw [one_smul, add_sub_cancel]
    rw [hG1, hG2, hj2] at hrem
    exact hrem
  have hquad_tend : Tendsto (fun τ ↦
      -(α₀ / κ₀) *
        ((centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 - α₀ / 2 * v.2.1) ^ 2 +
          (centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 -
            (β₀ / (2 * κ₀) * v.1 + (2 + α₀ ^ 2) / 2 * v.2.1 -
              α₀ / (2 * κ₀) * v.2.2)) ^ 2)) atTop
      (𝓝 (centerQuadForm α₀ μ₀ v.2.1 v.2.2)) := by
    simpa only [centerQuadForm_apply, κ₀] using
      tendsto_centerVar_sub_equilDeriv_sq_atTop (β := β₀) hα₀ hμ₀ v.1 v.2.1 v.2.2
  have hdiff_tend : Tendsto (fun τ ↦
      |centerH α₀ β₀ μ₀ (centerSol α₀ β₀ μ₀ hα₀ hμ₀ η τ, η) -
        (-(α₀ / κ₀) *
          ((centerVarP α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 - α₀ / 2 * v.2.1) ^ 2 +
            (centerVarQ α₀ β₀ μ₀ τ v.1 v.2.1 v.2.2 -
              (β₀ / (2 * κ₀) * v.1 + (2 + α₀ ^ 2) / 2 * v.2.1 -
                α₀ / (2 * κ₀) * v.2.2)) ^ 2))|) atTop
      (𝓝 |H_lim - centerQuadForm α₀ μ₀ v.2.1 v.2.2|) :=
    (hH_tend.sub hquad_tend).abs
  exact le_of_tendsto hdiff_tend ((eventually_ge_atTop T₀).mono htau_bd)


end Papers.arxiv_1907_07470
end
