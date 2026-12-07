module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon and Rahim Kargar,
"Further results for a subclass of univalent functions related with differential equation",
arXiv:1901.02408 (v2), https://arxiv.org/abs/1901.02408. Original paper copyright (c) 2019
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import Papers.arxiv_1901_02408.Defs

/-!
# Fekete–Szegő Functional, Inverse Coefficients, and Symmetric Toeplitz Determinants on $\Omega$

This module formalizes under standard Lean axioms the coefficient problems on the Peng–Zhong
univalent class $\Omega$ (`IsPengZhong`) studied in Section 6 of Hesam Mahzoon and Rahim Kargar,
*Further results for a subclass of univalent functions related with differential equation*
(`arXiv:1901.02408v2`). All declarations in this module live in `namespace Papers.arxiv_1901_02408`:

1. **Carathéodory parameterization of initial Taylor coefficients**: expressing $a_2, a_3, a_4$ of
   $f \in \Omega$ in terms of a normalized Carathéodory function $p \in \mathcal{P}$ via the Schwarz
   map $\omega(z) = 2 z (f(z)/z)'$.
2. **Sharp $k$-th root and classical Fekete–Szegő inequalities**: sharp upper bounds and extremal
   attainment on $\Omega$ for $|b_{2k+1} - \mu b_{k+1}^2|$ ($k \ge 1$) of $F_k(z) = (f(z^k))^{1/k}$
   and for $|a_3 - \mu a_2^2|$.
3. **Inverse Taylor coefficient bounds up to degree $4$**: sharp bounds $|b_2| \le 1 / 2$,
   $|b_3| \le 1 / 2$, and $|b_4| \le 5 / 8$ (via Carlson's inequality on $2 (f(z)/z)'$) together
   with the paper's stated bound $|b_4| \le 19 / 24$ and its non-attainability on $\Omega$.
4. **Symmetric Toeplitz determinants $T_2(n)$, $T_3(1)$, and $T_3(2)$**: exact sharp maxima
   $|T_2(n)| \le \frac{1}{4(n-1)^2}$ ($n \ge 2$), $|T_3(1)| \le 3 / 2$, and $|T_3(2)| \le 1 / 8$
   with extremal witnesses in $\Omega$, alongside the paper's stated upper bounds and proofs that
   those larger constants are not attained on $\Omega$.

## Main declarations

- **Carathéodory parameterization**: `IsPengZhong.exists_isNormalizedCaratheodory_taylorCoeffZero`.
- **$k$-th root and classical Fekete–Szegő inequalities**:
  `IsPengZhong.norm_rootTransformDisc_feketeSzego_le`,
  `exists_isPengZhong_norm_rootTransformDisc_feketeSzego_eq`, `IsPengZhong.norm_feketeSzego_le`,
  `exists_isPengZhong_norm_feketeSzego_eq`.
- **Inverse Taylor coefficients**: `IsPengZhong.norm_invFunOn_taylorCoeffZero_two_le`,
  `IsPengZhong.norm_invFunOn_taylorCoeffZero_three_le`,
  `IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_nineteen_div_twenty_four`,
  `IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_five_eighths`,
  `norm_invFunOn_taylorCoeffZero_pengZhongExtremal_two`,
  `not_exists_isPengZhong_norm_invFunOn_taylorCoeffZero_four_eq`.
- **Symmetric Toeplitz determinants**: `IsPengZhong.norm_taylorSymmToeplitzDet_two_le_sharp`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_sharp`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_sharp`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_two_le_paper`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_paper`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_paper`,
  `norm_taylorSymmToeplitzDet_two_pengZhongExtremal`,
  `isPengZhong_and_norm_taylorSymmToeplitzDet_three_one_quadMonomial`,
  `norm_taylorSymmToeplitzDet_three_two_pengZhongExtremal_two`,
  `not_exists_isPengZhong_norm_taylorSymmToeplitzDet_two_eq_paper`,
  `not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_one_eq_paper`,
  `not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_two_eq_paper`.

## Source correspondence

In `HM-RK.tex` (`arXiv:1901.02408v2`, Section 6, `lines 420–602`):

- $k$-th root transform expansion (Eqs. (6.1)–(6.3), `lines 421–435`): `Complex.rootTransformDisc`,
  `Complex.taylorCoeffZero_rootTransformDisc_add_one`,
  `Complex.taylorCoeffZero_rootTransformDisc_two_mul_add_one`.
- Keogh–Merkes Carathéodory Fekete–Szegő lemma (Lemma 6.1, `lines 438–448`):
  `Complex.IsNormalizedCaratheodory.norm_feketeSzego_le`,
  `Complex.exists_isNormalizedCaratheodory_norm_feketeSzego_eq`.
- Carathéodory parameterization of $a_2, a_3, a_4$ (Eqs. (6.5)–(6.9), `lines 460–479` and
  `590–592`): `IsPengZhong.exists_isNormalizedCaratheodory_taylorCoeffZero`.
- Sharp $k$-th root Fekete–Szegő inequality (Theorem 6.1, Eq. (6.4), `lines 450–490`):
  `IsPengZhong.norm_rootTransformDisc_feketeSzego_le`,
  `exists_isPengZhong_norm_rootTransformDisc_feketeSzego_eq`.
- Classical Fekete–Szegő inequality on $\Omega$ (Theorem 6.2, `lines 493–499`):
  `IsPengZhong.norm_feketeSzego_le`, `exists_isPengZhong_norm_feketeSzego_eq`.
- Inverse Taylor coefficients and sharp fourth-coefficient bound (Eq. (6.10), Corollary 6.1,
  `lines 501–536`): `IsPengZhong.norm_invFunOn_taylorCoeffZero_two_le`,
  `IsPengZhong.norm_invFunOn_taylorCoeffZero_three_le`,
  `IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_nineteen_div_twenty_four`,
  `IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_five_eighths`,
  `norm_invFunOn_taylorCoeffZero_pengZhongExtremal_two`,
  `not_exists_isPengZhong_norm_invFunOn_taylorCoeffZero_four_eq`.
- Symmetric Toeplitz determinant bounds (Theorem 6.3, `lines 538–602`):
  `IsPengZhong.norm_taylorSymmToeplitzDet_two_le_sharp`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_sharp`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_sharp`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_two_le_paper`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_paper`,
  `IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_paper`,
  `norm_taylorSymmToeplitzDet_two_pengZhongExtremal`,
  `isPengZhong_and_norm_taylorSymmToeplitzDet_three_one_quadMonomial`,
  `norm_taylorSymmToeplitzDet_three_two_pengZhongExtremal_two`,
  `not_exists_isPengZhong_norm_taylorSymmToeplitzDet_two_eq_paper`,
  `not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_one_eq_paper`,
  `not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_two_eq_paper`.

## Formalization Notes

Two localized statement discrepancies in Section 6 of `arXiv:1901.02408v2` are resolved in this
module (documented in detail in `README.md` under `## Formalization Notes`):

1. **Sharpness of the fourth inverse coefficient bound (Corollary 6.1, lines 511–536)**: Applying
   the triangle inequality to $b_4 = 5 a_2 (a_3 - a_2^2) - a_4$ yields the valid upper bound
   $|b_4| \le 19 / 24$
   (`IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_nineteen_div_twenty_four`), while
   $|b_2| \le 1 / 2$ and $|b_3| \le 1 / 2$ are sharp. However, $|a_2| = 1 / 2$ forces
   $\psi = 2 (f(z)/z)'$ to be constant of unit modulus by the maximum modulus principle, so
   $a_3 = a_4 = 0$. Using Carlson's inequality on $\psi$ establishes the exact sharp bound
   $|b_4| \le 5 / 8$ (`IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_five_eighths`), attained
   by $\widetilde{f}_2(z) = z + z^2 / 2$ (`norm_invFunOn_taylorCoeffZero_pengZhongExtremal_two`),
   whence $19 / 24$ is never attained on $\Omega$
   (`not_exists_isPengZhong_norm_invFunOn_taylorCoeffZero_four_eq`).
2. **Sharpness of symmetric Toeplitz determinant bounds and $a_4$ formula (`lines 551–602`)**: The
   stated bounds $|T_2(n)| \le \frac{1}{4(n-1)^2} + \frac{1}{4n^2}$ ($n \ge 2$),
   $|T_3(1)| \le 13 / 8$, and $|T_3(2)| \le 329 / 549$ hold as valid upper bounds, because the
   exact sharp maxima over $\Omega$ are $\frac{1}{4(n-1)^2}$ (by Parseval's inequality on
   $z f'(z) - f(z)$, attained by $\widetilde{f}_n$), $3 / 2$ (attained by
   $\widehat{f}_{\mathrm{i}/2}(z) = z + (\mathrm{i}/2) z^2$), and $1 / 8$ (attained by
   $\widetilde{f}_2$). Consequently none of the three stated paper constants is attained on
   $\Omega$. In addition, the inline identity $3 a_4 = \frac{1}{4}(p_3 - p_1 p_2 + \frac{1}{3}
   p_1^3)$ on line 591 has cubic coefficient $1 / 4$ rather than $1 / 3$
   (`IsPengZhong.exists_isNormalizedCaratheodory_taylorCoeffZero`).
-/

public section

open Complex PaperLib.Complex Filter Metric Set Topology

namespace Papers.arxiv_1901_02408

/-! ### Private Taylor coefficient helpers on `IsNormalizedAnalytic` and `IsPengZhong` -/

section PrivateHelpers

private lemma taylorCoeffZero_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_deriv (h : ℂ → ℂ) (m : ℕ) :
    taylorCoeffZero (deriv h) m = ((m + 1 : ℕ) : ℂ) * taylorCoeffZero h (m + 1) := by
  have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [hfm, hm1]

private lemma taylorCoeffZero_mul_id_of_diff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (m : ℕ) :
    taylorCoeffZero (fun z ↦ z * g z) (m + 1) = taylorCoeffZero g m := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 0 then 0 else taylorCoeffZero g (n - 1)) * z ^ n)
        (z * g z) := fun z hz ↦ by
    have hg_sum := (hasSum_taylorCoeffZero_mul_pow hg hz).mul_left z
    refine (Nat.succ_injective.hasSum_iff ?_).mp (hg_sum.congr_fun fun k ↦ ?_)
    · intro n hn
      have hn0 : n = 0 := by
        by_contra hne
        exact hn ⟨n - 1, Nat.succ_pred_eq_of_ne_zero hne⟩
      simp [hn0]
    · dsimp only [Function.comp_apply]
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, pow_succ', mul_left_comm]
  simpa using taylorCoeffZero_eq_of_hasSum_on_ball hsum (m + 1)

private lemma taylorCoeffZero_dslope_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (m : ℕ) :
    taylorCoeffZero (dslope f 0) m = taylorCoeffZero f (m + 1) := by
  have h := taylorCoeffZero_mul_id_of_diff hf.differentiableOn_dslope m
  rw [show (fun z ↦ z * dslope f 0 z) = f from funext fun z ↦ (hf.eq_mul_dslope z).symm] at h
  exact h.symm

private lemma taylorCoeffZero_deriv_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (m : ℕ) :
    taylorCoeffZero (deriv (dslope f 0)) m = ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 2) := by
  rw [taylorCoeffZero_deriv, taylorCoeffZero_dslope_of_isNormalizedAnalytic hf (m + 1)]

private lemma pengZhongMultiplier_spec {f : ℂ → ℂ} (hf : IsPengZhong f) :
    DifferentiableOn ℂ (fun z ↦ 2 * deriv (dslope f 0) z) (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(2 : ℂ) * deriv (dslope f 0) z‖ ≤ 1) ∧
      taylorCoeffZero f 2 = ((2 : ℂ) * deriv (dslope f 0) 0) / 2 ∧
      taylorCoeffZero f 3 = deriv (fun z ↦ (2 : ℂ) * deriv (dslope f 0) z) 0 / 4 ∧
      taylorCoeffZero f 4 = taylorCoeffZero (fun z ↦ (2 : ℂ) * deriv (dslope f 0) z) 2 / 6 := by
  let ψ : ℂ → ℂ := fun z ↦ 2 * deriv (dslope f 0) z
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_const 2).mul
      (hf.isNormalizedAnalytic.differentiableOn_dslope.deriv isOpen_ball)
  have hψ_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_ofNat]
    linarith [hf.norm_deriv_dslope_le_half hz]
  have hc : ∀ m : ℕ, taylorCoeffZero ψ m = 2 * ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 2) :=
    fun m ↦ by
      dsimp only [ψ]
      rw [taylorCoeffZero_const_mul, taylorCoeffZero_deriv_dslope hf.isNormalizedAnalytic m,
        mul_assoc]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  rw [taylorCoeffZero_zero] at h0
  rw [taylorCoeffZero_one] at h1
  refine ⟨hψ_diff, hψ_bdd, ?_, ?_, ?_⟩
  · linear_combination -h0 / 2
  · norm_num at h1
    linear_combination -h1 / 4
  · norm_num at h2
    linear_combination -h2 / 6

private lemma taylorCoeffZero_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    taylorCoeffZero (pengZhongExtremal n) m =
      if m = 1 then 1 else if m = n then 1 / (2 * ((n : ℂ) - 1)) else 0 := by
  let a : ℕ → ℂ := fun k ↦
    if k = 1 then 1 else if k = n then 1 / (2 * ((n : ℂ) - 1)) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (pengZhongExtremal n z) := fun z _ ↦ by
    have hfin : ∑ k ∈ ({1, n} : Finset ℕ), a k * z ^ k = pengZhongExtremal n z := by
      rw [Finset.sum_pair (by omega : 1 ≠ n)]
      simp [a, show n ≠ 1 by omega]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [a, hk.1, hk.2]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum m

private lemma taylorCoeffZero_quadMonomial (c : ℂ) (m : ℕ) :
    taylorCoeffZero (quadMonomial c) m =
      if m = 1 then 1 else if m = 2 then c else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 2 then c else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (quadMonomial c z) := fun z _ ↦ by
    have hfin : ∑ k ∈ ({1, 2} : Finset ℕ), a k * z ^ k = quadMonomial c z := by
      rw [Finset.sum_pair (by decide : 1 ≠ 2)]
      simp [a]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [a, hk.1, hk.2]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum m

end PrivateHelpers

/-! ### Carathéodory parameterization of initial Taylor coefficients on $\Omega$ -/

section CaratheodoryParameterization

/-- **Carathéodory parameterization of $a_2, a_3, a_4$ on $\Omega$.** For every `f` in
`IsPengZhong`, there exists a normalized Carathéodory function `p` in
`Complex.IsNormalizedCaratheodory` expressing the second, third, and fourth Taylor coefficients of
`f` at `0` via `a₂ = p₁ / 4`, `a₃ = (p₂ - p₁ ^ 2 / 2) / 8`, and
`a₄ = (p₃ - p₁ * p₂ + p₁ ^ 3 / 4) / 12`. -/
theorem IsPengZhong.exists_isNormalizedCaratheodory_taylorCoeffZero {f : ℂ → ℂ}
    (hf : IsPengZhong f) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      taylorCoeffZero f 2 = (1 / 4 : ℂ) * taylorCoeffZero p 1 ∧
      taylorCoeffZero f 3 =
        (1 / 8 : ℂ) * (taylorCoeffZero p 2 - (1 / 2 : ℂ) * taylorCoeffZero p 1 ^ 2) ∧
      taylorCoeffZero f 4 =
        (1 / 12 : ℂ) * (taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2 +
          (1 / 4 : ℂ) * taylorCoeffZero p 1 ^ 3) := by
  obtain ⟨hψ_diff, hψ_bdd, _, _, _⟩ := pengZhongMultiplier_spec hf
  let ψ : ℂ → ℂ := fun z ↦ 2 * deriv (dslope f 0) z
  let ω : ℂ → ℂ := fun z ↦ z * ψ z
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := differentiableOn_id.mul hψ_diff
  have hω0 : ω 0 = 0 := zero_mul _
  have hω_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖ := fun z hz ↦ by
    dsimp only [ω]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg z) (hψ_bdd z hz)
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr ⟨ω, hω_diff, hω0, hω_norm, fun _ _ ↦ rfl⟩
  have hcayley_ev : cayleySchwarzMap p =ᶠ[𝓝 (0 : ℂ)] ω := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hlt : ‖ω z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    have hp1 : p z + 1 ≠ 0 := by
      have hp_add : p z + 1 = 2 / (1 - ω z) := by
        dsimp only [p]
        field_simp [h1ω]
        ring
      rw [hp_add]
      exact div_ne_zero two_ne_zero h1ω
    rw [cayleySchwarzMap_apply]
    dsimp only [p] at hp1 ⊢
    field_simp [h1ω, hp1]
    ring
  have hω_coeff : ∀ m : ℕ,
      taylorCoeffZero (cayleySchwarzMap p) (m + 1) =
        2 * ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 2) := fun m ↦ by
    rw [taylorCoeffZero_congr_nhds hcayley_ev (m + 1), taylorCoeffZero_mul_id_of_diff hψ_diff m,
      taylorCoeffZero_const_mul, taylorCoeffZero_deriv_dslope hf.isNormalizedAnalytic m, mul_assoc]
  have hc1 := (hω_coeff 0).symm.trans
    (IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_one hp)
  have hc2 := (hω_coeff 1).symm.trans
    (IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_two hp)
  have hc3 := (hω_coeff 2).symm.trans
    (IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_three hp)
  norm_num at hc1 hc2 hc3
  refine ⟨p, hp, ?_, ?_, ?_⟩ <;> rw [taylorCoeffZero_one]
  · linear_combination hc1 / 2
  · linear_combination hc2 / 4
  · linear_combination hc3 / 6

end CaratheodoryParameterization

/-! ### Sharp $k$-th root and classical Fekete–Szegő inequalities on $\Omega$ -/

section FeketeSzego

/-- **Sharp $k$-th root Fekete–Szegő inequality on $\Omega$.** For every `f` in
`IsPengZhong`, complex parameter `μ : ℂ`, and integer `1 ≤ k`, the Taylor coefficients
`b_{k + 1}` and `b_{2 * k + 1}` of `Complex.rootTransformDisc k f` satisfy
`‖b_{2 * k + 1} - μ * b_{k + 1} ^ 2‖ ≤ (1 / (4 * k)) * max 1 ‖(2 * μ + k - 1) / (2 * k)‖`. -/
theorem IsPengZhong.norm_rootTransformDisc_feketeSzego_le {f : ℂ → ℂ} (hf : IsPengZhong f)
    (μ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
        μ * taylorCoeffZero (rootTransformDisc k f) (k + 1) ^ 2‖ ≤
      (1 / (4 * (k : ℝ))) * max 1 ‖(2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ))‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun _ hz ↦ hf.dslope_ne_zero hz
  rw [taylorCoeffZero_rootTransformDisc_add_one hk hf.isNormalizedAnalytic hne,
    taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hf.isNormalizedAnalytic hne]
  obtain ⟨p, hp, ha2, ha3, _⟩ := hf.exists_isNormalizedCaratheodory_taylorCoeffZero
  let ν : ℂ := (3 * (k : ℂ) + 2 * μ - 1) / (4 * (k : ℂ))
  have hp2_eq : taylorCoeffZero p 2 = iteratedDeriv 2 p 0 / 2 := by
    rw [taylorCoeffZero_def]
    norm_num
  have hp1_eq : taylorCoeffZero p 1 = deriv p 0 := taylorCoeffZero_one p
  have hid : (1 / (k : ℂ)) * taylorCoeffZero f 3 -
        (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) * taylorCoeffZero f 2 ^ 2 -
        μ * ((1 / (k : ℂ)) * taylorCoeffZero f 2) ^ 2 =
      (1 / (8 * (k : ℂ))) * (iteratedDeriv 2 p 0 / 2 - ν * deriv p 0 ^ 2) := by
    rw [ha2, ha3, hp1_eq, hp2_eq]
    dsimp only [ν]
    field_simp [hk_ne]
    ring
  have h2ν : 2 * ν - 1 = (2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ)) := by
    dsimp only [ν]
    field_simp [hk_ne]
    ring
  have hfs := hp.norm_feketeSzego_le ν
  rw [h2ν] at hfs
  have h8k_norm : ‖(1 / (8 * (k : ℂ)) : ℂ)‖ = 1 / (8 * (k : ℝ)) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  rw [hid, norm_mul, h8k_norm]
  calc (1 / (8 * (k : ℝ))) * ‖iteratedDeriv 2 p 0 / 2 - ν * deriv p 0 ^ 2‖
      ≤ (1 / (8 * (k : ℝ))) * (2 * max 1 ‖(2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ))‖) :=
        mul_le_mul_of_nonneg_left hfs (by positivity)
    _ = (1 / (4 * (k : ℝ))) * max 1 ‖(2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ))‖ := by ring

/-- **Sharpness of the $k$-th root Fekete–Szegő inequality on $\Omega$.** For every `μ : ℂ` and
`1 ≤ k`, there exists `f` in `IsPengZhong` attaining equality in
`IsPengZhong.norm_rootTransformDisc_feketeSzego_le`. -/
theorem exists_isPengZhong_norm_rootTransformDisc_feketeSzego_eq (μ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : ℂ → ℂ, IsPengZhong f ∧
      ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
          μ * taylorCoeffZero (rootTransformDisc k f) (k + 1) ^ 2‖ =
        (1 / (4 * (k : ℝ))) * max 1 ‖(2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ))‖ := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4k_norm : ‖(1 / (4 * (k : ℂ)) : ℂ)‖ = 1 / (4 * (k : ℝ)) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  by_cases hμ : 1 ≤ ‖(2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ))‖
  · have hf2 : IsPengZhong (pengZhongExtremal 2) := isPengZhong_pengZhongExtremal (by decide)
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (pengZhongExtremal 2) 0 z ≠ 0 :=
      fun _ hz ↦ hf2.dslope_ne_zero hz
    refine ⟨pengZhongExtremal 2, hf2, ?_⟩
    rw [taylorCoeffZero_rootTransformDisc_add_one hk hf2.isNormalizedAnalytic hne,
      taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hf2.isNormalizedAnalytic hne,
      taylorCoeffZero_pengZhongExtremal (by decide) 2,
      taylorCoeffZero_pengZhongExtremal (by decide) 3]
    have halg : (1 / (k : ℂ)) *
          (if (3 : ℕ) = 1 then (1 : ℂ)
            else if (3 : ℕ) = 2 then 1 / (2 * (((2 : ℕ) : ℂ) - 1)) else 0) -
          (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) *
            (if (2 : ℕ) = 1 then (1 : ℂ)
              else if (2 : ℕ) = 2 then 1 / (2 * (((2 : ℕ) : ℂ) - 1)) else 0) ^ 2 -
          μ * ((1 / (k : ℂ)) *
            (if (2 : ℕ) = 1 then (1 : ℂ)
              else if (2 : ℕ) = 2 then 1 / (2 * (((2 : ℕ) : ℂ) - 1)) else 0)) ^ 2 =
        -(1 / (4 * (k : ℂ))) * ((2 * μ + (k : ℂ) - 1) / (2 * (k : ℂ))) := by
      norm_num
      field_simp [hk_ne]
      ring
    rw [halg, neg_mul, norm_neg, norm_mul, h4k_norm, max_eq_right hμ]
  · have hf3 : IsPengZhong (pengZhongExtremal 3) := isPengZhong_pengZhongExtremal (by decide)
    have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (pengZhongExtremal 3) 0 z ≠ 0 :=
      fun _ hz ↦ hf3.dslope_ne_zero hz
    refine ⟨pengZhongExtremal 3, hf3, ?_⟩
    rw [taylorCoeffZero_rootTransformDisc_add_one hk hf3.isNormalizedAnalytic hne,
      taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hf3.isNormalizedAnalytic hne,
      taylorCoeffZero_pengZhongExtremal (by decide) 2,
      taylorCoeffZero_pengZhongExtremal (by decide) 3]
    have halg : (1 / (k : ℂ)) *
          (if (3 : ℕ) = 1 then (1 : ℂ)
            else if (3 : ℕ) = 3 then 1 / (2 * (((3 : ℕ) : ℂ) - 1)) else 0) -
          (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) *
            (if (2 : ℕ) = 1 then (1 : ℂ)
              else if (2 : ℕ) = 3 then 1 / (2 * (((3 : ℕ) : ℂ) - 1)) else 0) ^ 2 -
          μ * ((1 / (k : ℂ)) *
            (if (2 : ℕ) = 1 then (1 : ℂ)
              else if (2 : ℕ) = 3 then 1 / (2 * (((3 : ℕ) : ℂ) - 1)) else 0)) ^ 2 =
        1 / (4 * (k : ℂ)) := by
      norm_num
    rw [halg, h4k_norm, max_eq_left (le_of_not_ge hμ), mul_one]

/-- **Sharp classical Fekete–Szegő inequality on $\Omega$.** For every `f` in `IsPengZhong`
and every `μ : ℂ`, `‖taylorCoeffZero f 3 - μ * taylorCoeffZero f 2 ^ 2‖ ≤ (1 / 4) * max 1 ‖μ‖`. -/
theorem IsPengZhong.norm_feketeSzego_le {f : ℂ → ℂ} (hf : IsPengZhong f) (μ : ℂ) :
    ‖taylorCoeffZero f 3 - μ * taylorCoeffZero f 2 ^ 2‖ ≤ (1 / 4 : ℝ) * max 1 ‖μ‖ := by
  have h1 := hf.norm_rootTransformDisc_feketeSzego_le μ (le_refl 1)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun _ hz ↦ hf.dslope_ne_zero hz
  have hb2 := taylorCoeffZero_rootTransformDisc_add_one (le_refl 1) hf.isNormalizedAnalytic hne
  have hb3 :=
    taylorCoeffZero_rootTransformDisc_two_mul_add_one (le_refl 1) hf.isNormalizedAnalytic hne
  norm_num at hb2 hb3 h1
  rwa [hb2, hb3] at h1

/-- **Sharpness of the classical Fekete–Szegő inequality on $\Omega$.** For every `μ : ℂ`, there
exists `f` in `IsPengZhong` attaining
`‖taylorCoeffZero f 3 - μ * taylorCoeffZero f 2 ^ 2‖ = (1 / 4) * max 1 ‖μ‖`. -/
theorem exists_isPengZhong_norm_feketeSzego_eq (μ : ℂ) :
    ∃ f : ℂ → ℂ, IsPengZhong f ∧
      ‖taylorCoeffZero f 3 - μ * taylorCoeffZero f 2 ^ 2‖ = (1 / 4 : ℝ) * max 1 ‖μ‖ := by
  obtain ⟨f, hf, heq⟩ := exists_isPengZhong_norm_rootTransformDisc_feketeSzego_eq μ (le_refl 1)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun _ hz ↦ hf.dslope_ne_zero hz
  have hb2 := taylorCoeffZero_rootTransformDisc_add_one (le_refl 1) hf.isNormalizedAnalytic hne
  have hb3 :=
    taylorCoeffZero_rootTransformDisc_two_mul_add_one (le_refl 1) hf.isNormalizedAnalytic hne
  norm_num at hb2 hb3 heq
  rw [hb2, hb3] at heq
  exact ⟨f, hf, heq⟩

end FeketeSzego

/-! ### Inverse Taylor coefficients up to fourth order and sharp `5 / 8` bound -/

section InverseCoefficients

/-- Second inverse Taylor coefficient bound on $\Omega$: for every `f` in `IsPengZhong`,
`‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 1 / 2`. -/
theorem IsPengZhong.norm_invFunOn_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsPengZhong f) :
    ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 1 / 2 := by
  obtain ⟨_, hψ_bdd, ha2, _, _⟩ := pengZhongMultiplier_spec hf
  rw [IsNormalizedAnalytic.localInverse_taylorCoeffZero_two hf.isNormalizedAnalytic
    hf.isSchlicht.isLocalInverseAtZero_invFunOn, norm_neg, ha2, norm_div, Complex.norm_ofNat]
  linarith [norm_eval_zero_le_one_of_norm_le_one_ball hψ_bdd]

/-- Third inverse Taylor coefficient bound on $\Omega$: for every `f` in `IsPengZhong`,
`‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 1 / 2`. -/
theorem IsPengZhong.norm_invFunOn_taylorCoeffZero_three_le {f : ℂ → ℂ} (hf : IsPengZhong f) :
    ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 1 / 2 := by
  rw [IsNormalizedAnalytic.localInverse_taylorCoeffZero_three hf.isNormalizedAnalytic
    hf.isSchlicht.isLocalInverseAtZero_invFunOn,
    show 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 =
      -(taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2) by ring, norm_neg]
  have hfs := hf.norm_feketeSzego_le 2
  norm_num at hfs
  exact hfs

/-- Triangle-inequality upper bound on the fourth inverse Taylor coefficient over $\Omega$: for
every `f` in `IsPengZhong`,
`‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 19 / 24`. -/
theorem IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_nineteen_div_twenty_four {f : ℂ → ℂ}
    (hf : IsPengZhong f) :
    ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 19 / 24 := by
  obtain ⟨hψ_diff, hψ_bdd, ha2, _, ha4⟩ := pengZhongMultiplier_spec hf
  have ha2_le : ‖taylorCoeffZero f 2‖ ≤ 1 / 2 := by
    rw [ha2, norm_div, Complex.norm_ofNat]
    linarith [norm_eval_zero_le_one_of_norm_le_one_ball hψ_bdd]
  have ha4_le : ‖taylorCoeffZero f 4‖ ≤ 1 / 6 := by
    rw [ha4, norm_div, Complex.norm_ofNat]
    linarith [carlson_norm_taylorCoeffZero_two_le_one_sub_sq hψ_diff hψ_bdd,
      sq_nonneg ‖(2 : ℂ) * deriv (dslope f 0) 0‖]
  have hfs1 : ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 4 := by
    simpa using hf.norm_feketeSzego_le 1
  rw [IsNormalizedAnalytic.localInverse_taylorCoeffZero_four hf.isNormalizedAnalytic
    hf.isSchlicht.isLocalInverseAtZero_invFunOn,
    show -(5 * taylorCoeffZero f 2 ^ 3 -
        5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 + taylorCoeffZero f 4) =
      5 * taylorCoeffZero f 2 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) -
        taylorCoeffZero f 4 by ring]
  calc ‖5 * taylorCoeffZero f 2 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) -
          taylorCoeffZero f 4‖
      ≤ ‖5 * taylorCoeffZero f 2 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2)‖ +
          ‖taylorCoeffZero f 4‖ := norm_sub_le _ _
    _ = 5 * ‖taylorCoeffZero f 2‖ * ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ +
          ‖taylorCoeffZero f 4‖ := by rw [norm_mul, norm_mul, Complex.norm_ofNat]
    _ ≤ 19 / 24 := by
        nlinarith [norm_nonneg (taylorCoeffZero f 2),
          norm_nonneg (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2)]

/-- **Exact sharp fourth inverse Taylor coefficient bound on $\Omega$.** For every `f` in
`IsPengZhong`, `‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 5 / 8`. -/
theorem IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_five_eighths {f : ℂ → ℂ}
    (hf : IsPengZhong f) :
    ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 5 / 8 := by
  obtain ⟨hψ_diff, hψ_bdd, ha2, ha3, ha4⟩ := pengZhongMultiplier_spec hf
  let ψ : ℂ → ℂ := fun z ↦ 2 * deriv (dslope f 0) z
  let x : ℝ := ‖ψ 0‖
  let y : ℝ := ‖deriv ψ 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := norm_eval_zero_le_one_of_norm_le_one_ball hψ_bdd
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy_le : y ≤ 1 - x ^ 2 := schwarzPick_norm_deriv_zero_le_one_sub_sq hψ_diff hψ_bdd
  have hcarlson : (1 + x) * ‖taylorCoeffZero ψ 2‖ ≤ (1 - x ^ 2) * (1 + x) - y ^ 2 :=
    carlson_norm_taylorCoeffZero_two_le hψ_diff hψ_bdd
  have hb4_eq : taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4 =
      (5 / 8 : ℂ) * ψ 0 * (deriv ψ 0 - ψ 0 ^ 2) - (1 / 6 : ℂ) * taylorCoeffZero ψ 2 := by
    rw [IsNormalizedAnalytic.localInverse_taylorCoeffZero_four hf.isNormalizedAnalytic
      hf.isSchlicht.isLocalInverseAtZero_invFunOn, ha2, ha3, ha4]
    dsimp only [ψ]
    ring
  have hb4_tri : ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤
      (5 / 8 : ℝ) * x * (x ^ 2 + y) + ‖taylorCoeffZero ψ 2‖ / 6 := by
    rw [hb4_eq]
    have hdiff_le : ‖deriv ψ 0 - ψ 0 ^ 2‖ ≤ x ^ 2 + y := by
      calc ‖deriv ψ 0 - ψ 0 ^ 2‖
          ≤ ‖deriv ψ 0‖ + ‖ψ 0 ^ 2‖ := norm_sub_le _ _
        _ = y + x ^ 2 := by rw [norm_pow]
        _ = x ^ 2 + y := add_comm _ _
    have h58 : ‖(5 / 8 : ℂ)‖ = 5 / 8 := by norm_num
    have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    calc ‖(5 / 8 : ℂ) * ψ 0 * (deriv ψ 0 - ψ 0 ^ 2) - (1 / 6 : ℂ) * taylorCoeffZero ψ 2‖
        ≤ ‖(5 / 8 : ℂ) * ψ 0 * (deriv ψ 0 - ψ 0 ^ 2)‖ + ‖(1 / 6 : ℂ) * taylorCoeffZero ψ 2‖ :=
          norm_sub_le _ _
      _ = (5 / 8 : ℝ) * x * ‖deriv ψ 0 - ψ 0 ^ 2‖ + ‖taylorCoeffZero ψ 2‖ / 6 := by
          rw [norm_mul ((5 / 8 : ℂ) * ψ 0), norm_mul (5 / 8 : ℂ), norm_mul (1 / 6 : ℂ), h58, h16]
          ring
      _ ≤ (5 / 8 : ℝ) * x * (x ^ 2 + y) + ‖taylorCoeffZero ψ 2‖ / 6 := by
          nlinarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hmul_le : (1 + x) * ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤
      (1 + x) * (5 / 8 : ℝ) * x * (x ^ 2 + y) + ((1 - x ^ 2) * (1 + x) - y ^ 2) / 6 := by
    have hstep := mul_le_mul_of_nonneg_left hb4_tri h1x_pos.le
    linarith
  suffices hQ : (1 + x) * (5 / 8 : ℝ) * x * (x ^ 2 + y) +
      ((1 - x ^ 2) * (1 + x) - y ^ 2) / 6 ≤ (1 + x) * (5 / 8 : ℝ) by
    exact le_of_mul_le_mul_left (hmul_le.trans hQ) h1x_pos
  rcases le_total x (8 / 23 : ℝ) with hx_lo | hx_hi
  · have hx_half : x ≤ 1 / 2 := by linarith
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
    have hrem : 0 ≤ (1 + x) * (176 - 161 * x ^ 2 - 465 * x ^ 3) :=
      mul_nonneg h1x_pos.le (by linarith)
    have hsq : 0 ≤ (8 * y - 15 * x * (1 + x)) ^ 2 := sq_nonneg _
    have hid : 384 * ((1 + x) * (5 / 8 : ℝ) -
          ((1 + x) * (5 / 8 : ℝ) * x * (x ^ 2 + y) + ((1 - x ^ 2) * (1 + x) - y ^ 2) / 6)) =
        (8 * y - 15 * x * (1 + x)) ^ 2 + (1 + x) * (176 - 161 * x ^ 2 - 465 * x ^ 3) := by
      ring
    linarith
  · have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have ht1 : 0 ≤ (1 + x) * (1 - x) * (15 - 4 * x - 4 * x ^ 2) :=
      mul_nonneg (mul_nonneg h1x_pos.le (by linarith)) (by linarith)
    have ht2 : 0 ≤ (1 - x ^ 2 - y) * ((1 + x) * (23 * x - 8) + 4 * (1 - x ^ 2 - y)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg h1x_pos.le (by linarith)) (by linarith))
    have hid : 24 * ((1 + x) * (5 / 8 : ℝ) -
          ((1 + x) * (5 / 8 : ℝ) * x * (x ^ 2 + y) + ((1 - x ^ 2) * (1 + x) - y ^ 2) / 6)) =
        (1 + x) * (1 - x) * (15 - 4 * x - 4 * x ^ 2) +
          (1 - x ^ 2 - y) * ((1 + x) * (23 * x - 8) + 4 * (1 - x ^ 2 - y)) := by
      ring
    linarith

/-- Simultaneous attainment of the sharp inverse coefficient bounds `1 / 2`, `1 / 2`, and `5 / 8`
by `pengZhongExtremal 2`. -/
theorem norm_invFunOn_taylorCoeffZero_pengZhongExtremal_two :
    ‖taylorCoeffZero (Function.invFunOn (pengZhongExtremal 2) (Metric.ball 0 1)) 2‖ = 1 / 2 ∧
      ‖taylorCoeffZero (Function.invFunOn (pengZhongExtremal 2) (Metric.ball 0 1)) 3‖ = 1 / 2 ∧
      ‖taylorCoeffZero (Function.invFunOn (pengZhongExtremal 2) (Metric.ball 0 1)) 4‖ = 5 / 8 := by
  have hf2 : IsPengZhong (pengZhongExtremal 2) := isPengZhong_pengZhongExtremal (by decide)
  have hinv := hf2.isSchlicht.isLocalInverseAtZero_invFunOn
  rw [IsNormalizedAnalytic.localInverse_taylorCoeffZero_two hf2.isNormalizedAnalytic hinv,
    IsNormalizedAnalytic.localInverse_taylorCoeffZero_three hf2.isNormalizedAnalytic hinv,
    IsNormalizedAnalytic.localInverse_taylorCoeffZero_four hf2.isNormalizedAnalytic hinv,
    taylorCoeffZero_pengZhongExtremal (by decide) 2,
    taylorCoeffZero_pengZhongExtremal (by decide) 3,
    taylorCoeffZero_pengZhongExtremal (by decide) 4]
  norm_num

/-- Non-attainability of the constant `19 / 24` for the fourth inverse Taylor coefficient on
`IsPengZhong`. -/
theorem not_exists_isPengZhong_norm_invFunOn_taylorCoeffZero_four_eq :
    ¬ ∃ f : ℂ → ℂ, IsPengZhong f ∧
      ‖taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ = 19 / 24 := by
  rintro ⟨f, hf, heq⟩
  linarith [hf.norm_invFunOn_taylorCoeffZero_four_le_five_eighths]

end InverseCoefficients

/-! ### Symmetric Toeplitz determinants on $\Omega$: sharp bounds and non-attainability -/

section SymmetricToeplitzDeterminants

private lemma taylorCoeffZero_mul_deriv_sub {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {m : ℕ}
    (hm : 2 ≤ m) :
    taylorCoeffZero (fun z ↦ z * deriv f z - f z) m =
      ((m : ℂ) - 1) * taylorCoeffZero f m := by
  have heq : Set.EqOn (fun z ↦ z * deriv f z - f z)
      (fun z ↦ z * (z * deriv (dslope f 0) z)) (Metric.ball 0 1) := fun z hz ↦ by
    dsimp only
    rw [← mul_sq_deriv_dslope_eq hf hz]
    ring
  have hd : DifferentiableOn ℂ (deriv (dslope f 0)) (Metric.ball 0 1) :=
    hf.differentiableOn_dslope.deriv isOpen_ball
  have h1 : DifferentiableOn ℂ (fun z ↦ z * deriv (dslope f 0) z) (Metric.ball 0 1) :=
    differentiableOn_id.mul hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  rw [taylorCoeffZero_congr_nhds (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds
    (mem_ball_self one_pos))) (k + 2),
    taylorCoeffZero_mul_id_of_diff h1 (k + 1), taylorCoeffZero_mul_id_of_diff hd k,
    taylorCoeffZero_deriv_dslope hf k]
  push_cast
  ring

/-- **Exact sharp $2 \times 2$ symmetric Toeplitz determinant bound on $\Omega$.** For every `f`
in `IsPengZhong` and integer `2 ≤ n`,
`‖taylorSymmToeplitzDet f 2 n‖ ≤ 1 / (4 * ((n : ℝ) - 1) ^ 2)`. -/
theorem IsPengZhong.norm_taylorSymmToeplitzDet_two_le_sharp {f : ℂ → ℂ} (hf : IsPengZhong f)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorSymmToeplitzDet f 2 n‖ ≤ 1 / (4 * ((n : ℝ) - 1) ^ 2) := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z - f z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiableOn_id.mul (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)).sub
      hf.isNormalizedAnalytic.differentiableOn
  have hg_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 / 2 :=
    fun z hz ↦ (hf.norm_mul_deriv_sub_lt hz).le
  have hparseval := parseval_sum_norm_taylorCoeffZero_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hg_diff hg_bdd ({n, n + 1} : Finset ℕ)
  rw [Finset.sum_pair (by omega : n ≠ n + 1),
    taylorCoeffZero_mul_deriv_sub hf.isNormalizedAnalytic hn,
    taylorCoeffZero_mul_deriv_sub hf.isNormalizedAnalytic (by omega : 2 ≤ n + 1)] at hparseval
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnorm_n1 : ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 := by
    rw [show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hn1_pos.le]
  have hnorm_n : ‖((n + 1 : ℕ) : ℂ) - 1‖ = (n : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Complex.norm_natCast]
  rw [norm_mul, norm_mul, hnorm_n1, hnorm_n, mul_pow, mul_pow] at hparseval
  have hsq_le : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsum_le : ((n : ℝ) - 1) ^ 2 *
      (‖taylorCoeffZero f n‖ ^ 2 + ‖taylorCoeffZero f (n + 1)‖ ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ‖taylorCoeffZero f (n + 1)‖]
  have htri : ‖taylorSymmToeplitzDet f 2 n‖ ≤
      ‖taylorCoeffZero f n‖ ^ 2 + ‖taylorCoeffZero f (n + 1)‖ ^ 2 := by
    rw [taylorSymmToeplitzDet_two]
    calc ‖taylorCoeffZero f n ^ 2 - taylorCoeffZero f (n + 1) ^ 2‖
        ≤ ‖taylorCoeffZero f n ^ 2‖ + ‖taylorCoeffZero f (n + 1) ^ 2‖ := norm_sub_le _ _
      _ = ‖taylorCoeffZero f n‖ ^ 2 + ‖taylorCoeffZero f (n + 1)‖ ^ 2 := by
          rw [norm_pow, norm_pow]
  rw [le_div_iff₀ (by positivity : 0 < 4 * ((n : ℝ) - 1) ^ 2)]
  nlinarith

/-- **Exact sharp bound on $|T_3(1)|$ over $\Omega$.** For every `f` in `IsPengZhong`,
`‖taylorSymmToeplitzDet f 3 1‖ ≤ 3 / 2`. -/
theorem IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_sharp {f : ℂ → ℂ} (hf : IsPengZhong f) :
    ‖taylorSymmToeplitzDet f 3 1‖ ≤ 3 / 2 := by
  obtain ⟨hψ_diff, hψ_bdd, ha2, ha3, _⟩ := pengZhongMultiplier_spec hf
  let ψ : ℂ → ℂ := fun z ↦ 2 * deriv (dslope f 0) z
  let r : ℝ := ‖ψ 0‖
  let y : ℝ := ‖taylorCoeffZero f 3‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := norm_eval_zero_le_one_of_norm_le_one_ball hψ_bdd
  have ha2_norm : ‖taylorCoeffZero f 2‖ = r / 2 := by
    rw [ha2, norm_div, Complex.norm_ofNat]
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy_le : y ≤ (1 - r ^ 2) / 4 := by
    dsimp only [y]
    rw [ha3, norm_div, Complex.norm_ofNat]
    have hsp := schwarzPick_norm_deriv_zero_le_one_sub_sq hψ_diff hψ_bdd
    linarith
  rw [IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one hf.isNormalizedAnalytic]
  have htri : ‖1 - 2 * taylorCoeffZero f 2 ^ 2 +
        2 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ^ 2‖ ≤
      1 + 2 * (r / 2) ^ 2 + 2 * y * (r / 2) ^ 2 + y ^ 2 := by
    have ht1 := norm_sub_le
      (1 - 2 * taylorCoeffZero f 2 ^ 2 + 2 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2)
      (taylorCoeffZero f 3 ^ 2)
    have ht2 := norm_add_le (1 - 2 * taylorCoeffZero f 2 ^ 2)
      (2 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2)
    have ht3 := norm_sub_le (1 : ℂ) (2 * taylorCoeffZero f 2 ^ 2)
    rw [norm_one, norm_mul, Complex.norm_ofNat, norm_pow, ha2_norm] at ht3
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, ha2_norm] at ht2
    rw [norm_pow] at ht1
    linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hmono : 1 + 2 * (r / 2) ^ 2 + 2 * y * (r / 2) ^ 2 + y ^ 2 ≤
      1 + 2 * (r / 2) ^ 2 + 2 * ((1 - r ^ 2) / 4) * (r / 2) ^ 2 + ((1 - r ^ 2) / 4) ^ 2 := by
    nlinarith [sq_nonneg r]
  have hid : (3 / 2 : ℝ) -
      (1 + 2 * (r / 2) ^ 2 + 2 * ((1 - r ^ 2) / 4) * (r / 2) ^ 2 + ((1 - r ^ 2) / 4) ^ 2) =
      (1 - r ^ 2) * (7 - r ^ 2) / 16 := by ring
  have hrem : 0 ≤ (1 - r ^ 2) * (7 - r ^ 2) / 16 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  linarith

/-- **Exact sharp bound on $|T_3(2)|$ over $\Omega$.** For every `f` in `IsPengZhong`,
`‖taylorSymmToeplitzDet f 3 2‖ ≤ 1 / 8`. -/
theorem IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_sharp {f : ℂ → ℂ} (hf : IsPengZhong f) :
    ‖taylorSymmToeplitzDet f 3 2‖ ≤ 1 / 8 := by
  obtain ⟨hψ_diff, hψ_bdd, ha2, ha3, ha4⟩ := pengZhongMultiplier_spec hf
  let ψ : ℂ → ℂ := fun z ↦ 2 * deriv (dslope f 0) z
  let r : ℝ := ‖ψ 0‖
  let u : ℝ := ‖taylorCoeffZero f 2‖
  let v : ℝ := ‖taylorCoeffZero f 3‖
  let w : ℝ := ‖taylorCoeffZero f 4‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := norm_eval_zero_le_one_of_norm_le_one_ball hψ_bdd
  have hu_eq : u = r / 2 := by
    dsimp only [u]
    rw [ha2, norm_div, Complex.norm_ofNat]
  have hv0 : 0 ≤ v := norm_nonneg _
  have hw0 : 0 ≤ w := norm_nonneg _
  have hv_le : v ≤ (1 - r ^ 2) / 4 := by
    dsimp only [v]
    rw [ha3, norm_div, Complex.norm_ofNat]
    linarith [schwarzPick_norm_deriv_zero_le_one_sub_sq hψ_diff hψ_bdd]
  have hw_le : w ≤ (1 - r ^ 2) / 6 := by
    dsimp only [w]
    rw [ha4, norm_div, Complex.norm_ofNat]
    linarith [carlson_norm_taylorCoeffZero_two_le_one_sub_sq hψ_diff hψ_bdd]
  rw [taylorSymmToeplitzDet_three, norm_mul]
  have hf1_le : ‖taylorCoeffZero f 2 - taylorCoeffZero f 4‖ ≤ u + w := norm_sub_le _ _
  have hf2_le : ‖taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
        taylorCoeffZero f 2 * taylorCoeffZero f 4‖ ≤ u ^ 2 + 2 * v ^ 2 + u * w := by
    have ht1 := norm_add_le (taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2)
      (taylorCoeffZero f 2 * taylorCoeffZero f 4)
    have ht2 := norm_sub_le (taylorCoeffZero f 2 ^ 2) (2 * taylorCoeffZero f 3 ^ 2)
    rw [norm_pow, norm_mul, Complex.norm_ofNat, norm_pow] at ht2
    rw [norm_mul] at ht1
    linarith
  have hprod1 : ‖taylorCoeffZero f 2 - taylorCoeffZero f 4‖ *
      ‖taylorCoeffZero f 2 ^ 2 - 2 * taylorCoeffZero f 3 ^ 2 +
        taylorCoeffZero f 2 * taylorCoeffZero f 4‖ ≤
      (u + w) * (u ^ 2 + 2 * v ^ 2 + u * w) :=
    mul_le_mul hf1_le hf2_le (norm_nonneg _) (by positivity)
  have hu0 : 0 ≤ u := norm_nonneg _
  have hprod2 : (u + w) * (u ^ 2 + 2 * v ^ 2 + u * w) ≤
      (r / 2 + (1 - r ^ 2) / 6) *
        ((r / 2) ^ 2 + 2 * ((1 - r ^ 2) / 4) ^ 2 + (r / 2) * ((1 - r ^ 2) / 6)) := by
    have hv_sq : v ^ 2 ≤ ((1 - r ^ 2) / 4) ^ 2 := sq_le_sq' (by linarith) hv_le
    rw [hu_eq] at hu0 ⊢
    exact mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
  have hid : (1 / 8 : ℝ) - (r / 2 + (1 - r ^ 2) / 6) *
        ((r / 2) ^ 2 + 2 * ((1 - r ^ 2) / 4) ^ 2 + (r / 2) * ((1 - r ^ 2) / 6)) =
      (1 - r) * (15 + 4 * r + r ^ 2 + 5 * r ^ 3 + r ^ 4 * (8 - 3 * r)) / 144 := by ring
  have hrem : 0 ≤ (1 - r) * (15 + 4 * r + r ^ 2 + 5 * r ^ 3 + r ^ 4 * (8 - 3 * r)) / 144 := by
    refine div_nonneg (mul_nonneg (by linarith) ?_) (by norm_num)
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
  linarith

/-- Valid (non-sharp) upper bound on $|T_2(n)|$ stated in the source paper for `f` in
`IsPengZhong` and `2 ≤ n`:
`‖taylorSymmToeplitzDet f 2 n‖ ≤ 1 / (4 * ((n : ℝ) - 1) ^ 2) + 1 / (4 * (n : ℝ) ^ 2)`. -/
theorem IsPengZhong.norm_taylorSymmToeplitzDet_two_le_paper {f : ℂ → ℂ} (hf : IsPengZhong f)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorSymmToeplitzDet f 2 n‖ ≤
      1 / (4 * ((n : ℝ) - 1) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) := by
  have hsharp := hf.norm_taylorSymmToeplitzDet_two_le_sharp hn
  have hnn : 0 ≤ 1 / (4 * (n : ℝ) ^ 2) := by positivity
  linarith

/-- Valid (non-sharp) upper bound `‖taylorSymmToeplitzDet f 3 1‖ ≤ 13 / 8` stated in the source
paper for `f` in `IsPengZhong`. -/
theorem IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_paper {f : ℂ → ℂ} (hf : IsPengZhong f) :
    ‖taylorSymmToeplitzDet f 3 1‖ ≤ 13 / 8 :=
  (hf.norm_taylorSymmToeplitzDet_three_one_le_sharp).trans (by norm_num)

/-- Valid (non-sharp) upper bound `‖taylorSymmToeplitzDet f 3 2‖ ≤ 329 / 549` stated in the source
paper for `f` in `IsPengZhong`. -/
theorem IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_paper {f : ℂ → ℂ} (hf : IsPengZhong f) :
    ‖taylorSymmToeplitzDet f 3 2‖ ≤ 329 / 549 :=
  (hf.norm_taylorSymmToeplitzDet_three_two_le_sharp).trans (by norm_num)

/-- Attainment of the exact sharp bound `1 / (4 * (n - 1) ^ 2)` for `|T_2(n)|` by
`pengZhongExtremal n` (`2 ≤ n`). -/
theorem norm_taylorSymmToeplitzDet_two_pengZhongExtremal {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorSymmToeplitzDet (pengZhongExtremal n) 2 n‖ = 1 / (4 * ((n : ℝ) - 1) ^ 2) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnorm_n1 : ‖(n : ℂ) - 1‖ = (n : ℝ) - 1 := by
    rw [show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hn1_pos.le]
  rw [taylorSymmToeplitzDet_two, taylorCoeffZero_pengZhongExtremal hn n,
    taylorCoeffZero_pengZhongExtremal hn (n + 1),
    ite_eq_right (by omega : n ≠ 1), ite_eq_left rfl,
    ite_eq_right (by omega : n + 1 ≠ 1), ite_eq_right (by omega : n + 1 ≠ n),
    zero_pow (by decide), sub_zero, norm_pow, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
    hnorm_n1]
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  field_simp [hn1_ne]
  ring

/-- `quadMonomial (I / 2)` belongs to `IsPengZhong` and attains the exact sharp
upper bound `‖taylorSymmToeplitzDet (quadMonomial (I / 2)) 3 1‖ = 3 / 2`. -/
theorem isPengZhong_and_norm_taylorSymmToeplitzDet_three_one_quadMonomial :
    IsPengZhong (quadMonomial (I / 2)) ∧
      ‖taylorSymmToeplitzDet (quadMonomial (I / 2)) 3 1‖ = 3 / 2 := by
  have hd : ∀ z : ℂ,
      HasDerivAt (quadMonomial (I / 2)) (1 + (I / 2) * ((2 : ℕ) * z ^ (2 - 1))) z := fun z ↦ by
    rw [quadMonomial_def]
    exact (hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul (I / 2))
  have hf : IsPengZhong (quadMonomial (I / 2)) := by
    refine isPengZhong_iff.mpr ⟨isNormalizedAnalytic_quadMonomial (I / 2), fun z hz ↦ ?_⟩
    rw [(hd z).deriv, quadMonomial_apply,
      show z * (1 + I / 2 * ((2 : ℕ) * z ^ (2 - 1))) - (z + I / 2 * z ^ 2) =
        (I / 2) * z ^ 2 by norm_num; ring,
      norm_mul, norm_div, norm_I, Complex.norm_ofNat, norm_pow]
    have hpow : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
    linarith
  refine ⟨hf, ?_⟩
  rw [IsNormalizedAnalytic.taylorSymmToeplitzDet_three_one hf.isNormalizedAnalytic,
    taylorCoeffZero_quadMonomial (I / 2) 2, taylorCoeffZero_quadMonomial (I / 2) 3]
  norm_num [div_pow, I_sq]

/-- Attainment of the exact sharp bound `1 / 8` for `|T_3(2)|` by `pengZhongExtremal 2`. -/
theorem norm_taylorSymmToeplitzDet_three_two_pengZhongExtremal_two :
    ‖taylorSymmToeplitzDet (pengZhongExtremal 2) 3 2‖ = 1 / 8 := by
  rw [taylorSymmToeplitzDet_three, taylorCoeffZero_pengZhongExtremal (by decide) 2,
    taylorCoeffZero_pengZhongExtremal (by decide) 3,
    taylorCoeffZero_pengZhongExtremal (by decide) 4]
  norm_num

/-- Non-attainability of the paper's stated constant `1 / (4 * (n - 1) ^ 2) + 1 / (4 * n ^ 2)` for
`|T_2(n)|` (`2 ≤ n`) on `IsPengZhong`. -/
theorem not_exists_isPengZhong_norm_taylorSymmToeplitzDet_two_eq_paper {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : ℂ → ℂ, IsPengZhong f ∧
      ‖taylorSymmToeplitzDet f 2 n‖ =
        1 / (4 * ((n : ℝ) - 1) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) := by
  rintro ⟨f, hf, heq⟩
  have hsharp := hf.norm_taylorSymmToeplitzDet_two_le_sharp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < 1 / (4 * (n : ℝ) ^ 2) := by positivity
  linarith

/-- Non-attainability of the paper's stated constant `13 / 8` for `|T_3(1)|` on
`IsPengZhong`. -/
theorem not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_one_eq_paper :
    ¬ ∃ f : ℂ → ℂ, IsPengZhong f ∧ ‖taylorSymmToeplitzDet f 3 1‖ = 13 / 8 := by
  rintro ⟨f, hf, heq⟩
  linarith [hf.norm_taylorSymmToeplitzDet_three_one_le_sharp]

/-- Non-attainability of the paper's stated constant `329 / 549` for `|T_3(2)|` on
`IsPengZhong`. -/
theorem not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_two_eq_paper :
    ¬ ∃ f : ℂ → ℂ, IsPengZhong f ∧ ‖taylorSymmToeplitzDet f 3 2‖ = 329 / 549 := by
  rintro ⟨f, hf, heq⟩
  linarith [hf.norm_taylorSymmToeplitzDet_three_two_le_sharp]

end SymmetricToeplitzDeterminants

end Papers.arxiv_1901_02408
