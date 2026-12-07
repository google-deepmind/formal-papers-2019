# Formalization of `arXiv:1909.06776v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Zajkowski, *Concentration of norms of random vectors with independent $p$-sub-exponential coordinates* (`arXiv:1909.06776v4`, published in *Archiv der Mathematik*, 27 November 2025).

## Formalization Notes

Four statement discrepancies or omitted side conditions in `New-Concentration-3.tex` (`arXiv:1909.06776v4`) are documented below with Lean counterexamples and amended statements.

---

### Note 1 — Unqualified Lipschitz Concentration Display

1. **Source location**: `New-Concentration-3.tex:216-222` (`arXiv:1909.06776v4`, Section 1, unnumbered Lipschitz concentration display).
2. **Counterexample**: The source states that for every Lipschitz functional $f : (\mathbb{R}^n, |\cdot|_p) \to \mathbb{R}$,
   $$\bigl\|f(X) - \|f\|_{\mathrm{Lip}} \||X|_p\|_{L^p}\bigr\|_{\psi_p} \le \|f\|_{\mathrm{Lip}} \bigl\||X|_p - \||X|_p\|_{L^p}\bigr\|_{\psi_p}.$$
   For every $p \ge 1$, take $n = 1$, symmetric Rademacher $X_1 \sim \mathrm{Rad}$ ($\mathbb{P}(X_1 = 1) = \mathbb{P}(X_1 = -1) = 1/2$), and $f(x) = -x_1$. Then $f(0) = 0$, $f$ is $1$-Lipschitz with $\|f\|_{\mathrm{Lip}} = 1$, and $|X|_p = 1$ almost surely, so $\||X|_p\|_{L^p} = 1$ and the right-hand side equals $0$. Meanwhile $f(X) - \|f\|_{\mathrm{Lip}}\||X|_p\|_{L^p} = -X_1 - 1$ equals $-2 \neq 0$ with probability $1/2$, so its $\psi_p$-norm is strictly positive. (Even for radial maps $f(x) = -|x|_p$, concentration occurs around $g(\||X|_p\|_{L^p}) = -\||X|_p\|_{L^p}$ rather than $+\|f\|_{\mathrm{Lip}}\||X|_p\|_{L^p}$.)
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_1909_06776.not_lpLipNorm_concentration_claim` in `Papers/arxiv_1909_06776/Concentration.lean` (quantified over all `p ≥ 1`).
4. **Amended theorems**:
   - `Papers.arxiv_1909_06776.psiOrliczNorm_comp_vecLpNorm_sub_le` (for `p > 0` and any `L`-Lipschitz scalar function `g : ℝ → ℝ`, `L ≥ 0`, centered at `g(‖|X|_p‖_{L^p})`).
   - `Papers.arxiv_1909_06776.psiOrliczNorm_radial_sub_le` (for `p ≥ 1` and any radial function `f x = g ‖x‖` on `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)` with bounded difference quotients, centered at `g(‖|X|_p‖_{L^p})`).

---

### Note 2 — Exact Value of $\tau_{\varphi_1}(X - 1)$ for $X \sim \mathrm{Exp}(1)$

1. **Source location**: `New-Concentration-3.tex:321-349` (`arXiv:1909.06776v4`, Section 2, Example 2.5).
2. **Note**: Example 2.5 sets $C_{X-1}''(1/K) = K^2$ in the Taylor remainder upper bound and concludes $\tau_{\varphi_1}(X - 1) = 2$. While $K = 2$ solves $(1 - 1/K)^{-2} = K^2$, that equation identifies a sufficient upper bound for the Taylor remainder rather than the infimum $\tau_{\varphi_1}(X - 1) = \inf\{K > 0 : \ln \mathbb{E}e^{t(X-1)} \le \varphi_\infty(Kt)\}$. Analyzing $g(t) = \frac{9}{8}t^2 + t + \ln(1 - t)$ on $[-2/3, 2/3]$ proves $-t - \ln(1 - t) \le \frac{1}{2}(\frac{3}{2}t)^2$ for all $|t| \le 2/3$, whence $\tau_{\varphi_1}(X - 1) \le 3/2 < 2$ (while $\mathrm{Var}(X) = 1$ yields $\tau_{\varphi_1}(X - 1) \ge 1$).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_1909_06776.tauPhiOneNorm_sub_one_expMeasure_one_ne_two` in `Papers/arxiv_1909_06776/TauBounds.lean`.
4. **Amended theorems**: `Papers.arxiv_1909_06776.memTauPhiOne_sub_one_expMeasure_one` and `Papers.arxiv_1909_06776.tauPhiOneNorm_sub_one_expMeasure_one_bounds` (`1 ≤ τ_{φ_1}(X - 1) ≤ 3 / 2`) in `Papers/arxiv_1909_06776/TauBounds.lean`.

---

### Note 3 — Exact Value of $\tau_{\varphi_1}(\sum_{i=1}^n X_i - n)$ for Independent $X_i \sim \mathrm{Exp}(1)$

1. **Source location**: `New-Concentration-3.tex:394-405` (`arXiv:1909.06776v4`, Section 2, Example 2.8).
2. **Note**: Using the same Taylor-remainder equation as in Example 2.5, Example 2.8 concludes $\tau_{\varphi_1}(\sum_{i=1}^n X_i - n) = \sqrt{n} + 1$. For every $n \ge 1$, testing $K = \sqrt{n} + 3/4$ gives $K(K - 1) - n = \frac{1}{2}\sqrt{n} - \frac{3}{16} > 0$, hence $n / (1 - t) \le K^2$ on $[0, 1/K]$. Combining this with $-t - \ln(1 - t) \le \frac{t^2}{2(1-t)}$ on $[0, 1)$ and $\le \frac{t^2}{2}$ on $(-\infty, 0]$ proves $\tau_{\varphi_1}(\sum_{i=1}^n X_i - n) \le \sqrt{n} + 3/4 < \sqrt{n} + 1$, while variance $n$ gives the lower bound $\sqrt{n}$ (confirming the intended $\Theta(\sqrt{n})$ asymptotic order; at $n = 0$ the empty sum also has norm $0 \neq 1$).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_1909_06776.tauPhiOneNorm_sum_sub_one_expMeasure_one_ne` (for every `n : ℕ`) in `Papers/arxiv_1909_06776/TauBounds.lean`.
4. **Amended theorems**: `Papers.arxiv_1909_06776.tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds` (for `hn : 0 < n`, proving `√n ≤ τ_{φ_1}(∑ X_i - n) ≤ √n + 3 / 4`) and `Papers.arxiv_1909_06776.exists_pi_expMeasure_one_sum_sub_bounds` in `Papers/arxiv_1909_06776/TauBounds.lean`.

---

### Note 4 — Omitted $t \ge 0$ Condition in Proposition 2.9

1. **Source location**: `New-Concentration-3.tex:467-530` (`arXiv:1909.06776v4`, Section 2, Proposition 2.9 and Remark 2.11).
2. **Note**: Unlike the other tail inequalities in the paper, Proposition 2.9 (and Remark 2.11) does not explicitly state $t \ge 0$ (and implicitly assumes $n \ge 1$ for the $1/n$ average). Because $\varphi_1$ is explicitly defined as an even function on all of $\mathbb{R}$ ($\varphi_1(x) = |x| - 1/2$ for $|x| > 1$, so $\varphi_1(-2) = 3/2 > 0$), while the left-hand side measures $|\frac{1}{n}\sum (X_i - \mathbb{E}X_i)| \ge t$, any universal constant $C_1 > 0$ fails at $n = 1$, $X_1 \sim \mathrm{Rad}$ (`rademacherMeasure`, $K = \|X_1\|_{\psi_1} = (\ln 2)^{-1}$), and $t = -4 C_1 K < 0$: the left-hand probability is $1$, whereas the right-hand side is $2 \exp(-3/2) < 1$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_1909_06776.not_prop_bernstein_without_nonneg` (for every `C₁ > 0`) in `Papers/arxiv_1909_06776/TauBounds.lean`.
4. **Amended theorems**: `Papers.arxiv_1909_06776.measureReal_abs_mean_sub_ge_le_phiOne` and `Papers.arxiv_1909_06776.measureReal_abs_mean_sub_ge_le_min` in `Papers/arxiv_1909_06776/TauBounds.lean` (with explicit `hn : 0 < n` and `ht : 0 ≤ t`, using universal constant `C₁ = tauPhiOneConst = √2`).

## Source & Attribution

- **Title**: *Concentration of norms of random vectors with independent $p$-sub-exponential coordinates*
- **Author(s)**: Krzysztof Zajkowski
- **Source Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.06776 (`arXiv:1909.06776v4`); DOI: https://doi.org/10.1007/s00013-025-02199-7; *Archiv der Mathematik*, 27 November 2025
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization License**: Apache License 2.0 (see `LICENSE`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:1909.06776v4`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Standard Lean axioms only (`0 sorry`, `0` external axioms, `0` unproven conjectures)**: every declaration in `Papers.arxiv_1909_06776` (together with all underlying prerequisites in `PaperLib.Probability.Moments.OrliczPsiNorm`, `PaperLib.Probability.Moments.SubExponentialTau`, and `PaperLib.Probability.Concentration.SubWeibullBernstein`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace isolation**: all paper-specific definitions, lemmas, theorems, and witnesses live inside `namespace Papers.arxiv_1909_06776`.
- **Canonical shared carriers**:
  - Vector norms use `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)` (`vecLp`, `vecLpNorm`) and `lpLipNorm`.
  - Random-variable $L^p$ norms use `MeasureTheory.eLpNorm` (`lpNormRV`).
  - Orlicz norms `ProbabilityTheory.eOrliczPsiNorm` / `ProbabilityTheory.psiOrliczNorm` and `ProbabilityTheory.tauPhiOneNorm`, Huber conjugate `ProbabilityTheory.phiOne`, and probability distributions `expMeasure`, `weibullMeasure`, `gaussianReal`, `rademacherMeasure`, and `pNormalMeasure` build directly on `Mathlib`, `TauCeti`, and `PaperLib`.
- **Joint intended-domain non-vacuity**: verified both for Theorem 1.4 (`n = 4, p = 3`, independent standard $3$-normal product coordinates with positive $L^3$ and $\psi_3$ norms in `exists_joint_mthm_witness`) and for Proposition 1.3 in the $1 \le p < 2$ unequal-moment regime (`n = 2, p = 3/2` in `exists_joint_kwap_witness`).

## Module Index

| Module | Mathematical Content |
|:--- |:--- |
| [`Papers.arxiv_1909_06776.Basic`](Papers/arxiv_1909_06776/Basic.lean) | $p$-sub-exponential tail decay equivalence, Examples 1.1–1.2 (`Exp(1)`/Weibull/Gaussian), model $p$-normal distribution $\mathcal{N}_p(0,1)$, `vecLp`, `vecLpNorm`, `lpNormRV`, `maxPsiOrliczNorm` |
| [`Papers.arxiv_1909_06776.TauBounds`](Papers/arxiv_1909_06776/TauBounds.lean) | $\psi_p$ Chebyshev tail, Lemma 2.1 (`TFAE`), Remark 2.2, Lemma 2.3, Example 2.4, Equation (1), Lemma 2.6, Remark 2.7 / Equation (4), Equation (5), and Formalization Notes 2–4 (Example 2.5, Example 2.8, Proposition 2.9 & Remark 2.11) |
| [`Papers.arxiv_1909_06776.Concentration`](Papers/arxiv_1909_06776/Concentration.lean) | Equation (6), Proposition 1.3, `lpLipNorm` & Note 1, Lemmas 3.1 & 3.2, dimension-free Theorem 1.4, Example 3.3 ($\mathcal{N}_p(0,1)^n$), joint witnesses |

## Source Coverage (`New-Concentration-3.tex`, `arXiv:1909.06776v4`)

All Lean declarations below reside in `namespace Papers.arxiv_1909_06776`.

| Source item (`New-Concentration-3.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| `New-Concentration-3.tex:81-85` ($p$-sub-exponential tails) | `HasSubExpTailDecay`, `memOrliczPsi_iff_hasSubExpTailDecay` | Faithful |
| `New-Concentration-3.tex:86-97` (Example 1.1: `Exp(1)` & Weibull) | `measureReal_id_ge_expMeasure_one`, `hasSubExpTailDecay_id_expMeasure_one`, `map_mul_rpow_expMeasure_one`, `measureReal_ge_weibullMeasure`, `hasSubExpTailDecay_id_weibullMeasure`, `hasSubExpTailDecay_mul_rpow_expMeasure_one` | Faithful |
| `New-Concentration-3.tex:101-114` (Example 1.2: Gaussian power) | `hasSubExpTailDecay_id_gaussianReal`, `measureReal_mul_abs_rpow_gaussianReal_ge_le`, `hasSubExpTailDecay_mul_abs_rpow_gaussianReal` | Faithful |
| `New-Concentration-3.tex:116-135` (Model $p$-normal $\mathcal{N}_p(0,1)$ density & moments) | `pNormalPDFReal`, `pNormalMeasure`, `pNormalPDFReal_two_eq_gaussianPDFReal`, `pNormalMeasure_two_eq_gaussianReal`, `isProbabilityMeasure_pNormalMeasure`, `map_sign_mul_abs_rpow_gaussianReal_eq_pNormalMeasure`, `integral_id_pNormalMeasure`, `integral_abs_rpow_pNormalMeasure`, `hasSubExpTailDecay_id_pNormalMeasure` | Faithful |
| `New-Concentration-3.tex:161-165` ($\psi_p$ Chebyshev tail) | `measureReal_abs_ge_le_psiOrliczNorm` | Faithful |
| `New-Concentration-3.tex:167-178`, `191` ($p$-norm, $L^p$-norm, $K_p$) | `vecLp`, `vecLpNorm`, `lpNormRV`, `maxPsiOrliczNorm` | Faithful |
| `New-Concentration-3.tex:180-193`, `548-583` (Proposition 1.3 & Equation (6)) | `abs_rpow_inv_sub_rpow_le`, `psiOrliczNorm_vecLpNorm_sub_le`, `exists_psiOrliczNorm_vecLpNorm_sub_le`, `exists_joint_kwap_witness` | Faithful |
| `New-Concentration-3.tex:198-207`, `654-712` (Theorem 1.4) | `vecConcConst`, `psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`, `exists_psiOrliczNorm_vecLpNorm_sub_of_eq_integral_abs_rpow`, `exists_joint_mthm_witness` | Faithful |
| `New-Concentration-3.tex:216-222` (Section 1 Lipschitz concentration display) | `lpLipNorm`, `lpLipNorm_norm`, `not_lpLipNorm_concentration_claim`, `psiOrliczNorm_comp_vecLpNorm_sub_le`, `psiOrliczNorm_radial_sub_le` | Discrepancy documented & amended (Note 1) |
| `New-Concentration-3.tex:232-245` (Lemma 2.1, Remark 2.2) | `memOrliczPsi_charlem_tfae`, `psiOrliczNorm_le_rpow_three_mul_of_tail_bound` | Faithful |
| `New-Concentration-3.tex:267-278` (Lemma 2.3) | `memOrliczPsi_rpow_abs_and_norm` | Faithful |
| `New-Concentration-3.tex:280-292` (Example 2.4: exact $\psi_p$ norms) | `psiOrliczNorm_one_id_expMeasure_one`, `psiOrliczNorm_mul_rpow_expMeasure_one`, `psiOrliczNorm_id_weibullMeasure`, `psiOrliczNorm_one_sq_gaussianReal`, `psiOrliczNorm_two_id_gaussianReal`, `psiOrliczNorm_pNormalMeasure` | Faithful |
| `New-Concentration-3.tex:293-302` (Equation (1)) | `psiOrliczNorm_const_integral_le`, `psiOrliczNorm_sub_integral_le` | Faithful |
| `New-Concentration-3.tex:321-349` (Example 2.5) | `memTauPhiOne_sub_one_expMeasure_one`, `tauPhiOneNorm_sub_one_expMeasure_one_ne_two`, `tauPhiOneNorm_sub_one_expMeasure_one_bounds` | Discrepancy documented & amended (Note 2) |
| `New-Concentration-3.tex:351-392` (Lemma 2.6, Remark 2.7 & Equation (4)) | `tauPhiOneNorm_sum_sub_integral_sq_le`, `tauPhiOneNorm_vecLpNorm_one_sub_eq`, `tauPhiOneNorm_vecLpNorm_one_sub_le` | Faithful |
| `New-Concentration-3.tex:394-405` (Example 2.8) | `tauPhiOneNorm_sum_sub_one_expMeasure_one_ne`, `tauPhiOneNorm_sum_sub_one_expMeasure_one_bounds`, `exists_pi_expMeasure_one_sum_sub_bounds` | Discrepancy documented & amended (Note 3) |
| `New-Concentration-3.tex:443-453` (Equation (5)) | `psiOrliczNorm_vecLpNorm_one_sub_le`, `exists_psiOrliczNorm_vecLpNorm_one_sub_le` | Faithful |
| `New-Concentration-3.tex:467-530` (Proposition 2.9 & Remark 2.11) | `not_prop_bernstein_without_nonneg`, `measureReal_abs_mean_sub_ge_le_phiOne`, `measureReal_abs_mean_sub_ge_le_min` | Side condition documented & amended (Note 4) |
| `New-Concentration-3.tex:590-630` (Lemma 3.1, Lemma 3.2) | `max_le_abs_rpow_sub_one`, `half_rpow_le_phiOne_max` | Faithful |
| `New-Concentration-3.tex:714-731` (Example 3.3: standard $p$-normal vector) | `psiOrliczNorm_vecLpNorm_sub_of_hasLaw_pNormalMeasure`, `exists_pi_pNormalMeasure_vecLpNorm_sub_le` | Faithful |

See `## Formalization Notes` for detailed counterexamples, Lean disproofs, and adjusted formulations.
