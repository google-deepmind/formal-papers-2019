# Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via Picard Operator (`arXiv:1908.08224v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, *Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via Picard Operator* (`arXiv:1908.08224v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa, *Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via Picard Operator* (`arXiv:1908.08224v1`), together with explicit counterexamples and amended formulations proved under standard Lean axioms.

### 1. Mixed-Sign Nonlocal Weight Factor in Theorems 3.2 and 4.1 (`(H2)` and Eq. (4.9))

- **Compiled location (`arXiv:1908.08224v1`)**:
  - Section 3, hypothesis `(H2)` (`main.tex:263`) and proof of Theorem 3.2 (`main.tex:284`).
  - Section 4, Theorem 4.1 (`main.tex:385`), proof (`main.tex:417`), and Eq. (4.9) (`main.tex:445`).
- **Note**: In both proofs, the nonlocal boundary term
  $$\frac{1}{1 + \sum_{k=1}^p c_k} \sum_{k=1}^p c_k A_k$$
  is bounded in absolute value using $\left|\frac{\sum_{k=1}^p c_k}{1 + \sum_{k=1}^p c_k}\right| \max_k |A_k|$. Because $A_k$ depends on $t_k$ (and therefore varies with $k$), cancellation among the coefficients $c_k$ does not carry over to $\sum_{k=1}^p c_k A_k$; the sharp triangle-inequality factor is $\frac{\sum_{k=1}^p |c_k|}{\left|1 + \sum_{k=1}^p c_k\right|}$.
- **Counterexamples**:
  - `Papers.arxiv_1908_08224.counterexample_thm1_mixed_sign` (`Papers/arxiv_1908_08224/Existence.lean`): sets $T = 1$, $\beta = 2$, $p = 2$, $t_1 = \frac{1}{2}$, $t_2 = 1$ (satisfying $0 < t_1 < t_2 \le T$), $c_1 = C$, $c_2 = -C$ with $\omega = \sqrt{1/30}$ and
    $$C = \frac{2 - \cosh\omega}{(2 - \cosh\omega)(\cosh\omega - \cosh(\omega/2)) + \sinh\omega(\sinh\omega - \sinh(\omega/2))} > 0,$$
    $\mathscr{F}(t, u, v, z) = \frac{1}{30} u$, $\mathscr{G} = 0$, $L_{\mathscr{F}} = \frac{1}{30}$, $L_{\mathscr{G}} = 1$, $w_0 = 1$, and $\gamma = 1$. Here $\sum_{k=1}^2 c_k = 0 \neq -1$ and the paper's verbatim contraction constant (`vidnbcPaperContractionConst`) is strictly less than $1$, yet the problem admits no $C^2([0, 1], \mathbb{R})$ solution (`¬ ∃ w : ℝ → ℝ, IsVIDNBCSolution 1 2 1 tNode c F G w`).
  - `Papers.arxiv_1908_08224.counterexample_data_dependence_mixed_sign` (`Papers/arxiv_1908_08224/DataDependence.lean`): sets $T = 1$, $\beta = 2$, $p = 2$, $t_1 = \frac{1}{2}$, $t_2 = 1$ (satisfying $0 < t_1 < t_2 \le T$), $c_1 = C$, $c_2 = -C$ with $\omega = \frac{1}{10}$ and
    $$C = \frac{2 - \cosh\omega}{2\bigl((2 - \cosh\omega)(\cosh\omega - \cosh(\omega/2)) + \sinh\omega(\sinh\omega - \sinh(\omega/2))\bigr)} > 0,$$
    $\mathscr{F}(t, u, v, z) = \frac{1}{100} u$, $\mathscr{G} = 0$, $L_{\mathscr{F}} = \frac{1}{100}$, $L_{\mathscr{G}} = \frac{1}{1000}$, $\gamma = 1$, and initial data $w_0 = 1$, $\tilde{w}_0 = 2$ ($\mu = 0$). Both problems have unique $C^2$ solutions $w, v$ with $|w(0) - v(0)| = 2$, strictly exceeding the paper's verbatim bound `vidnbcPaperPerturbationBound` $= \frac{1}{1 - q_{\mathrm{paper}}} < \frac{9}{8}$.
- **Formalization**: Replacing $\left|\frac{\sum_{k=1}^p c_k}{1 + \sum_{k=1}^p c_k}\right|$ with $\frac{\sum_{k=1}^p |c_k|}{\left|1 + \sum_{k=1}^p c_k\right|}$ restores both results (`existsUnique_vidnbcSolution` and `continuousDependence_vidnbcSolution`), and coincides identically with the paper's expressions whenever $c_k \ge 0$ for all $k$ (`existsUnique_vidnbcSolution_of_nonneg` and `continuousDependence_vidnbcSolution_of_nonneg`). Moreover, matching the statement of Theorem 4.1 (`main.tex:383`) via Theorem 2.1, `continuousDependence_vidnbcSolution`, `continuousDependence_vidnbcSolution_of_nonneg`, and `uniqueness_from_perturbation_bound` hold for any fixed point $v^*$ of the perturbed integral operator (Eq. (4.4)) without requiring the perturbed operator itself to be Lipschitz or contractive (the proof in `main.tex:411` assumes $\tilde{q} < 1$ only to guarantee existence of $v^*$).

### 2. Parameter and Arithmetic Notes in Section 5 (Examples 5.1 and 5.2)

- **Compiled location (`arXiv:1908.08224v1`)**:
  - Section 5, Example 5.1 (Eqs. (5.1)–(5.3), `main.tex:459-515`).
  - Section 5, Example 5.2 (Eqs. (5.4)–(5.6), `main.tex:516-564`).
- **Notes**:
  1. In Example 5.1, Eq. (5.2) (`main.tex:465`) prints `- w(t_2)` for `- w(t_3)` (`main.tex:471` specifies $c_3 = -1$ and $t_3 = 0.6$), and the contraction constant $q = 0.901278 < 1$ at $\gamma = 1$ (`main.tex:513`, formalized in `example1_paperContraction_lt_one`) uses $\left|\sum_{k=1}^5 c_k\right| = 2$; with the repaired mixed-sign sum $\sum_{k=1}^5 |c_k| = 4$, the contraction constant at $\gamma = 1$ exceeds $1$ (`example1_trueContraction_gt_one`). For the candidate $w(t) = e^{t/10}$, $C^2$ regularity and Eq. (5.3) ($w'(1) = e^{1/10} w'(0)$) hold identically (`example1_boundary_and_regularity`). In Eq. (5.1), exact integration of the Volterra kernel gives $\frac{1}{100}(e^{t/10} - 1) + \frac{\cos(e^{t/10}) - \cos(1)}{1000} + \frac{\sin(e^{t/10}/10) - \sin(1/10)}{100}$, so the $-\frac{\cos(w(t))}{1000}$ and $-\frac{\sin(w'(t))}{100}$ terms cancel identically; however, Eq. (5.1) prints $+\frac{1}{10}\sin\bigl(\frac{1}{10}\bigr)$ instead of $+\frac{1}{100}\sin\bigl(\frac{1}{10}\bigr)$ and rounds $0.01 + \frac{\cos(1)}{1000}$ to `0.010540`, leaving the non-zero constant residual $\bigl(0.010540 - 0.01 - \frac{\cos(1)}{1000}\bigr) + \frac{9}{100}\sin\bigl(\frac{1}{10}\bigr) \approx 0.008985$ (`example1_candidate_ode_residual`, `example1_candidate_not_solution`), while `3.10` in Eq. (5.2) rounds $1 + e^{0.02} + e^{0.04} - e^{0.06} + e^{0.1} \approx 3.1043$.
  2. In Example 5.2, `main.tex:558` prints $\gamma = 2$, at which the contraction constant exceeds $1$ (`example2_contraction_at_two_gt_one`, since $e^4 > 54$ yields $q(2) = \frac{3}{400}(1 + \frac{19}{4} e^4) > 1.93 > 1$, with actual value $\approx 1.9526$), whereas $q(\frac{1}{2}) = \frac{3}{50}(1 + \frac{19 e}{4}) \approx 0.8347 < 1$ holds at $\gamma = \frac{1}{2}$ (`example2_contraction_lt_one`, yielding existence and uniqueness via `example2_existsUnique`). Furthermore, for the exact solution $w(t) = \frac{t + t^2}{10}$ (`example2_explicit_solution`, `example2_explicit_solution_unique`), Eqs. (5.4) and (5.6) hold identically while the nonlocal sum in Eq. (5.5) evaluates to $w(0) + w(0.5) + w(1) + w(1.5) + w(2) = \frac{5}{4} = 1.25$ rather than `1.35`.

## Source & Attribution

- **Title**: Analysis of Volterra Integrodifferential Equations with Nonlocal and Boundary Conditions via Picard Operator
- **Author(s)**: Pallavi U. Shikhare, Kishor D. Kucche, J. Vanterler da C. Sousa
- **Copyright**: Copyright © 2019 Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.08224 (`arXiv:1908.08224v1`, submitted 2019-08-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (Legal Code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work and this adapted formalization are offered as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1908_08224/*.lean`) and documentation (`README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, theorems, proofs, and illustrative examples of `arXiv:1908.08224v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, remarks, and illustrative examples in Sections 2–5 of `arXiv:1908.08224v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Picard operators and weighted Bielecki $C^1([0, T], \mathbb{R})$ space** (Section 2): formalizes Picard operators (Definition 2.1), the fixed-point data-dependence bound (Theorem 2.1), and the Banach space `BieleckiC1 T γ` equipped with the weighted $C^1$ norm $\|u\|_1 = \sup_{t \in [0, T]} (|u(t)| + |u'(t)|) e^{-\gamma t}$.
2. **Integral equivalence and existence–uniqueness** (Section 3): formalizes classical $C^2([0, T], \mathbb{R})$ solutions (Definition 3.1, Eqs. (1.1)–(1.3)), equivalence with the Volterra integral equation (Lemma 3.1, Eq. (3.1)), contraction of the integral operator (Theorem 3.2), and a mixed-sign weight counterexample (`counterexample_thm1_mixed_sign`).
3. **Continuous dependence on initial nonlocal data and right-hand side** (Section 4): formalizes the stability inequality (Theorem 4.1, Eq. (4.9)), special cases (Remark 4.2(ii)–(iv)), and a mixed-sign perturbation counterexample (`counterexample_data_dependence_mixed_sign`).
4. **Illustrative examples** (Section 5): formalizes the Lipschitz bounds, contraction constants, existence–uniqueness, residual analysis, and explicit solutions in Example 5.1 (Eqs. (5.1)–(5.3)) and Example 5.2 (Eqs. (5.4)–(5.6)).

Where the compiled preprint (`arXiv:1908.08224v1`) contains statement discrepancies in mixed-sign weight bounds (`(H2)` and Eq. (4.9)) or numerical parameters in Section 5, both the verbatim statement/counterexample and the sharp amended theorem are formalized; see `## Formalization Notes`.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_1908_08224.Preliminaries` | Section 2 (Definition 2.1, Theorem 2.1) | `IsPicardOperator`, `isPicardOperator_of_contractingWith`, `dist_fixedPoint_le_of_contractingWith`, `BieleckiC1`, `completeSpace_bieleckiC1` |
| `Papers.arxiv_1908_08224.Existence` | Section 3 (Definition 3.1, Lemma 3.1, Eq. (3.1), Theorem 3.2) | `IsVIDNBCSolution`, `vidnbcIntegralOp`, `isVIDNBCSolution_iff_integral`, `vidnbcContractionConst`, `existsUnique_vidnbcSolution`, `existsUnique_vidnbcSolution_of_nonneg`, `counterexample_thm1_mixed_sign` |
| `Papers.arxiv_1908_08224.DataDependence` | Section 4 (Theorem 4.1, Eq. (4.9), Remark 4.2) | `vidnbcPerturbationBound`, `dist_picardOperator_le_of_perturbation`, `continuousDependence_vidnbcSolution`, `continuousDependence_vidnbcSolution_of_nonneg`, `uniqueness_from_perturbation_bound`, `counterexample_data_dependence_mixed_sign` |
| `Papers.arxiv_1908_08224.Examples` | Section 5 (Example 5.1, Eqs. (5.1)–(5.3); Example 5.2, Eqs. (5.4)–(5.6)) | `example1G_lipschitz`, `example1F_lipschitz`, `example1_paperContraction_lt_one`, `example1_trueContraction_gt_one`, `example1_candidate_ode_residual`, `example1_candidate_not_solution`, `example2G_lipschitz`, `example2F_lipschitz`, `example2_contraction_lt_one`, `example2_existsUnique`, `example2_explicit_solution` |
