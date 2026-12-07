# Formalization of `arXiv:1908.07350v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alaa H. El-Qadeem and Mohamed A. Mamon, *"Upper bound of second Hankel determinant of subclass of bi-univalent functions defined by subordination"* (`arXiv:1908.07350v1`, 2019-08-08), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Upper bound of second Hankel determinant of subclass of bi-univalent functions defined by subordination*
- **Author(s)**: Alaa H. El-Qadeem, Mohamed A. Mamon
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1908.07350 (`arXiv:1908.07350v1`); arXiv math.CV
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions (Definition 1.1), subclasses (Remark 1), preliminary Schwarz-class lemmas (Lemmas 1.2 and 1.3), main Hankel determinant bound (Theorem 2.1), and Section 3 special-case corollaries (Corollaries 3.1–3.7) from `main.tex` (`arXiv:1908.07350v1`) under standard Lean axioms:

- **Canonical carriers reused**: `Complex.IsNormalizedAnalytic`, `Complex.IsSchwarzMap`, `Complex.IsSubordinate`, `Complex.IsNoshiroWarschawski` (`PaperLib.Analysis.UnivalentFunctions.Subordination`), `Complex.IsBiUnivalent`, `Complex.biUnivalentInv` (`PaperLib.Analysis.UnivalentFunctions.BiUnivalent`), `Complex.taylorCoeffZero` (`PaperLib.Analysis.Prestarlike.Basic`), `Complex.taylorHankelDet` (`PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel`), `Complex.IsNormalizedCaratheodory`, `Complex.cayleyCaratheodoryKernel` (`PaperLib.Analysis.Complex.PositiveRealPart`), and Möbius map regularity from `TauCeti.Analysis.Complex.Conformal.Moebius`.
- **Formalization adjustments**: Two statement discrepancies in `main.tex` are documented with concrete Lean 4 examples (under standard Lean axioms) and proved in their intended forms; see [Formalization Notes](#formalization-notes):
  1. **Lemma 1.2** (`main.tex:205-212`): omits complex conjugation on $c_1$ in the cited Schur parameterization (`not_forall_isSchwarzMap_unconjugated_kanas`, repaired universally by `lemma_1_repaired` and recovered verbatim for real $c_1$ by `lemma_1_of_im_zero`).
  2. **Corollary 3.7** (`main.tex:540-545`): copy-paste variable-name typo writing $\beta$ in the hypothesis and $\alpha$ in the upper bound (`corollary_7` proves the intended bound with $\beta$ throughout; `not_corollary_7_mismatched_var` illustrates that treating $\alpha$ as independent does not hold in general).
- **Non-vacuity**: `negLogScaled_half_witnesses` constructs $-2\log(1 - z/2)$ with $\|H_2(2)\| = 1/1152 \ne 0$ and shows it simultaneously satisfies the standing hypotheses of Theorem 2.1 and Corollaries 3.1–3.7.

## Module Map

- `Papers/arxiv_1908_07350/Defs.lean`: `IsSymmetricCaratheodorySymbol`, `biSubordTransform`, `IsBiUnivalentSubord` ($\mathcal{H}_\Sigma(\tau, \lambda, \delta; \varphi)$), Remark 1 subclasses, Taylor coefficient identities for `biSubordTransform`, and the nontrivial `negLogScaled` bi-univalent family.
- `Papers/arxiv_1908_07350/SchwarzLemmas.lean`: Lemma 1.3 (`lemma_2_norm_le`, `lemma_2_eq_one_iff`, `lemma_2_eq_one_coeffs`), Lemma 1.2 (`not_forall_isSchwarzMap_unconjugated_kanas`, `lemma_1_repaired`, `lemma_1_of_im_zero`), and standing symbol memberships and coefficients for `Complex.cayleyCaratheodoryKernel`, `cayleyPowSymbol`, and `janowskiSymbol`.
- `Papers/arxiv_1908_07350/MainTheorem.lean`: `taylorCoeffZero_comp_three`, Section 2 coefficient relations `subord_coeff_relations`, `hankelP`, `hankelQ`, `hankelR`, tighter bound `schurHankelBound` (`norm_hankelTwoTwo_le_schur`), and Theorem 2.1 (`theorem_1`, `theorem_1_eq`, `theorem_1_of_differentiableOn`).
- `Papers/arxiv_1908_07350/Corollaries.lean`: Corollaries 3.1–3.7 (`corollary_1`–`corollary_7`), `not_corollary_7_mismatched_var`, and `negLogScaled_half_witnesses`.

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Equation `(1.3)` (`main.tex:174-178`) | `IsSymmetricCaratheodorySymbol` |
| Definition 1.1, equations `(1.4)`–`(1.5)` (`main.tex:179-189`) | `biSubordTransform`, `IsBiUnivalentSubord` |
| Remark 1 (`main.tex:191-203`) | `IsClassSigma`, `IsClassRSigma`, `IsClassBSigmaPower`, `IsClassBSigmaOrder`, `IsClassHSigmaPower`, `IsClassHSigmaOrder`, `IsClassNSigmaPower`, `IsClassNSigmaOrder`, `IsClassNSigmaThree`, `IsClassRSigmaJanowski` |
| Lemma 1.2 (`main.tex:205-212`) | `not_forall_isSchwarzMap_unconjugated_kanas`, `lemma_1_repaired`, `lemma_1_of_im_zero` |
| Lemma 1.3 (`main.tex:213-222`) | `lemma_2_norm_le`, `lemma_2_eq_one_iff`, `lemma_2_eq_one_coeffs` |
| Theorem 2.1, equations `(2.1)`–`(2.2)` (`main.tex:230-487`) | `subord_coeff_relations`, `norm_hankelTwoTwo_le_schur`, `theorem_1`, `theorem_1_eq`, `theorem_1_of_differentiableOn` |
| Corollary 3.1 (`main.tex:493-499`) | `corollary_1`, `corollary_1_eq` |
| Corollary 3.2 (`main.tex:501-507`) | `corollary_2` |
| Corollary 3.3 (`main.tex:509-515`) | `corollary_3` |
| Corollary 3.4 (`main.tex:517-522`) | `corollary_4` |
| Corollary 3.5 (`main.tex:524-530`) | `corollary_5` |
| Corollary 3.6 (`main.tex:532-538`) | `corollary_6` |
| Corollary 3.7 (`main.tex:540-545`) | `corollary_7`, `not_corollary_7_mismatched_var` |
| Non-vacuity witnesses | `isBiUnivalentSubord_id`, `negLogScaled_half_mem_isClassNSigmaOrder_zero`, `negLogScaled_half_witnesses` |

## Formalization Notes

The notes below document the formalization choices, clarified conventions, and statement adjustments made for Alaa H. El-Qadeem and Mohamed A. Mamon, *"Upper bound of second Hankel determinant of subclass of bi-univalent functions defined by subordination"* (`arXiv:1908.07350v1`, `main.tex`).

### 1. Lemma 1.2 (`main.tex:205-212`) — Complex Conjugation in the Schur Parameterization

- **Printed statement**: For every Schwarz map $u(z) = \sum_{n=1}^\infty c_n z^n$ on $\mathbb{U}$,
  $$c_2 = (1 - c_1^2) x, \qquad c_3 = (1 - c_1^2)(1 - |x|^2)\xi - c_1(1 - c_1^2)x^2$$
  for some $x, \xi \in \mathbb{C}$ with $|x| \le 1$ and $|\xi| \le 1$ (cited in `main.tex:204` from Kanas, Adegani, and Zireh).
- **Discrepancy**: In the general complex Schur parameterization ($\Phi(z) = (u(z)/z - c_1)/(1 - \overline{c_1} u(z)/z)$), the factor $1 - c_1^2$ is $1 - |c_1|^2$ and the linear coefficient $c_1$ in $c_3$ is $\overline{c_1}$. Without conjugation, the formula does not hold for general non-real $c_1$.
- **Lean witness**: `Papers.arxiv_1908_07350.not_forall_isSchwarzMap_unconjugated_kanas` (`Papers/arxiv_1908_07350/SchwarzLemmas.lean`) gives a concrete counterexample to the unconjugated complex form using the Schwarz function
  $$u(z) = \frac{z(z + i/4)}{1 - iz/4},$$
  which has $c_1 = i/4$, $c_2 = 15/16$, $c_3 = 15i/64$, forcing $x = 15/17$ and $\xi = 15i/8$ with $\|\xi\| = 15/8 > 1$.
- **Lean repairs**:
  - `Papers.arxiv_1908_07350.lemma_1_repaired` proves the universally valid conjugated Schur representation for all `Complex.IsSchwarzMap u`.
  - `Papers.arxiv_1908_07350.lemma_1_of_im_zero` recovers the printed formula verbatim when `(Complex.taylorCoeffZero u 1).im = 0`.
- **Downstream effect**: Using `lemma_1_repaired` gives $|c_2 - d_2| \le 2(1 - |c_1|^2)$ and $|c_3 - d_3| \le 2(1 - |c_1|^2)$, so Theorem 2.1 and Corollaries 3.1–3.6 hold without modification.

### 2. Corollary 3.7 (`main.tex:540-545`) — Parameter Typo (`β` vs `α`)

- **Printed statement**: Assuming $f \in \mathcal{N}_\sigma(\beta)$ (`IsClassNSigmaOrder β f`), Corollary 3.7 writes
  $$|a_2 a_4 - a_3^2| \le 2(1 - \alpha)^2 \left[ \frac{49}{18} - \frac{1}{3}\alpha + \left| \frac{1}{4} - \frac{(1 - \alpha)^2}{2} \right| \right].$$
- **Adjustment**: This is a one-letter copy-paste typo from specializing Corollary 3.5: the hypothesis names the subclass parameter $\beta$, whereas the right-hand side retains $\alpha$.
- **Formalization**: `Papers.arxiv_1908_07350.corollary_7` (`Papers/arxiv_1908_07350/Corollaries.lean`) proves the intended bound with the consistent parameter $\beta$ throughout by specializing Corollary 3.5 at $\lambda = 1, \delta = 0$. For completeness, `Papers.arxiv_1908_07350.not_corollary_7_mismatched_var` verifies that treating $\alpha \in [0, 1)$ as independent of $\beta$ fails at $\beta = 0$, $\alpha = 127/128$, and $f(z) = -2\log(1 - z/2)$ (`negLogScaled (1 / 2)`), which belongs to `IsClassNSigmaOrder 0` with $\|H_2(2)(f)\| = 1/1152$ (`negLogScaled_half_mem_isClassNSigmaOrder_zero`).

### 3. Theorem 2.1 Proof Details (`main.tex:286, 313, 331-334, 405-456`)

The statement of Theorem 2.1 (`main.tex:230-243`, equations `(2.1)`–`(2.2)`) holds as printed and is proved in `theorem_1`. Inside the paper's intermediate proof, equation `(2.14)` (`main.tex:286`) prints `1 + λ + 2δ` instead of `1 + 3λ + 12δ`, equation `(2.20)`–`(2.21)` (`main.tex:313`) prints `τ²` instead of `τ³`, equation `(2.24)` (`main.tex:331-334`) prints `1 + |c₁|²` instead of `1 - |c₁|²`, and `main.tex:405-456` handles `T₃ + T₄ < 0` incompletely. The Lean proof sidesteps these intermediate slips by deriving the tighter quadratic Schur bound `norm_hankelTwoTwo_le_schur` from `lemma_1_repaired` and deducing `theorem_1` via elementary termwise inequalities on $c \in [0, 1]$.

### 4. Corollaries 3.3 and 3.6 (`main.tex:512, 535`) and Standing Parameter Ranges

Direct substitution into Theorem 2.1 produces $\alpha^3 / (2(1 + \beta)^4)$ in Corollary 3.3 (printed as $\alpha^3 / (4(1 + \beta)^4)$) and $(1 - \alpha)^2 / (2(1 + \delta)^4)$ in Corollary 3.6 (printed as $(1 - \alpha)^2 / (2(1 + \delta)^2)$). Both printed inequalities nevertheless hold literally as stated and are proved in `corollary_3` and `corollary_6` directly from `norm_hankelTwoTwo_le_schur`. The subclass definitions in `Papers/arxiv_1908_07350/Defs.lean` also make explicit the standard cited parameter ranges $0 < \alpha \le 1$ (Corollaries 3.2–3.4) and $0 \le \alpha < 1$ (Corollaries 3.5–3.7).

### 5. Janowski Parameter Range (`main.tex:105`)

Line 105 prints `(1 ≤ B < A ≤ 1)` when recalling Janowski's class $\mathcal{S}^\ast[A, B]$; `IsClassRSigmaJanowski` (`Papers/arxiv_1908_07350/Defs.lean`) uses the standard Janowski condition `-1 ≤ B ∧ B < A ∧ A ≤ 1`.
