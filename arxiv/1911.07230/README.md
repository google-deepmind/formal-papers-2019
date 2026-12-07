# Stripe Solitons and Lump Solutions to a Generalized (3 + 1)-Dimensional Variable-Coefficient BKP Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source manuscript: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30; Wen-Hui Zhu and Jian-Guo Liu, *"Stripe solitons and lump solutions to a generalized (3 + 1)-dimensional B-type Kadomtsev-Petviashvili equation with variable coefficients in fluid dynamics"*, J. Math. Anal. Appl. 502 (2021), 125198).

---

### Note 1: Omitted Non-Vanishing Denominator Condition in Section 2, Case (III), Eq. (7)

1. **Source location**: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30), Section 2 (*Lump solutions*), Eq. (7), lines 133–144.
2. **Statement discrepancy and counterexample**:
   In Eq. (7), Case (III) defines
   $$a(t) = -\frac{\vartheta_1 (2\vartheta_1^2 + 2\vartheta_2\vartheta_1 + \vartheta_2^2)\vartheta_3^2 \vartheta_5 b(t)}{3\vartheta_2(\vartheta_1^2 + \vartheta_6^2)(\vartheta_1^2\vartheta_3^2 + (\vartheta_1 + \vartheta_2)^2\vartheta_6^2)},$$
   while stating only the side condition $\vartheta_1 [(\vartheta_1 + \vartheta_2)^2\vartheta_6^3 + \vartheta_1^2\vartheta_3^2\vartheta_6] \neq 0$ (lines 143–144), omitting the denominator factor $\vartheta_2(\vartheta_1^2 + \vartheta_6^2) \neq 0$.
   At $(\vartheta_1, \vartheta_2, \vartheta_3, \vartheta_5, \vartheta_6) = (1, 0, 1, 1, 1)$, the stated side condition holds ($2 \neq 0$) and $\vartheta_4(t), \vartheta_9(t)$ are nonsingular, yet $\vartheta_2(\vartheta_1^2 + \vartheta_6^2) = 0$. Moreover, for $b(t) = 1$ and arbitrary integration constants $\eta_5, \eta_6 \in \mathbb{R}$, no coefficient function $a : \mathbb{R} \to \mathbb{R}$ makes the quadratic ansatz $\xi$ satisfy the expanded bilinear BKP equation (Eq. (3)) at $(x, y, z, t) = (0, 0, 0, 1)$ (the polynomial residual evaluates to $+8 \neq 0$ independently of $a(1)$).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1911_07230.caseIII_stated_side_condition_insufficient` in [Errata.lean](Papers/arxiv_1911_07230/Errata.lean).
4. **Sharp amended theorem**:
   `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseIII` and `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseIII_solves_bkp` in [LumpSolutions.lean](Papers/arxiv_1911_07230/LumpSolutions.lean), which include the non-vanishing hypothesis `ϑ₂ * (ϑ₁ ^ 2 + ϑ₆ ^ 2) ≠ 0` alongside the stated side condition.

---

### Note 2: Omitted Non-Vanishing Denominator Condition $\vartheta_6 \neq 0$ in Section 2, Case (V), Eq. (9)

1. **Source location**: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30), Section 2 (*Lump solutions*), Eq. (9), lines 157–165.
2. **Statement discrepancy and counterexample**:
   In Eq. (9), Case (V) defines $\vartheta_7 = -\vartheta_1\vartheta_2 / \vartheta_6$ (line 157), while stating only the side condition $\vartheta_2^2\vartheta_1^3 + (\vartheta_1 + \vartheta_3)^2\vartheta_6^2\vartheta_1 \neq 0$ (line 165). When $\vartheta_6 = 0$ and $\vartheta_1 \vartheta_2 \neq 0$, the stated condition holds ($\vartheta_2^2 \vartheta_1^3 \neq 0$), yet $\vartheta_7$ divides by zero.
   Specifically, at $(\vartheta_1, \vartheta_2, \vartheta_3, \vartheta_6) = (1, 1, 0, 0)$, the stated side condition holds ($1 \neq 0$), $\vartheta_6 = 0$, and for every choice of real wave numbers $\vartheta_7, \vartheta_8 \in \mathbb{R}$ and every coefficient function $a : \mathbb{R} \to \mathbb{R}$ with $a(1) \neq 0$, the quadratic ansatz with $\eta_9 = \eta_{10} = 0$ and $b(t) = 1$ has nonzero Eq. (3) residual ($12 a(1) \neq 0$) at $(0, 0, 0, 1)$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1911_07230.caseV_stated_side_condition_insufficient` in [Errata.lean](Papers/arxiv_1911_07230/Errata.lean).
4. **Sharp amended theorem**:
   `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseV` and `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseV_solves_bkp` in [ExtendedLumpSolutions.lean](Papers/arxiv_1911_07230/ExtendedLumpSolutions.lean), which include `ϑ₆ ≠ 0` alongside the stated side condition.

---

### Note 3: Omitted Denominator Non-Vanishing Factors in Section 2, Case (VI), Eq. (10)

1. **Source location**: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30), Section 2 (*Lump solutions*), Eq. (10), lines 166–179.
2. **Statement discrepancy and counterexample**:
   In Eq. (10), Case (VI) specifies only $\vartheta_7 \neq 0$ (line 179), omitting non-vanishing of the remaining denominator factors in $\vartheta_4(t), \vartheta_9(t)$ and $a(t)$, namely
   $$(\vartheta_1 + \vartheta_2 + \vartheta_3)(\vartheta_1^2 + \vartheta_6^2)(\vartheta_1\vartheta_2 + \vartheta_6\vartheta_7) \neq 0.$$
   - At $(\vartheta_1, \vartheta_2, \vartheta_3, \vartheta_6, \vartheta_7) = (1, -1, 0, 1, 1)$, $\vartheta_7 = 1 \neq 0$ holds, yet $(\vartheta_1 + \vartheta_2 + \vartheta_3)(\vartheta_2^2 + \vartheta_7^2) = 0$ (singular $\vartheta_4, \vartheta_9$).
   - At $(\vartheta_1, \vartheta_2, \vartheta_3, \vartheta_6, \vartheta_7) = (1, -1, 1, 1, 1)$, both $\vartheta_7 \neq 0$ and $(\vartheta_1 + \vartheta_2 + \vartheta_3)\vartheta_7(\vartheta_2^2 + \vartheta_7^2) = 2 \neq 0$ hold so $\vartheta_4(t), \vartheta_9(t)$ are nonsingular, yet $\vartheta_1\vartheta_2 + \vartheta_6\vartheta_7 = 0$ makes the denominator of $a(t)$ vanish; moreover, for $\vartheta_5 = 1$, $b(t) = 1$, and any $\eta_{11}, \eta_{12} \in \mathbb{R}$, no $a : \mathbb{R} \to \mathbb{R}$ makes the ansatz satisfy Eq. (3) at $(0, 0, 0, 1)$ (residual $+8 \neq 0$).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1911_07230.caseVI_stated_side_condition_insufficient` in [Errata.lean](Papers/arxiv_1911_07230/Errata.lean).
4. **Sharp amended theorem**:
   `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseVI` and `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseVI_solves_bkp` in [ExtendedLumpSolutions.lean](Papers/arxiv_1911_07230/ExtendedLumpSolutions.lean), which include `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0` alongside `ϑ₇ ≠ 0`.

---

### Note 4: Omitted Denominator Non-Vanishing Factors in Section 2, Case (VII), Eq. (11)

1. **Source location**: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30), Section 2 (*Lump solutions*), Eq. (11), lines 180–195.
2. **Statement discrepancy and counterexample**:
   In Eq. (11), Case (VII) specifies only $\vartheta_8 \neq 0$ (line 195), omitting non-vanishing of the remaining denominator factors in $\vartheta_4(t), \vartheta_9(t)$ and $a(t)$, namely
   $$(\vartheta_1 + \vartheta_2 + \vartheta_3)(\vartheta_1^2 + \vartheta_6^2)\bigl(\vartheta_6\vartheta_8^2 + (\vartheta_6^2 - \vartheta_1\vartheta_2)\vartheta_8 + \vartheta_3(\vartheta_1 + \vartheta_2 + \vartheta_3)\vartheta_6\bigr) \neq 0.$$
   - At $(\vartheta_1, \vartheta_2, \vartheta_3, \vartheta_6, \vartheta_8) = (1, -1, 0, 1, 1)$, $\vartheta_8 = 1 \neq 0$ holds, yet $(\vartheta_1 + \vartheta_2 + \vartheta_3)(\vartheta_3^2 + \vartheta_8^2) = 0$.
   - At $(\vartheta_1, \vartheta_2, \vartheta_3, \vartheta_6, \vartheta_8) = (1, 1, -1, 1, 1)$, $\vartheta_8 = 1 \neq 0$ and $(\vartheta_1 + \vartheta_2 + \vartheta_3)(\vartheta_3^2 + \vartheta_8^2) = 2 \neq 0$ hold, yet the cubic factor $\vartheta_6\vartheta_8^2 + (\vartheta_6^2 - \vartheta_1\vartheta_2)\vartheta_8 + \vartheta_3(\vartheta_1 + \vartheta_2 + \vartheta_3)\vartheta_6 = 0$ makes the denominator of $a(t)$ vanish; moreover, for $\vartheta_5 = 1$, $b(t) = 1$, and any $\eta_{13}, \eta_{14} \in \mathbb{R}$, no $a : \mathbb{R} \to \mathbb{R}$ makes the ansatz satisfy Eq. (3) at $(0, 0, 0, 1)$ (residual $+8 \neq 0$).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1911_07230.caseVII_stated_side_condition_insufficient` in [Errata.lean](Papers/arxiv_1911_07230/Errata.lean).
4. **Sharp amended theorem**:
   `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseVII` and `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseVII_solves_bkp` in [ExtendedLumpSolutions.lean](Papers/arxiv_1911_07230/ExtendedLumpSolutions.lean), which include the missing non-vanishing denominator condition alongside `ϑ₈ ≠ 0`.

---

### Note 5: Uncancelled Split-Radical Formula in Section 3, Eq. (15) at Benchmark Eq. (17)

1. **Source location**: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30), Section 3 (*Lump-stripe solution*), Eq. (15) (lines 286–303) and Eq. (17) (lines 339–342).
2. **Statement discrepancy and counterexample**:
   In Eq. (15), the manuscript writes $\vartheta_6$ as a ratio of two separate square roots $[N]^{0.5} / [\sqrt{3}\,[D]^{0.5}]$ containing a common algebraic factor
   $$F = \frac{\vartheta_2(\vartheta_{10} + \vartheta_{11} + \vartheta_{12})(\vartheta_{11}^2 + 2\vartheta_{12}\vartheta_{11} + 2\vartheta_{12}^2)\bigl((\vartheta_{11} + 2\vartheta_{12})\vartheta_{10}^2 + 2\vartheta_{11}\vartheta_{12}\vartheta_{10} + 3\vartheta_{11}\vartheta_{12}(\vartheta_{11} + \vartheta_{12})\bigr)}{3\vartheta_{11}\vartheta_{12}(\vartheta_{11} + \vartheta_{12}) - \vartheta_{10}^2(\vartheta_{11} + 2\vartheta_{12})}.$$
   At the manuscript's benchmark parameters Eq. (17),
   $$(\vartheta_1, \vartheta_2, \vartheta_{10}, \vartheta_{11}, \vartheta_{12}, \epsilon_1) = (3, -1, 2, -3, 0, 1),$$
   the common factor evaluates to $F = -9 < 0$, so the numerator and denominator radicands evaluate to $-88 < 0$ and $-9 < 0$, respectively. Consequently, neither real square root is defined over $\mathbb{R}$ without prior algebraic cancellation or passing to $\mathbb{C}$ (and literal real square-root evaluation `Real.sqrt (-88) / (Real.sqrt 3 * Real.sqrt (-9))` returns $0 / 0 = 0$, causing division by zero in $\vartheta_7 = -\vartheta_1\vartheta_2 / \vartheta_6$ and $\vartheta_8 = -\vartheta_1\vartheta_3 / \vartheta_6$). Cancelling the common factor $F \neq 0$ yields the positive ratio
   $$\vartheta_6^2 = \frac{-\vartheta_2^2 \vartheta_{10}^2 \bigl((5\vartheta_{11}^2 + 4\vartheta_{12}\vartheta_{11} + 4\vartheta_{12}^2)\vartheta_{10}^4 - 6\vartheta_{11}(\vartheta_{11} + 2\vartheta_{12})(2\vartheta_{11}^2 + \vartheta_{12}\vartheta_{11} + \vartheta_{12}^2)\vartheta_{10}^2 - 27\vartheta_{11}^2\vartheta_{12}^2(\vartheta_{11} + \vartheta_{12})^2\bigr)}{3\vartheta_{11}^2 \bigl(3\vartheta_{11}\vartheta_{12}(\vartheta_{11} + \vartheta_{12}) - \vartheta_{10}^2(\vartheta_{11} + 2\vartheta_{12})\bigr)^2},$$
   which at Eq. (17) evaluates to $\vartheta_6^2 = 88 / 27 > 0$, giving $\vartheta_6 = \epsilon_1 \sqrt{88 / 27} \neq 0$ (matching the principal complex square-root ratio $(i\sqrt{88}) / (\sqrt{3} \cdot 3i) = \sqrt{88/27}$).
3. **Compiling Lean counterexample**:
   `Papers.arxiv_1911_07230.eq15_real_sqrt_fails_at_eq17` in [Errata.lean](Papers/arxiv_1911_07230/Errata.lean).
4. **Sharp amended theorem**:
   `Papers.arxiv_1911_07230.lumpStripeTheta6Sq` in [LumpStripeAlgebra.lean](Papers/arxiv_1911_07230/LumpStripeAlgebra.lean) and `Papers.arxiv_1911_07230.lumpStripeTheta6`, `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpStripe`, and `Papers.arxiv_1911_07230.coleHopfTransform_lumpStripe_solves_bkp` in [LumpStripe.lean](Papers/arxiv_1911_07230/LumpStripe.lean), using the cancelled real radical formula and assuming strict positivity of the cancelled radicand.

## Source & Attribution

- **Title**: *Stripe solitons and lump solutions to a generalized (3 + 1)-dimensional B-type Kadomtsev-Petviashvili equation with variable coefficients in fluid dynamics*
- **Author(s)**: Wen-Hui Zhu, Jian-Guo Liu
- **Copyright**: Copyright © 2021 Wen-Hui Zhu, Jian-Guo Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.07230 (`arXiv:1911.07230v2`, submitted 2019-11-17, revised 2021-03-30); DOI: https://doi.org/10.1016/j.jmaa.2021.125198; Journal of Mathematical Analysis and Applications 502 (2021), 125198
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory formalizes all equations, solution families, and benchmark specializations (Eqs. (1)–(21) and Figs. 1–8) from Wen-Hui Zhu and Jian-Guo Liu's paper on the generalized $(3 + 1)$-dimensional variable-coefficient B-type Kadomtsev–Petviashvili (BKP) equation (`arXiv:1911.07230`, revised 2021-03-30). All results are formalized on `EuclideanSpace ℝ (Fin 4)` using directional and coordinate Hirota bilinear operators and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source manuscript omits auxiliary non-vanishing denominator hypotheses in Cases (III), (V), (VI), and (VII) or writes an uncancelled ratio of square roots with negative radicands at its own benchmark in Section 3 (Eq. (15) and Eq. (17)), the main solution theorems include the sharp non-vanishing / cancelled-radical hypotheses, and `## Formalization Notes` together with [Errata.lean](Papers/arxiv_1911_07230/Errata.lean) record compiling Lean counterexamples for the unamended side conditions. Solution families involving phase integrals assume standard interval-integral regularity (`Continuous b`, `ContDiff ℝ 1 ϑ₄` in Case (II), and `ContDiff ℝ 1 α₁₄` in Section 3) while imposing no differentiability hypotheses on free coefficient functions `a(t)`; in Eq. (12) (`JMAA-18-3844R1-revised.tex` line 219), the missing fraction slash `/` between numerator and denominator brackets is restored in `lumpCaseIVSol` and verified by `coleHopfTransform_lumpCaseIV_eq`.

## Section-to-Module Mapping

| Manuscript Section | Equations / Figures | Lean Module |
|:--- |:--- |:--- |
| Section 1–2 (Bilinear form & logarithmic transformation) | Eqs. (1)–(4) | [BilinearForm.lean](Papers/arxiv_1911_07230/BilinearForm.lean) |
| Section 2 (Rational lump solutions, Cases (I)–(IV)) | Eqs. (5)–(8), (12)–(13), Figs. 1–2 | [LumpSolutions.lean](Papers/arxiv_1911_07230/LumpSolutions.lean) |
| Section 2 (Rational lump solutions, Cases (V)–(VII)) | Eqs. (9)–(11) | [ExtendedLumpSolutions.lean](Papers/arxiv_1911_07230/ExtendedLumpSolutions.lean) |
| Section 3 (Lump–stripe interaction solutions) | Eqs. (14)–(17), Figs. 3–5 | [LumpStripeAlgebra.lean](Papers/arxiv_1911_07230/LumpStripeAlgebra.lean), [LumpStripe.lean](Papers/arxiv_1911_07230/LumpStripe.lean) |
| Section 4 (Lump–hyperbolic interaction solutions) | Eqs. (18)–(21), Figs. 6–8 | [LumpHyperbolicAlgebra.lean](Papers/arxiv_1911_07230/LumpHyperbolicAlgebra.lean), [LumpHyperbolic.lean](Papers/arxiv_1911_07230/LumpHyperbolic.lean) |
| Statement discrepancies & counterexamples | Eqs. (7), (9)–(11), (15), (17) | [Errata.lean](Papers/arxiv_1911_07230/Errata.lean), `## Formalization Notes` |
