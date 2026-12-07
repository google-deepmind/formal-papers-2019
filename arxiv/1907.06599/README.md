# Note on a Lyapunov-Type Inequality for a Fractional Boundary Value Problem with Caputo–Fabrizio Derivative (`arXiv:1907.06599`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zaid Laadjal's *Note on a Lyapunov-type inequality for a fractional boundary value problem with Caputo-Fabrizio derivative* (`arXiv:1907.06599`, Sections 1–2), proving every definition, Green's function extremum, equivalence, Lyapunov-type inequality, and counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Note on a Lyapunov-type inequality for a fractional boundary value problem with Caputo-Fabrizio derivative*
- **Author(s)**: Zaid Laadjal
- **Copyright**: Copyright © 2019 Zaid Laadjal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.06599 (`arXiv:1907.06599v3`); arXiv math.AP (2019); staged TeX last revised `2020-01-21`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

- **Axiomatic status**: Formalized entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source scope**: All formalizable statements in the staged preprint source (`main.tex`, Sections 1–2, TeX last revised `2020-01-21`):
  - **Two-point Dirichlet Green's kernel and extrema (Remark 2, Proposition 3, Eqs. (4)–(23))**: Piecewise kernel $G(t, s)$ on $[a, b]^2$ ($1 < \alpha \le 2$, $a < b$; Eq. (4)), branches $g_1, g_2$, diagonal restrictions $h_1, h_2$ (Eqs. (10), (14)), stationary point $s^* = \frac{1}{2}(b + a + \frac{2 - \alpha}{\alpha - 1})$ (Eq. (5)), Remark 2 lower-branch bounds (Eq. (9)), Case 1 ($b - a < \frac{2 - \alpha}{\alpha - 1}$; Eqs. (11)–(17)) and Case 2 ($b - a \ge \frac{2 - \alpha}{\alpha - 1}$; Eqs. (18)–(21)) extrema, and Proposition 3's uniform norm $\|G\|_{[a, b]^2} = 2 - \alpha$ in Regime 1 (Eq. (22)) and $\frac{[(\alpha - 1)(b - a) + (2 - \alpha)]^2}{4(\alpha - 1)(b - a)}$ in Regime 2 (Eq. (23)).
  - **Problem (1) and integral equivalence (Eq. (1), Eq. (3))**: Both the classical second-order formulation (`IsProblem1Sol`, forward implication for $u'' \in L^1(a, b)$ and $C^2([a, b])$ converse) and the integrated-by-parts $C^1$ formulation (`IsProblem1C1Sol`, full `↔` equivalence with Eq. (3) for $1 < \alpha < 2$ and continuous $q$).
  - **Lyapunov-type inequalities (Theorem 4, Eq. (24))**: Both strict (`>`) and non-strict (`≥`) inequalities across both interval-length regimes (generalizing $0 \le a$ to arbitrary $a < b$), in classical, $C^1$, and Green's integral-equation forms, together with the zero-uniqueness criterion.
  - **Refutation of Kirane–Torebek's inequality (Theorem 1, Eq. (2))**: Threshold denominator vanishing at $b - a = \frac{2 - \alpha}{\alpha - 1}$ and an explicit smooth polynomial–exponential Regime 1 boundary value solution ($\alpha = 61/41$ on $[0, 1]$) violating Eq. (2), alongside smooth nontrivial eigenfunction/BVP witnesses verifying joint satisfiability in both regimes.
- **Notational conventions**: Single-point diagonal differences ($t = s$) in Eq. (4) have Lebesgue measure zero in the Green's integral operator and leave $\max_{[a, b]^2} |G(t, s)|$ unchanged; minor typographical slips in the source TeX (see [Formalization Notes](#formalization-notes)) are interpreted in accordance with Proposition 3 and Theorem 4.

## Modules

- [`Papers/arxiv_1907_06599/GreenExtrema.lean`](Papers/arxiv_1907_06599/GreenExtrema.lean): Green's kernel branches $g_1, g_2$, piecewise kernel $G$ (Eq. (4)), stationary point $s^*$ (Eq. (5)), Remark 2, Case 1/Case 2 maxima, and Proposition 3 (Eqs. (22)–(23)).
- [`Papers/arxiv_1907_06599/LyapunovInequality.lean`](Papers/arxiv_1907_06599/LyapunovInequality.lean): Problem (1), integral equivalence (Eq. (3)), Theorem 4 Lyapunov-type inequalities (Eq. (24)), refutation of Kirane–Torebek's bound (Theorem 1, Eq. (2)), and joint non-vacuity witnesses.
- Reusable fractional calculus and Green's kernel modules in `PaperLib.Analysis.FractionalCalculus`:
  - `PaperLib.Analysis.FractionalCalculus.CaputoFabrizio`
  - `PaperLib.Analysis.FractionalCalculus.CaputoFabrizioOrder`
  - `PaperLib.Analysis.FractionalCalculus.DirichletGreen`
  - `PaperLib.Analysis.FractionalCalculus.CaputoFabrizioGreen`
  - `PaperLib.Analysis.FractionalCalculus.CaputoFabrizioDirichlet`

## Formalization Notes

All main results of Zaid Laadjal's *Note on a Lyapunov-type inequality for a fractional boundary value problem with Caputo-Fabrizio derivative* (`arXiv:1907.06599`, Sections 1–2; staged TeX last revised `2020-01-21`)—specifically Remark 2, Proposition 3 (Eqs. (22)–(23)), and Theorem 4 (Eq. (24))—are formalized cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without requiring modifications to their conclusions.

- **Theorem 1 / Eq. (2) (Kirane–Torebek bound)**: The bound of M. Kirane and B. T. Torebek (*J. Math. Inequal.* 12, 4 (2018), 1005–1012) quoted as Theorem 1 (Eq. (2)) is cited explicitly by the author for correction; both the threshold denominator singularity at $b - a = \frac{2 - \alpha}{\alpha - 1}$ and a smooth nontrivial Regime 1 counterexample are formalized in `Papers.arxiv_1907_06599.kiraneTorebekBound_denom_eq_zero_at_threshold` and `Papers.arxiv_1907_06599.exists_counterexample_to_kirane_torebek`.
- **Clarified standing domain and diagonal conventions (Remark 2, Eq. (4), Proposition 3)**: Remark 2 (`Papers.arxiv_1907_06599.remark_2`) makes explicit the standing domain bound $t \le b$ from Eq. (4), which is needed for $g_1(t, s) \le 0$ when $b < a + \frac{2 - \alpha}{\alpha - 1}$. Along the diagonal $t = s$ where Eq. (4) lists both branches $g_1$ and $g_2$ (differing by $g_2(s, s) - g_1(s, s) = 2 - \alpha$), the Lean kernel `Papers.arxiv_1907_06599.greenKernel` selects the upper branch $g_2$ for $t \le s$; this leaves Lebesgue integrals unchanged and ensures attainment of the global maximum in Proposition 3 (`Papers.arxiv_1907_06599.proposition_3`), while closed-triangle maxima for both $g_1$ and $g_2$ are established separately.
- **Minor TeX typographical slips (Eqs. (2), (3), (24), and Case 2 displays Eqs. (19)–(21))**: The staged `main.tex` writes $u(s)$ on the left-hand side of the integral equation Eq. (3), writes $\int_a^b |q(t)|\,\mathrm{d}s$ in Eqs. (2) and (24), and copies the upper bound $a + \frac{2 - \alpha}{\alpha - 1} \le b$ into the Case 2 intermediate display subscripts (Eqs. (19)–(21)) immediately before the clean statement of Proposition 3. These are formalized according to their intended mathematical meaning and Proposition 3 / Theorem 4.
