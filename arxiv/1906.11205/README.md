# On a Metric on the Space of Monetary Risk Measures (`arXiv:1906.11205v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sh. A. Ayupov and A. A. Zaitov, *"On a metric on the space of monetary risk measures"* (`arXiv:1906.11205v1`). All valid results are proved under standard Lean axioms with zero `sorry`s; three statements from the preprint (Example 1.1 Equations (1)–(2), Proposition 2.1, and Theorem 3.2) do not hold in full generality as stated and are accompanied by compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source of Sh. A. Ayupov and A. A. Zaitov, *"On a metric on the space of monetary risk measures"* (`arXiv:1906.11205v1`, `main.tex`), together with compiling Lean counterexamples and amended formulations.

---

### 1. Two-Point Functional Family on $\{0, 1\}$ (Section 1, Example 1.1, Equations (1)–(2))

#### Source Statement (`main.tex`, lines 128–154)
On the discrete two-point space $X = \{0, 1\}$, Example 1.1 considers functionals $\mu \colon C(X) \to \mathbb{R}$ defined in Equation (1) by
$$\mu(\varphi) = \alpha_1 \varphi(0) + \alpha_2 \varphi(1) + \alpha_3 \max\{\varphi(0) + \lambda_1, \varphi(1) + \lambda_2\} + \alpha_4 \min\{\varphi(0) + \lambda_3, \varphi(1) + \lambda_4\} + \alpha(\varphi) f(\varphi(1) - \varphi(0)),$$
where $\alpha_i \ge 0$ with $\sum_{i=1}^4 \alpha_i = 1$, $\lambda_1, \lambda_2 \in [-\infty, 0]$ with $\max\{\lambda_1, \lambda_2\} = 0$, $\lambda_3, \lambda_4 \in [0, +\infty]$ with $\min\{\lambda_3, \lambda_4\} = 0$, $f \colon \mathbb{R} \to \mathbb{R}$ is continuous non-decreasing with $f(0) = 0$, $t \le f(t) \le 0$ concave on $(-\infty, 0]$, and $0 \le f(t) \le t$ convex on $[0, +\infty)$, and $\alpha(\varphi)$ is defined piecewise by five branches in Equation (2).

#### Discrepancies
1. **Overlapping and omitted piecewise conditions (Equation (2), `main.tex`, line 141)**: The fourth branch is written as *"if $\varphi(0) + \lambda_1 < \varphi(1) + \lambda_2$ and $\varphi(0) + \lambda_3 \ge \varphi(1) + \lambda_4$"* (instead of $\le$), which overlaps with the fifth branch ($\varphi(0) + \lambda_1 < \varphi(1) + \lambda_2$ and $\varphi(0) + \lambda_3 > \varphi(1) + \lambda_4$) whenever $\varphi(0) + \lambda_3 > \varphi(1) + \lambda_4$ and omits the case $\varphi(0) + \lambda_3 < \varphi(1) + \lambda_4$.
2. **Failure of monotonicity for nonzero lag shifts (Equation (1))**: Even after correcting $\ge$ to $\le$ in the fourth branch, $\mu$ need not be monotone (nor continuous) whenever at least one lag shift is nonzero ($\lambda_1 - \lambda_2 \neq 0$ or $\lambda_3 - \lambda_4 \neq 0$, including cases where $\lambda_1 - \lambda_2 = \lambda_3 - \lambda_4 \neq 0$), because the switching boundary of the $\max$/$\min$ terms does not coincide with the zero locus $\varphi(1) - \varphi(0) = 0$ of $f$. Taking $\alpha_1 = 0$, $\alpha_2 = \tfrac{1}{2}$, $\alpha_3 = \tfrac{1}{2}$, $\alpha_4 = 0$, $\lambda_1 = -1$, $\lambda_2 = \lambda_3 = \lambda_4 = 0$, and $f(t) = t$ (which satisfies all stated hypotheses on $f$), the functions $\varphi_1 = (19/10, 1) \le (2, 1) = \varphi_2$ satisfy
   $$\mu(\varphi_1) = 1 > \frac{1}{2} = \mu(\varphi_2).$$

#### Lean Counterexamples and Amended Statement (`Papers/arxiv_1906_11205/TwoPointExamples.lean`)
- `exampleAlpha_fourth_fifth_overlap` and `exampleAlpha_zero_lags_lt`: witness the branch overlap and omitted case in `exampleAlpha`.
- `not_isNormedMonetaryRiskMeasure_exampleFunctional`: refutes the universal claim that `exampleFunctional` is always a normed monetary risk measure under the stated parameter constraints.
- **Formalization**: Setting $\lambda_1 = \lambda_2 = \lambda_3 = \lambda_4 = 0$ and correcting the fourth branch inequality yields a valid normed monetary risk measure for every admissible $(\alpha_1, \alpha_2, \alpha_3, \alpha_4)$ and $f$ (`isNormedMonetaryRiskMeasure_repairedExampleFunctional`), which suffices to construct an explicit injection from `[0, 1]` into `NormedMonetaryRiskMeasure Bool` (`not_countable_normedMonetaryRiskMeasure_bool`).

---

### 2. Sequential Diagonal Neighborhood Concentration (Section 2, Proposition 2.1)

#### Source Statement (`main.tex`, lines 250–271)
Proposition 2.1 asserts that if $X$ is a compactum and a sequence $\{\mu_n\} \subset O(X)$ converges to $\mu_0 \in O(X)$ in the pointwise convergence topology, then for every open neighborhood $U$ of the diagonal $\Delta(X) = \{(x, x) : x \in X\}$ in $X^2$, there exists $N$ such that for every $n \ge N$, there exists a $(\mu_0, \mu_n)$-admissible monetary risk measure $\mu_{0\,n} \in O(X^2)$ with $\operatorname{supp} \mu_{0\,n} \subset U$.

#### Note
Pointwise convergence $\mu_n \to \mu_0$ on $C(X)$ does not imply Vietoris convergence $\operatorname{supp} \mu_n \to \operatorname{supp} \mu_0$ (the support map is only lower semicontinuous in the Vietoris topology), nor does it prevent persistent off-diagonal mass in all couplings:
- On $X = [0, 1]$, the sequence $\mu_n = (1 - \tfrac{1}{n+2})\delta_0 + \tfrac{1}{n+2}\delta_1$ converges to $\mu_0 = \delta_0$ in the pointwise convergence topology on $O([0, 1])$, yet $(0, 1) \in \operatorname{supp} \xi$ for every $(\mu_0, \mu_n)$-admissible coupling $\xi$, so $\operatorname{supp} \xi \not\subset U := \{(x, y) \in [0, 1]^2 : |x - y| < \tfrac{1}{2}\}$ for all $n$.
- Even when $\operatorname{supp} \mu_n = \operatorname{supp} \mu_0$ for all $n$, the conclusion fails: taking $\mu_0 = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$ and $\mu_n = (\tfrac{1}{2} - \tfrac{1}{n+3})\delta_0 + (\tfrac{1}{2} + \tfrac{1}{n+3})\delta_1$ on $X = [0, 1]$, we have $\operatorname{supp} \mu_n = \{0, 1\} = \operatorname{supp} \mu_0$ for every $n$ and $\mu_n \to \mu_0$ pointwise, yet no $(\mu_0, \mu_n)$-admissible coupling is supported in $U$.

#### Lean Counterexamples and Amended Statement (`Papers/arxiv_1906_11205/Couplings.lean`)
- `mem_support_of_mem_admissible_dirac_zero` and `not_prop_diagneigh`: compiling counterexample on `unitInterval` refuting Proposition 2.1 as stated.
- `not_prop_diagneigh_constSupport`: stronger counterexample on `unitInterval` refuting Proposition 2.1 even under the additional assumption `∀ n, support (μ n) = support μ₀`.
- **Formalization**: Replacing pointwise convergence by sequential Strassen order convergence yields a valid theorem (`exists_admissible_support_subset_of_strassen`, proved via the Strassen coupling support theorem `exists_admissible_support_subset_dist_le`), and pointwise convergence suffices when restricted to Dirac sequences (`exists_admissible_support_subset_dirac`).

---

### 3. Topology Generated by $\rho_O$ and Triangle Inequality Proof Note (Section 3, Theorem 3.1 and Theorem 3.2)

#### Source Statements (`main.tex`, lines 308–323 and lines 343–360)
1. **Theorem 3.2 (`main.tex`, lines 343–360)**: Claims that the metric $\rho_O$ generates the pointwise convergence topology on $O(X)$.
2. **Theorem 3.1 Triangle Inequality Proof (`main.tex`, line 317)**: In proving the triangle inequality for $\rho_O$, line 317 writes
   $$\max_{(x_1, x_2) \in \operatorname{supp} \mu_{12}} \rho(x_1, x_2) = \max_{(x_1, x_2, x_3) \in \operatorname{supp} \mu_{123}} \rho(x_1, x_2)$$
   for a glued coupling $\mu_{123} \in O(X^3)$ with $O(\pi_{12}^{123})(\mu_{123}) = \mu_{12}$, implicitly assuming $\pi_{12}^{123}(\operatorname{supp} \mu_{123}) = \operatorname{supp} \mu_{12}$.

#### Discrepancies
1. **Non-equivalence of the $\rho_O$-metric topology and the pointwise convergence topology (Theorem 3.2)**:
   - The identity map $(O(X), \rho_O) \to (O(X), \text{pointwise})$ is always continuous (`continuous_toMeasure`), and on the Dirac subspace $\delta(X) \subset O(X)$ both topologies agree with the topology of $X$ (`isometry_dirac`, `isEmbedding_dirac_pointwise`).
   - However, the inverse map $(O(X), \text{pointwise}) \to (O(X), \rho_O)$ is discontinuous whenever $X$ has at least two distinct points. On $X = [0, 1]$, the sequence $\mu_n = (1 - \tfrac{1}{n+2})\delta_0 + \tfrac{1}{n+2}\delta_1$ converges pointwise to $\delta_0$ while $\rho_O(\delta_0, \mu_n) = 1$ for every $n$. On the discrete two-point space $X = \{0, 1\}$, $\rho_O(\mu_1, \mu_2) = 1$ for all $\mu_1 \neq \mu_2$, so $(O(\{0, 1\}), \rho_O)$ is discrete and non-compact, whereas $(O(\{0, 1\}), \text{pointwise})$ is compact.
2. **Support inclusion under pushforward in the triangle inequality proof (Theorem 3.1)**:
   - For a continuous map $f \colon Y \to Z$ and a nonlinear order-preserving functional $\nu \in O(Y)$, one always has $\operatorname{supp}(O(f)(\nu)) \subseteq f(\operatorname{supp} \nu)$ (`support_functorMap_subset`), but the reverse inclusion can fail (for example, on $Y = \{a, b, c\}$ with $f(a) = f(b) = 0, f(c) = 1$ and $\nu(\varphi) = \operatorname{median}(\varphi(a), \varphi(b), \varphi(c))$, one has $O(f)(\nu) = \delta_0$ with support $\{0\}$, whereas $\operatorname{supp} \nu = \{a, b, c\}$ and $f(\operatorname{supp} \nu) = \{0, 1\}$).
   - Despite this gap in the intermediate support equality on line 317, **Theorem 3.1 itself is completely true**: $\rho_O$ is a genuine metric on $O(X)$ extending $\rho$ on $X$.

#### Lean Counterexamples and Amended Statements (`Papers/arxiv_1906_11205/CouplingMetric.lean`)
- `continuous_toMeasure`: proves that $(O(X), \rho_O)$ maps continuously onto $(O(X), \text{pointwise})$.
- `couplingDist_dirac_convexComb_unitInterval` and `not_continuous_ofMeasure_unitInterval`: compiling counterexample proving discontinuity of the pointwise-to-$\rho_O$ map on `unitInterval`.
- `couplingDist_bool_eq_one_of_ne` and `not_compactSpace_couplingMetricSpace_bool`: compiling counterexample showing that `(O(Bool), ρ_O)` is discrete and non-compact.
- `couplingDist_le_iff_strassen`, `couplingDist_triangle`, `instMetricSpaceCouplingMetricSpace`, and `isometry_dirac`: full proof of Theorem 3.1 via Strassen order duality and Lipschitz envelopes.

## Source & Attribution

- **Title**: *On a metric on the space of monetary risk measures*
- **Author(s)**: Sh. A. Ayupov, A. A. Zaitov
- **Copyright**: Copyright © 2019 Sh. A. Ayupov, A. A. Zaitov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.11205 (`arXiv:1906.11205v1`); arXiv math.GN (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All results are formalized in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Core metric and functorial theory (proved unconditionally)**:
  - Monetary and normed monetary risk measures on $C(X, \mathbb{R})$ (Definition 1.1), forming the compact Hausdorff lattice $O(X)$ under the pointwise convergence topology, together with $O$-convexity and binary intersection stability (Proposition 1.1).
  - $A$-subspace Hahn–Banach extension for normed monetary risk measures, functorial preservation of surjections and topological embeddings under $O(f)$, closed concentration, Radul's restriction characterization, minimal closed support $\operatorname{supp} \mu$, and support-preserving equivalence (Proposition 1.2).
  - Nonemptiness of the coupling set $\Lambda(\mu_1, \mu_2)$ on $X^2$ (Theorem 2.1) and triple gluing on $X^3$ over a shared marginal (Corollary 2.1).
  - Well-definedness and infimum attainment (Equation (4) and Proposition 3.1) for the coupling distance $\rho_O(\mu_1, \mu_2) = \inf \{ \max_{(x, y) \in \operatorname{supp} \xi} \rho(x, y) : \xi \in \Lambda(\mu_1, \mu_2) \}$, full metric space axioms on $(O(X), \rho_O)$ and isometric extension of $(X, \rho)$ via Dirac measures $\delta_x$ (Theorem 3.1, with the triangle inequality established via Strassen order duality and Lipschitz envelopes), and diameter equality $\operatorname{diam}(O(X), \rho_O) = \operatorname{diam}(X, \rho)$ (Proposition 3.2).
- **Source discrepancies with compiling counterexamples and amended formulations**:
  - Three statements in `arXiv:1906.11205v1` (Example 1.1 Equations (1)–(2), Proposition 2.1, and Theorem 3.2) do not hold in full generality as stated. Each is shown not to hold as stated by compiling Lean counterexamples on standard compact spaces (`unitInterval` and `Bool`) and paired with a proved amended formulation in `## Formalization Notes`.

## Module Map

| Paper Section | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_1906_11205/Umbrella.lean`](Papers/arxiv_1906_11205/Umbrella.lean) | Re-exports all five paper modules under `Papers.arxiv_1906_11205` |
| Section 1 (Foundations & $O$-convexity) | [`Papers/arxiv_1906_11205/Defs.lean`](Papers/arxiv_1906_11205/Defs.lean) | `IsMonetaryRiskMeasure`, `IsNormedMonetaryRiskMeasure`, `NormedMonetaryRiskMeasure` (`O(X)`), `Lattice`, `TopologicalSpace`, `T2Space`, `CompactSpace`, `dirac`, `convexComb`, `IsOConvex`, `IsOConvex.inter`, `functorMap`, `isOConvex_preimage_functorMap` |
| Section 1 (Extension & Support) | [`Papers/arxiv_1906_11205/SupportAndExtension.lean`](Papers/arxiv_1906_11205/SupportAndExtension.lean) | `IsASubspace`, `hahnBanachExtension`, `exists_extension_of_isASubspace`, `functorMap_surjective_of_surjective`, `isEmbedding_functorMap_of_isEmbedding`, `IsConcentratedOn`, `isConcentratedOn_iff_eqOn`, `support`, `isConcentratedOn_support`, `support_nonempty`, `support_dirac`, `restrictToSupport`, `support_equiv_iff` |
| Section 1 (Two-Point Example) | [`Papers/arxiv_1906_11205/TwoPointExamples.lean`](Papers/arxiv_1906_11205/TwoPointExamples.lean) | `exampleAlpha`, `exampleFunctional`, branch-overlap & non-monotonicity counterexamples (`exampleAlpha_fourth_fifth_overlap`, `not_isNormedMonetaryRiskMeasure_exampleFunctional`), repaired zero-lag family (`isNormedMonetaryRiskMeasure_repairedExampleFunctional`), and uncountability (`not_countable_normedMonetaryRiskMeasure_bool`) |
| Section 2 (Couplings & Gluing) | [`Papers/arxiv_1906_11205/Couplings.lean`](Papers/arxiv_1906_11205/Couplings.lean) | `admissibleRiskMeasures`, `isOConvex_admissibleRiskMeasures`, `isCompact_admissibleRiskMeasures`, `nonempty_admissibleRiskMeasures`, `exists_gluing_riskMeasure`, `exists_admissible_support_subset_dist_le`, `exists_admissible_support_subset_of_strassen`, `exists_admissible_support_subset_dirac`, `not_prop_diagneigh`, `not_prop_diagneigh_constSupport` |
| Section 3 (Coupling Metric $\rho_O$) | [`Papers/arxiv_1906_11205/CouplingMetric.lean`](Papers/arxiv_1906_11205/CouplingMetric.lean) | `couplingMaxDist`, `couplingDist`, `exists_admissible_couplingDist_eq`, `couplingDist_le_iff_strassen`, `CouplingMetricSpace`, `instMetricSpaceCouplingMetricSpace`, `isometry_dirac`, `diam_couplingMetricSpace_eq`, `continuous_toMeasure`, `not_continuous_ofMeasure_unitInterval`, `not_compactSpace_couplingMetricSpace_bool`, `couplingDist_dirac_convexComb_scale` |
| Formalization notes & Repairs | `## Formalization Notes` | Statement discrepancies, counterexample witnesses, and amended theorems |
