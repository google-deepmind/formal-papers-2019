# Joint Power and Blocklength Optimization for URLLC in a Factory Automation Scenario

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Joint Power and Blocklength Optimization for URLLC in a Factory Automation Scenario*
- **Author(s)**: Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, Arumugam Nallanathan
- **Copyright**: Copyright © 2019 Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, Arumugam Nallanathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.13050 (`arXiv:1911.13050v1`); arXiv eess.SP (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the finite-blocklength ultra-reliable and
low-latency communication (URLLC) joint transmit-power and blocklength optimization theory from
Hong Ren, Cunhua Pan, Yansha Deng, Maged Elkashlan, and Arumugam Nallanathan, *Joint Power and
Blocklength Optimization for URLLC in a Factory Automation Scenario* (`arXiv:1911.13050v1`).

All declarations live inside `namespace Papers.arxiv_1911_13050` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `InformationTheory` and
`ProbabilityTheory` carriers (`InformationTheory.channelDispersion`,
`InformationTheory.fblNormalArgScalar`, `InformationTheory.fblDecodingError`,
`ProbabilityTheory.gaussianQ`, and `(ProbabilityTheory.gaussianReal 0 1).quantile`).

## Module Map

- [`Basic.lean`](Papers/arxiv_1911_13050/Basic.lean) — Section II & Section III.A preliminaries: normalized channel gains, normal-approximation rate and decoding error probability, strict SNR monotonicity, unique SNR/power inversion, Gaussian quantile inversion, high-SNR ($V \approx 1$) power inversion, the blocklength energy-cost function $g(m) = (m/h)(2^{D/m} - 1)$, and finite-step stabilization of bounded monotone integer sequences.
- [`Oma.lean`](Papers/arxiv_1911_13050/Oma.lean) — Section III.A (two-device OMA): feasibility and global optimality predicates, Lemma 1 (tightness of robot error and total energy constraints at optimality), coupled integer blocklength bounds and exact Algorithm 1 search reduction, and Theorem 1 (strict concavity of the high-SNR objective $\tilde{g}(m_2)$ and endpoint optimality trichotomy).
- [`Noma.lean`](Papers/arxiv_1911_13050/Noma.lean) — Section III.B (two-device NOMA): SIC and direct-decoding error probabilities, total energy tightness at optimality, transmit-power bounds for $p_1$, Theorem 2 (tightness of the average robot decoding error constraint $\bar{\varepsilon}_1 = \varepsilon_1^{\max}$), and exact one-dimensional line-search reduction.
- [`Relay.lean`](Papers/arxiv_1911_13050/Relay.lean) — Section III.C (relay-assisted decode-and-forward): two-phase decoding error model, total energy tightness at optimality, constructive global optimum with strict robot reliability inequality $\varepsilon_1(p_s^\star) < \varepsilon_1^{\max}$, coupled power and blocklength bounds, and exact Algorithm 2 search reduction.
- [`CNoma.lean`](Papers/arxiv_1911_13050/CNoma.lean) — Section III.D (cooperative NOMA): combined direct and relay decoding error probabilities, tightness of total energy and average robot error constraints at optimality, coupled power and blocklength bounds, and exact Algorithm 3 search reduction.
- [`CNomaRemark.lean`](Papers/arxiv_1911_13050/CNomaRemark.lean) — Section III.D Remark: Gaussian tail composition inequality $Q((x+y)/\sqrt{2}) \le Q(x)(1 - Q(y)) + Q(y)^2$, Phase-1 error comparison, and strict inclusion of the C-NOMA feasible region inside the relay-assisted feasible region.
- [`MultiDeviceOma.lean`](Papers/arxiv_1911_13050/MultiDeviceOma.lean) — Section IV ($K$-device OMA): constraint tightness at optimality, Theorem 3 (strict convexity of $g_k(m_k)$ on $(0, s_+^2)$ and repaired monotonicity under $g_k'(m_k) \le 0$), coupled iterative blocklength bounds, Lagrangian partial derivative and KKT characterization, dual antitonicity, and greedy integer rounding feasibility.
- [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) — Joint non-vacuity witnesses for all five resource-allocation problems on non-degenerate channel parameters and formal counterexamples for the five discrepancies documented in [Formalization Notes](#formalization-notes).

## Scope & Assumptions

- All analytical results in Sections II–IV of `arXiv:1911.13050v1` are formalized with complete proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without `sorry`.
- Standard physical non-degeneracy assumptions tacit in the paper's derivations (positive channel gains $h_k > 0$, positive payload $D > 0$, reliability thresholds $\varepsilon_k^{\max} \in (0, 1)$ or $(0, 1/2)$ when inverting $Q$, and $K \ge 2$ devices in Section IV) are stated explicitly as theorem hypotheses.
- Empirical simulation plots (Section V, Figs. 2–8) are numerical evaluations rather than mathematical theorems and are not formalized.
- Five mathematical discrepancies in `arXiv:1911.13050v1` (an omitted $1/h_1$ factor in Eqs. (10)–(11), an infeasible power specialization in Remark Eq. (56), strict slackness of $\sum_{k=1}^K m_k \le M$ at optimality in Eq. (57d), non-monotonicity of $g_k(m_k)$ on the upper end of $(0, s_+^2)$ in Theorem 3, and a sign typo in the partial Lagrangian Eq. (68)) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records mathematical discrepancies identified in Hong Ren, Cunhua Pan, Yansha Deng,
Maged Elkashlan, and Arumugam Nallanathan, *Joint Power and Blocklength Optimization for URLLC in
a Factory Automation Scenario* (`arXiv:1911.13050v1`), together with their formal counterexamples
in [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) and corrected statements in the
corresponding modules.

1. **Omitted $1/h_1$ factor in the derivatives of $g(m_1)$ (Section III.A, Eqs. (10)–(11), lines 213–215)**
   - **Printed statement**: For $g(m_1) = \frac{m_1}{h_1}(2^{D/m_1} - 1)$, Eqs. (10)–(11) print the first and second derivatives without the $1/h_1$ factor:
     $$g'(m_1) = 2^{D/m_1} - 1 - \frac{D \ln 2}{m_1} 2^{D/m_1}, \qquad g''(m_1) = \frac{(D \ln 2)^2}{m_1^3} 2^{D/m_1}.$$
   - **Correction and counterexample**: Both derivatives retain the multiplicative factor $1/h_1 > 0$ (which leaves the signs of $g'$ and $g''$ unchanged for $h_1 > 0$). Formalized with exact $1/h_1$ factors in [`Basic.lean`](Papers/arxiv_1911_13050/Basic.lean) (`hasDerivAt_energyCost`, `hasDerivAt_deriv_energyCost`) and refuted without $1/h_1$ at $h_1 = 2, D = 1, m_1 = 1$ in [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) (`erratum1_missing_channel_gain_in_energyCost_derivs`).

2. **Infeasible specific power assignment in the C-NOMA vs. relay remark (Section III.D Remark, Eq. (56), lines 726–730)**
   - **Printed statement**: To illustrate that the feasible region of C-NOMA is smaller than that of the relay-assisted transmission scheme, Eq. (56) sets
     $$p_2 = \frac{1}{h_2}\left(2^{D/m_1} - 1\right), \qquad p_1 = \frac{1}{h_1}\left(2^{2D/m_1} - 1\right) - \frac{1}{h_2}\left(2^{D/m_1} - 1\right),$$
     and $p_s = p_1 + p_2 = (2^{2D/m_1} - 1)/h_1$.
   - **Correction and counterexample**: At $p_s = (2^{2D/m_1} - 1)/h_1$, the Phase-1 SNR at the robot is $\gamma_1^{\mathrm{relay}} = p_s h_1 = 2^{2D/m_1} - 1$, which makes the normal-approximation argument $f(\gamma_1^{\mathrm{relay}}, m_1, 2D)$ equal to $0$ and therefore yields $\varepsilon_1^{\mathrm{relay}} = Q(0) = 1/2 > \varepsilon_1^{\max}$ for all realistic URLLC thresholds $\varepsilon_1^{\max} < 1/2$; moreover, whenever $h_1 / h_2 \ge 2^{D/m_1} + 1$, $p_1 = p_s - p_2 \le 0$. Formalized at $h_1 = 4, h_2 = 1, D = 1, m_1 = 1$ in [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) (`erratum2_relay_remark_eq56_infeasible`). Note that the general strict-inclusion theorem itself holds unconditionally by setting $p_s = p_1 + p_2$ directly for any C-NOMA feasible $(p_1, p_2, p_r, m_1, m_2)$ when $\varepsilon_1^{\max} \le 1/2$, as proved in [`CNomaRemark.lean`](Papers/arxiv_1911_13050/CNomaRemark.lean) (`cnomaFeasible_implies_relayFeasible`, `relayFeasible_strictly_larger_than_cnoma`).

3. **Blocklength sum constraint $\sum_{k=1}^K m_k \le M$ can be strictly slack at optimality (Section IV.B, Problem (57), constraint (57d), line 751)**
   - **Printed statement**: Section IV.B states that constraint (57d) ($\sum_{k=1}^K m_k \le M$) of Problem (57) holds with equality at the optimal solution (yielding Problem (59)).
   - **Correction and counterexample**: Because the finite-blocklength dispersion rate penalty scales as $O(1/\sqrt{m_k})$ while increasing $m_k$ under a fixed energy budget lowers the transmit power $p_k = E_k / m_k$, allocating excess blocklength can reduce the normal-approximation argument $f(\gamma_k, m_k, D)$ and worsen reliability, so the global optimum can satisfy $\sum_{k=1}^K m_k < M$ strictly. Formalized for $K = 2, h = (101/100, 1), D = 1, E_{\mathrm{tot}} = 74, \varepsilon^{\max} = (10^{-6}, 10^{-6}), M = 8000$ (satisfying $h_1 > h_2 > 0$) in [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) (`erratum3_multiOma_blocklength_sum_strict_inequality`), where $m = (16, 16)$ ($m_1 + m_2 = 32 < 8000$) with $p = (23/10, 93/40)$ strictly outperforms every feasible allocation with $m'_1 + m'_2 = 8000$.

4. **Non-monotonicity of $g(m_k)$ on the full convexity interval $(0, s_+^2)$ (Theorem 3, Section IV.C, line 771; Appendix D, lines 1091–1094)**
   - **Printed statement**: Theorem 3 asserts that $g(m_k) = \frac{m_k}{h_k}(2^{D/m_k + A_k/\sqrt{m_k}} - 1)$ is monotonically decreasing on the entire interval $(0, s_+^2)$ on which $g''(m_k) > 0$.
   - **Correction and counterexample**: Because $g(m_k) \sim \frac{A_k \ln 2}{h_k}\sqrt{m_k} \to +\infty$ as $m_k \to +\infty$, $g'(m_k)$ changes sign from negative to positive before reaching $s_+^2$. Formalized at $h = 1, D = 1, A = 12$ in [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) (`erratum4_theorem3_energy_not_monotone_on_convex_interval`), where $0 < 25 < 36 < s_+^2$ yet $g(25) < g(36)$. The repaired monotonicity result on $(0, m_{\max}]$ whenever $0 < m_{\max} \le s_+^2$ and $g'(m_{\max}) \le 0$ is proved in [`MultiDeviceOma.lean`](Papers/arxiv_1911_13050/MultiDeviceOma.lean) (`strictAntiOn_multiOmaDeviceEnergy_of_deriv_nonpos`, `strictAntiOn_multiOmaDeviceEnergy_of_rate_bound`).

5. **Sign typo in the partial Lagrangian for Problem (67) (Section IV.D, Eq. (68), line 824)**
   - **Printed statement**: Eq. (68) prints the partial Lagrangian for constraint $\sum_{k=1}^{K-1} m_k = M - m_K$ as
     $$\mathcal{L}(\mathbf{m}, \lambda) = \sum_{k=1}^{K-1} g_k(m_k) + \lambda\left(\sum_{k=1}^{K-1} m_k - M - m_K\right).$$
   - **Correction and counterexample**: Subtracting $M - m_K$ yields $-M + m_K$ rather than $-M - m_K$. Formalized with the corrected sign in [`MultiDeviceOma.lean`](Papers/arxiv_1911_13050/MultiDeviceOma.lean) (`multiOmaLagrangian`) and compared against the printed expression (which is smaller by $2\lambda m_K > 0$ for all $\lambda > 0, m_K \ge 1$) in [`ErrataCounterexamples.lean`](Papers/arxiv_1911_13050/ErrataCounterexamples.lean) (`erratum5_multiOma_lagrangian_sign_typo`).
