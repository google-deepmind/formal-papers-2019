# Formalization of `arXiv:1911.03445v3` (Eilertsen & Schnell, 2020)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified algebraic and sign discrepancies observed in the compiled source
manuscript `sm_6-preprint.tex` (`arXiv:1911.03445v3`, Justin
Eilertsen and Santiago Schnell, *"The Quasi-Steady-State Approximations revisited: Timescales, small
parameters, singularities, and normal forms in enzyme kinetic"*). Every item is accompanied by a
Lean 4 counterexample on genuine kinetic parameters / trajectories and an amended theorem in
`Papers/arxiv_1911_03445/Errata.lean` (as well as the corresponding module where the amended form
is used).

1. **Eqs. (34)–(35) (Section 2.5): omitted $k_2$ factor in printed $t_P$ and $\varepsilon_T$**
   - **Compiled source (`arXiv:1911.03445v3`)**: Eq. (34) writes
     $$t_P = \frac{|\Delta p|}{\max |k_2 c_0(p)|} = \frac{2 s_0}{(e_0 + K_M + s_0) - \sqrt{(e_0 + K_M + s_0)^2 - 4 e_0 s_0}} = \frac{s_0}{\lambda},$$
     and Eq. (35) writes $\varepsilon_T \equiv t_C^* / t_P = \lambda / (s_0 k_1 \sqrt{\Delta(0)})$, dropping $k_2$ from the denominator $\max |k_2 c_0(p)| = k_2 \lambda$.
   - **Note**: Without $k_2$, $t_P$ is dimensionless rather than a timescale and $\varepsilon_T$ violates the paper's bounds $\varepsilon_T \le \varepsilon_D$, $\varepsilon_T < \varepsilon_{SS}$, and $\varepsilon_T \le \nu$.
   - **Counterexample and formalization**: `erratum_tzafriri_printed_counterexample_and_repair` in `Errata.lean` constructs `MMParams` with $k_1 = k_2 = 1/100$, $k_{-1} = 0$, $e_0 = s_0 = 1$, where the printed $\varepsilon_T$ exceeds $1$ while $\varepsilon_D, \varepsilon_{SS}, \nu \le 1$; `Basic.lean` (`MMParams.tP`, `MMParams.epsT`, `MMParams.epsT_le_epsD`) and `ScalingGSPT.lean` (`MMParams.epsT_lt_epsSS`, `MMParams.epsT_le_nu`) carry the factor $k_2$.

2. **Eqs. (49)–(50) (Section 3.3): missing $\varepsilon_{SS}$ in the invariance equation and $2\varepsilon$ denominator discrepancy**
   - **Compiled source (`arXiv:1911.03445v3`)**: Eq. (49) writes $g(\mathcal{M}^{\tilde{\nu}}, \bar{s}) = D_{\bar{s}} \mathcal{M}^{\tilde{\nu}} f(\mathcal{M}^{\tilde{\nu}}, \bar{s})$ without the factor $\varepsilon_{SS}$ multiplying the right-hand side from Eqs. (17a)–(17b) and Eqs. (18a)–(18b). Eq. (50) prints the denominator $((\bar{s}-1)^2 \theta^2 + (2\bar{s} - 2\varepsilon - 1)\theta + \varepsilon + 1)$ instead of $((\bar{s}-1)^2 \theta^2 + (2\bar{s} - \frac{e_0}{K_S + s_0} - 2)\theta + \frac{e_0}{K_S + s_0} + 1)$ obtained by translating the dimensional drift Eq. (51).
   - **Note**: Expanding $\mathcal{M}^{\tilde{\nu}}(\bar{s}) = \mathcal{M}_0(\bar{s}) + \tilde{\nu} \mathcal{M}_1(\bar{s}) + \mathcal{O}(\tilde{\nu}^2)$ around the $s$-nullcline $\mathcal{M}_0(\bar{s}) = \bar{s}/(\alpha\beta + \mu\bar{s})$, the true invariance equation $g = \varepsilon_{SS} D_{\bar{s}}\mathcal{M} \cdot f$ yields the exact dimensionless slow drift translating Eq. (51), whereas Eq. (49)'s unscaled equation ($g = D_{\bar{s}}\mathcal{M} \cdot f$) agrees with Eq. (51) at $\bar{s} > 0$ if and only if $\varepsilon_{SS} = 1$. At $k_1 = k_{-1} = k_2 = e_0 = s_0 = 1$ (where $\varepsilon_{SS} = 1/3 \neq 1$) and $\bar{s} = 1$, the first-order $\tilde{\nu}$-expansion of Eq. (49) yields $-2/7$ and Eq. (50)'s printed formula evaluates to $-1/3$ for every $\varepsilon \in \mathbb{R}$, whereas the true invariance equation and Eq. (51) both yield $-2/5$.
   - **Counterexample and formalization**: `extendedQSSA_invariance_first_order` and `erratum_skappa_counterexample_and_repair` in `Errata.lean`, and `MMParams.extendedQSSASlowDrift_eq_dimless` in `ScalingGSPT.lean`.

3. **Section 3.3 (following Eq. (55)): printed dimensional coordinate $s = (2 - \sqrt{2}) s_0$ at $\sigma = 1$**
   - **Compiled source (`arXiv:1911.03445v3`)**: After obtaining $\bar{c} \approx 2 - \sqrt{2}$ and $\bar{s} \approx \sqrt{2} - 1$ at $\sigma = 1$ immediately following Eq. (55), the subsequent sentence writes $c \approx (2 - \sqrt{2}) s_0$ and $s = (2 - \sqrt{2}) s_0$.
   - **Note**: From $\bar{s}^* = 1 - \bar{c}^* = \sqrt{2} - 1$ (preserving $\bar{s} + \bar{c} = 1$ in Eq. (53)), the dimensional substrate coordinate is $(\sqrt{2} - 1) s_0$, not $(2 - \sqrt{2}) s_0$.
   - **Counterexample and formalization**: `erratum_riccatiBase_line936_counterexample_and_repair` in `Errata.lean` and `MMParams.riccatiBase_at_sigma_one` in `ScalingGSPT.lean`.

4. **Eqs. (65a)–(65b) (Section 4.2): reversed signs on linear $c$ terms**
   - **Compiled source (`arXiv:1911.03445v3`)**: Prints $\dot{s} = -\varepsilon k_1^\star (e_0 - c) s - k_{-1} c$ and $\dot{c} = \varepsilon k_1^\star (e_0 - c) s + (k_{-1} + k_2) c$.
   - **Note**: Rewriting Eqs. (5a)–(5b) with $k_1 = \varepsilon k_1^\star$ requires $+k_{-1} c$ and $-(k_{-1} + k_2) c$. The printed signs violate total-substrate conservation ($\dot{s} + \dot{c} + k_2 c = 2 k_2 c \neq 0$ for $c > 0$), admit exponentially blowing-up solutions with negative $s(t)$ at $\varepsilon = 0$, and give positive transverse eigenvalue $+(k_{-1} + k_2) > 0$ on $c = 0$.
   - **Counterexample and formalization**: `erratum_ns1_ns2_counterexample_and_repair` in `Errata.lean`; `MMParams.sQSSAK1Field` and `MMParams.isNormallyHyperbolicEquilSet_sQSSAK1` in `TikhonovFenichel.lean`.

5. **Eq. (119) (Section 6.1): spurious $k_1$ factor in $\lambda - \min h^+(p)$**
   - **Compiled source (`arXiv:1911.03445v3`)**: Prints $\max c - h^+(p) \le \lambda - \min h^+(p) = -k_1 (e_0 + K_M - \lambda)$.
   - **Note**: Since $h^+(p)$ is decreasing on $[0, s_0]$ with $\min_{p \in [0, s_0]} h^+(p) = h^+(s_0) = e_0 + K_M$, the difference $\lambda - h^+(s_0)$ is $-(e_0 + K_M - \lambda)$ without $k_1$ (the factor $k_1$ sits outside $c - h^+(p)$ in Eq. (118c)). For $k_1 = k_2 = 10$, $k_{-1} = 0$, $e_0 = s_0 = 1$, $c(0) - h^+(p(0)) = -h^+(0) > -k_1 (e_0 + K_M - \lambda)$ along the unique standard assay trajectory.
   - **Counterexample and formalization**: `erratum_up_line1619_counterexample_and_repair` in `Errata.lean` and `IsStandardAssayTrajectory.tQSSA_nullcline_energy_bound` in `EnergyBounds.lean`.

6. **Eq. (A.26) (Appendix A.3): retained factor of $2$ in the inhomogeneous term**
   - **Compiled source (`arXiv:1911.03445v3`)**: Multiplying Eq. (A.23) ($\frac{1}{2}\dot{z^2} \le -\frac{\zeta}{\varepsilon} z^2 + |z| M_h M_x$) by $2$ using Eq. (A.25) yields $\dot{z^2} \le -\frac{\zeta}{\varepsilon} z^2 + \varepsilon (M_h M_x)^2 / \zeta$, whereas Eq. (A.26) prints $\varepsilon (M_h M_x)^2 / (2\zeta)$.
   - **Note**: For $x(T) = T$, $y(T) = T - 1$, $h_0(x) = x$, $g(x, y) = -(y - x)$, $\varepsilon = \zeta = M_h = M_x = 1$ (satisfying every hypothesis of Appendix A.3), $z(T) \equiv -1$ has $\frac{\mathrm{d}(z^2)}{\mathrm{d}T}(0) = 0 > -1/2$.
   - **Counterexample and formalization**: `erratum_gronwall_line1905_counterexample_and_repair` in `Errata.lean` and `slowlyVaryingLyapunov_bound` in `EnergyBounds.lean`.

## Source & Attribution

- **Title**: *The Quasi-Steady-State Approximations revisited: Timescales, small parameters, singularities, and normal forms in enzyme kinetic*
- **Author(s)**: Justin Eilertsen, Santiago Schnell
- **Copyright**: Copyright © 2019 Justin Eilertsen, Santiago Schnell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.03445 (`arXiv:1911.03445`, version `arXiv:1911.03445v3`, staged manuscript `sm_6-preprint.tex`); DOI: https://doi.org/10.1016/j.mbs.2020.108339; Mathematical Biosciences, Volume 325, July 2020, 108339
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical definitions, parameter hierarchies, mass-action ODE models, geometric singular perturbation analyses, Tikhonov--Fenichel parameter reductions, transcritical normal-form calculations, and slowly-varying Lyapunov energy bounds of `arXiv:1911.03445v3` (Sections 2.1--2.5, 3.1--3.3, 4.1--4.3, 5.1--5.3, 6.1--6.2, and Appendices A.1--A.5).

* **Omitted material**: Numerical integration plots (Figures 1--10) and qualitative outlook commentary in Section 1 and Section 7 are not formalized.
* **Formalization notes**: Six verified algebraic/sign discrepancies in the compiled source `sm_6-preprint.tex` (`arXiv:1911.03445v3`) are documented with counterexamples and amended theorems in `## Formalization Notes` and `Errata.lean`.

## Axioms

All declarations in `Papers.arxiv_1911_03445` are verified with zero `sorry`, zero custom axioms, and zero megatheorem axioms, depending only on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`). The cited Fenichel persistence theorem (Section 4.1, Theorem 1) is instantiated from the fully proved `PaperLib.Dynamics.Flow.Fenichel.Persistence` development.

## Module Structure

| Module | Paper Sections | Main Formalized Content |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_1911_03445/Basic.lean) | Sec. 2.1--2.5, 5.2--5.3, 6.1--6.2, App. A.4--A.5 | `MMParams`, timescales, nullclines $h^\mp$, hierarchy $\varepsilon_T \le \varepsilon_D \le \varepsilon_L \le \eta$, tightening $\theta$, $K_M \to 0^+$ singular limits |
| [`MassActionDynamics.lean`](Papers/arxiv_1911_03445/MassActionDynamics.lean) | Sec. 1, 2.1, 2.5, App. A.4 | `ODE.michaelisMentenNetwork` connection, $(s,c,p)$ and $(p,c)$ trajectories, conservation, global well-posedness, $c(t) \le \lambda$ |
| [`ScalingGSPT.lean`](Papers/arxiv_1911_03445/ScalingGSPT.lean) | Sec. 2.1--2.5, 3.1--3.3 | Initial layer, dimensionless scalings, sQSSA normal hyperbolicity & Fenichel persistence, extended QSSA invariance & Riccati base points |
| [`TikhonovFenichel.lean`](Papers/arxiv_1911_03445/TikhonovFenichel.lean) | Sec. 4.1--4.3, 5.1 | TFP normal hyperbolicity & persistence (`rQSSASPField`, `sQSSAK1Field`, `sQSSASPDimlessField`), rQSSA $(\bar{p},\hat{c})$ persistence, transcritical singularity & normal form |
| [`EnergyBounds.lean`](Papers/arxiv_1911_03445/EnergyBounds.lean) | Sec. 4.3, 5.3, 6.1--6.2, App. A.1--A.5 | General slowly-varying Lyapunov bounds; sQSSA, rQSSA, tQSSA, tightened tQSSA, and practical tQSSA energy estimates |
| [`Errata.lean`](Papers/arxiv_1911_03445/Errata.lean) | Eqs. (34)–(35), (49)–(50), Sec. 3.3, Eqs. (65a)–(65b), (119), (A.26) | Counterexamples and amended theorems for all six verified compiled-source discrepancies |
