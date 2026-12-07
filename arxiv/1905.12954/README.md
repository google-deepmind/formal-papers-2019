# Formalization of `arXiv:1905.12954v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Davide Pradovera, *Interpolatory rational model order reduction of parametric problems
lacking uniform inf-sup stability* (`arXiv:1905.12954v2`, `RMOR.tex`; v1 submitted 2019-05-30,
v2 revised 2020-02-28, published in *SIAM J. Numer. Anal.* (2020), 58(4):2265–2293).

Note on compiled numbering: `RMOR_shared.tex` shares a single counter across `definition`,
`theorem`, `lemma`, `proposition`, `corollary`, `remark`, and `assumption` environments, so the
compiled numbering in `RMOR.tex` is Definition 1, Theorem 2 (Fejér points), Remark 3,
Assumption 4, Lemma 5, Lemma 6, Lemma 7, Theorem 8, Theorem 9, Theorem 10, Theorem 11,
Lemma 12, Theorem 13, Theorem 14, and Lemma 15 (Appendix A).

Each entry below records the exact compiled source location, a concise mathematical explanation, a
compiling Lean counterexample (in `Papers/arxiv_1905_12954/Counterexamples.lean`,
`Papers/arxiv_1905_12954/VariableDegreeCounterexamples.lean`, or
`Papers/arxiv_1905_12954/CenterAtPoleCounterexample.lean`) satisfying all standing and remaining
hypotheses of the stated result, and the corresponding sharp amended theorem in
`namespace Papers.arxiv_1905_12954`.

---

### Discrepancy 1 — Linear independence of the first $N$ residues in Theorems 13 and 14

1. **Source location**:
   - `RMOR.tex` (`arXiv:1905.12954v2`), Section 3.4: Theorem 13 (lines 568–578) and Theorem 14
     (lines 588–594).
2. **Mathematical explanation**:
   When residue orthogonality is removed and only $\sum_{\lambda \in \Lambda} \|v_\lambda\|_V < \infty$
   is assumed, nonvanishing ($v_{\lambda_j} \neq 0$) alone does not imply that the first $N$
   residues $\{v_{\lambda_1}, \dots, v_{\lambda_N}\}$ are linearly independent. When they are
   linearly dependent, the target operator
   $Q \mapsto \sum_{j=1}^N (Q(\lambda_j)/\omega^{\Xi_S}(\lambda_j)) v_{\lambda_j}$ has a
   nontrivial kernel inside $\mathbb{P}_N(\mathbb{C})$ containing polynomials that do not vanish at
   $\lambda_1, \dots, \lambda_N$, producing exact minimizers ($j^{\Xi_S}(Q_S) = 0$) whose roots
   diverge to $\infty$ and whose rational interpolants fail to converge to $u$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1905_12954/Counterexamples.lean`):
   - `counterexample_nonorthogonal_linearly_dependent_residues`: on
     $V = \ell^2(\mathbb{N}, \mathbb{C})$, $K = \overline{B}(0,1)$, Fejér points $\Xi_S$,
     monomial norm at $0$, $N = 2$, poles $\lambda_0 = 0$, $\lambda_1 = 1/2$,
     $\lambda_{n+2} = n + 2$, and nonzero norm-summable linearly dependent residues $v_0 = e_0$,
     $v_1 = -e_0$, $v_{n+2} = 0$, the normalized minimal denominators
     $Q_S(X) \propto 1 - 2 \cdot (1/2)^S X$ satisfy $j^{\Xi_S}(Q_S) = 0$ for all $S \ge 3$, while
     $|Q_S(0)| \ge 1/2$, $\mathrm{minRootDist}(Q_S, 0) \ge 2$ (unique root $2^{S-1} \to \infty$),
     and $\|u(1/4) - r_S(1/4)\|_V \ge 1$ (converging to $8$) at $\mu = 1/4 \in K \setminus \Lambda$.
4. **Sharp amended theorems** (`NonOrthogonalConvergence.lean`):
   - `eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm`,
     `eval_minimalDenom_eventually_le_of_summable_norm`,
     `poles_minimalDenom_eventually_le_of_summable_norm`, and
     `error_minimalRationalInterpolant_eventually_le_of_summable_norm`, adding the sharp hypothesis
     `LinearIndependent ℂ (fun j : Fin N ↦ v j.1)` (generalized to any complex Banach space $V$).

---

### Discrepancy 2 — Strict potential separation $\Phi_K(\lambda_N) < \Phi_K(\lambda_{N+1})$ in fixed-degree pole localization and error convergence (Theorems 8, 10, 13, and 14)

1. **Source location**:
   - `RMOR.tex` (`arXiv:1905.12954v2`), Section 3.1 (Eq. (11), lines 179–183), Section 3.2
     (Theorem 8, lines 311–327), Section 3.3 (Theorem 10, lines 409–436), and Section 3.4
     (Theorem 13 and Theorem 14, lines 568–598).
2. **Mathematical explanation**:
   The ordering $\Phi_K(\lambda_1) \le \Phi_K(\lambda_2) \le \dots$ together with
   $\Phi_K(\lambda_{N+1}) > \mathrm{Cap}(K)$ allows a tie $\Phi_K(\lambda_N) = \Phi_K(\lambda_{N+1})$.
   When $\Phi_K(\lambda_N) = \Phi_K(\lambda_{N+1})$, the ratio
   $\Phi_K(\lambda_N) / \Phi_K(\lambda_{N+1}) = 1$ does not force $Q_N^{\Xi_S}(\lambda_N) \to 0$.
   In particular, $Q_N^{\Xi_S}$ can have deficient degree $0$ (constant polynomial $1$, with no
   finite roots) along an infinite subsequence of $S$, giving
   $\min_i |\lambda_i^{\Xi_S} - \lambda_N| = \infty$, while another minimal denominator choice
   $Q_N^{\Xi_S}(X) = X$ at even $S$ introduces a root at $0 \in E$ that prevents uniform
   convergence of the rational interpolants on
   $E \subset \{\Phi_K < \Phi_K(\lambda_{N+1})\} \setminus \Lambda$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1905_12954/Counterexamples.lean`):
   - `counterexample_no_potential_gap_poles`: on $V = \ell^2(\mathbb{N}, \mathbb{C})$,
     $K = \overline{B}(0,1)$, Fejér points $\Xi_S$, monomial norm at $0$, $N = 1$, poles
     $\lambda_0 = 2$, $\lambda_1 = -2$ (so $\Phi_K(\lambda_0) = \Phi_K(\lambda_1) = 2 > 1 = \mathrm{Cap}(K)$),
     $\lambda_{n+2} = n + 3$, and orthonormal nonzero residues $v_0 = e_0$, $v_1 = e_1$,
     $v_{n+2} = 0$, for every even $S = 2m$ ($m \ge 1$) the constant polynomial $Q_0 = 1$ is a
     minimal denominator (`IsMinimalDenom`) with $\mathrm{minRootDist}(1, \lambda_0) = \top$.
   - `counterexample_no_potential_gap_error_and_poles`: on $V = \ell^2(\mathbb{N}, \mathbb{C})$,
     $K = \overline{B}(0, 1/2)$, Fejér points $\Xi_S$, monomial norm at $0$, $N = 1$, poles
     $\lambda_0 = 1$, $\lambda_1 = -1$ ($\Phi_K(\lambda_0) = \Phi_K(\lambda_1) = 1 > 1/2 = \mathrm{Cap}(K)$),
     $\lambda_{n+2} = n + 2$, and orthonormal nonzero residues $v_0 = e_0$, $v_1 = e_1$,
     $v_{n+2} = 0$, $Q_0 = 1$ is minimal for all even $S \ge 2$ (with $\mathrm{minRootDist}(1, \lambda_0) = \top$),
     and there is a minimal denominator sequence $Q_0(S)$ ($Q_0(2m) = X$) whose rational
     interpolants fail to converge uniformly on $E = \overline{B}(0, 1/8) \subset K \setminus \Lambda$
     (with error $\ge 1/2$ for all $m \ge 2$).
4. **Sharp amended theorems**:
   - `eventually_natDegree_minimalDenom_eq`, `minRootDist_minimalDenom_eventually_le`,
     `exists_error_rationalInterpolant_eventually_le` (`FixedDegreeConvergence.lean`), and
     `poles_minimalDenom_eventually_le_of_summable_norm`,
     `error_minimalRationalInterpolant_eventually_le_of_summable_norm`
     (`NonOrthogonalConvergence.lean`), adding the sharp hypothesis
     `∀ j : Fin N, Φ (pole j.1) < Φ (pole N)` (in 0-based indexing). Lemma 7
     (`exists_norm_eval_minimalDenom_eventually_le`) and the evaluation-decay part of Theorem 13
     (`eval_minimalDenom_eventually_le_of_summable_norm`) hold without this strict gap and are
     formalized without it.

---

### Discrepancy 3 — Upper limit ($\bigcap_l \bigcup_{k \ge l}$) vs. tail intersections ($\bigcap_{k \ge l}$) in the curve-exclusion remark after Theorem 11

1. **Source location**:
   - `RMOR.tex` (`arXiv:1905.12954v2`), Section 3.3.1, lines 532–536 (following Theorem 11).
2. **Mathematical explanation**:
   After establishing $\lim_{k \to \infty} \mathrm{Cap}(A_k) = 0$ in Theorem 11 (where
   $A_k = \{\mu \in E : \|u(\mu) - u_{N_k}^{\Xi^{(k)}}(\mu)\|_V \ge \varepsilon\}$), the remark
   states that convergence in capacity prevents the upper limit
   $\bigcap_{l \in \mathbb{N}} \bigcup_{k \ge l} A_k$ from containing any curve in $\mathbb{C}$.
   By itself, $\mathrm{Cap}(A_k) \to 0$ excludes nonconstant continuous curves from being contained
   in $A_k$ frequently (and hence from any tail intersection $\bigcap_{k \ge l} A_k$ or lower limit
   $\bigcup_l \bigcap_{k \ge l} A_k$). Without a summability hypothesis (such as
   $\sum_k \mathrm{Cap}(A_k) < \infty$), a typewriter sequence of shrinking subintervals of
   $[0, 1] \subset \mathbb{C}$ satisfies $\mathrm{Cap}(A_k) \to 0$ while covering the entire
   segment $[0, 1]$ inside $\bigcap_l \bigcup_{k \ge l} A_k$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1905_12954/VariableDegreeCounterexamples.lean`
   and `PaperLib/Analysis/Complex/LogarithmicCapacity/PolyaArea.lean`):
   - `counterexample_limsup_contains_curve` (wrapping
     `Complex.exists_typewriter_tendsto_logCapacity_zero_iInter_iUnion`): constructs compact
     intervals $A_k \subseteq [0, 1] \subset \mathbb{C}$ with $\mathrm{Cap}(A_k) \to 0$ and
     $[0, 1] \subseteq \bigcap_l \bigcup_{k \ge l} A_k$.
4. **Sharp amended theorems** (`VariableDegreeConvergence.lean`):
   - `not_frequently_curve_subset_error_variable_degree` and
     `not_curve_subset_biInter_error_variable_degree` (backed by
     `Complex.not_frequently_curve_subset_of_tendsto_logCapacity_zero` and
     `Complex.not_curve_subset_biInter_of_tendsto_logCapacity_zero`).

---

### Discrepancy 4 — Non-pole center hypothesis ($\mu_0 \notin \Lambda$) under abstract uniform root-product bounds (Assumption 4) in Theorems 9 and 11

1. **Source location**:
   - `RMOR.tex` (`arXiv:1905.12954v2`), Section 3.1 (Assumption 4, lines 212–218), Section 3.2.1
     (Theorem 9, lines 339–344, proof line 361 dividing by $|\mu_0 - \sigma_i|$), and
     Section 3.3.1 (Theorem 11, lines 448–454, proof line 459 dividing by $|\mu_0 - \sigma_i|$).
2. **Mathematical explanation**:
   Assumption 4 assumes a center $\mu_0 \in \mathbb{C}$ and
   $N$-independent constants $R_{\mu_0}, c_{\mu_0}, C_{\mu_0} > 0$ such that
   $c_{\mu_0} \prod_{j=1}^D |\mu_0 - z_j| \le \|\prod_{j=1}^D (\cdot - z_j)\|_N \le C_{\mu_0} \prod_{j=1}^D (R_{\mu_0} + |\mu_0 - z_j|)$
   for all $0 \le D \le N$. In the proofs of Theorem 9 (line 361) and Theorem 11 (line 459), the
   test polynomial $\omega^{\Lambda_0}(\mu) = \prod_{i=1}^{N_k} (\mu - \sigma_i)$ is normalized by
   $\|\omega^{\Lambda_0}\|_{N_k} \ge c_{\mu_0} \prod_{i=1}^{N_k} |\mu_0 - \sigma_i|$. When
   $\mu_0 \in \Lambda$ (say $\mu_0 = \sigma_1$), the factor $|\mu_0 - \sigma_1|$ vanishes, the
   lower bound becomes $0$, and a family of Hilbertian polynomial norms $\|\cdot\|_N$ satisfying
   Assumption 4 at $\mu_0 = \sigma_1$ (by placing super-exponentially small weights
   $w_N = \sigma_N^{-6N}$ on higher-degree monomials $X^1, \dots, X^N$ while keeping unit weight
   on the constant term $1$) forces every minimal denominator $Q_0(k)$ to remain close to $1$ on
   $\overline{B}(0, 1/4)$, preventing roots from approaching $\mu_0 = \sigma_1$ and preventing
   convergence in logarithmic capacity on $E = [1/8, 1/4]$. For the concrete shifted monomial norm
   (`monomialInnerCore μ₀`) and rectifiable Jordan-curve $L^2(\Gamma)$ norms
   (`curveL2InnerCore hΓ hlen`), Assumption 4 holds on an uncountable set of centers, so a center
   $\mu_1 \notin \Lambda$ always exists and Theorems 9 and 11 hold without requiring
   $\mu_0 \notin \Lambda$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1905_12954/CenterAtPoleCounterexample.lean`):
   - `counterexample_center_at_pole_variable_degree`: on $V = \ell^2(\mathbb{N}, \mathbb{C})$,
     $K = \overline{B}(0, 1)$, Fejér points $\Xi_S$, super-exponentially separated poles
     $\lambda_0 = 0$, $\lambda_{n+1} = 2^{4^{n+2}}$, pairwise orthogonal square-summable
     nonvanishing residues $v_n = 2^{-n} e_n \neq 0$ for all $n \in \mathbb{N}$, schedules
     $N_k = k + 1$ and $S_k = 3(k + 1)$, and weighted monomial Hilbertian norms $c_N$ satisfying
     `HasUniformRootBoundsAt c 0 1 1 1` at the active pole $\mu_0 = \lambda_0 = 0$, every minimal
     denominator sequence $Q_0(k)$ satisfies $\mathrm{minRootDist}(Q_0(k), \lambda_0) \ge 1/4$ for
     all $k$ and $\mathrm{Cap}(\{\mu \in [1/8, 1/4] : \|u(\mu) - r_k(\mu)\|_V \ge 1/4\}) = 1/32$
     for all $k$.
4. **Sharp amended theorems** (`VariableDegreeConvergence.lean`):
   - `tendsto_minRootDist_variable_degree`, `exists_mem_roots_lt_variable_degree`, and
     `tendsto_logCapacity_error_variable_degree`, adding the sharp hypothesis
     `hμ₀ : μ₀ ∉ Set.range pole` under abstract `HasUniformRootBoundsAt c μ₀ R c₀ C₀`.
   - Unconditional concrete-norm specializations
     `tendsto_minRootDist_variable_degree_monomialInnerCore`,
     `tendsto_minRootDist_variable_degree_curveL2InnerCore`,
     `tendsto_logCapacity_error_variable_degree_monomialInnerCore`, and
     `tendsto_logCapacity_error_variable_degree_curveL2InnerCore`, which require no
     `μ₀ ∉ Set.range pole` assumption.

---

### Minor Typographical Note (No Repair Hypothesis Required)

- `RMOR.tex` (`arXiv:1905.12954v2`), Section 6.2, line 904: the
  displayed offline calibration constant reads
  $C = \|\mathcal{F}_\mu(u_N^{Z_S}(\mu'))\|_W |\dots|$ with operator subscript $\mu$ rather than
  $\mu'$, while the preceding sentence specifies evaluating the exact residual at $\mu'$.
  `norm_linearParametricOp_rationalInterpolant_calibration` (`ResidualIndicators.lean`) formalizes
  the intended identity with $\mathcal{F}_{\mu'}$ at $\mu'$.

## Source & Attribution

- **Title**: *Interpolatory Rational Model Order Reduction of Parametric Problems Lacking Uniform Inf-Sup Stability*
- **Author(s)**: Davide Pradovera
- **Copyright**: Copyright © 2019–2020 Davide Pradovera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.12954v2 (`arXiv:1905.12954v2`, v1 submitted 2019-05-30, v2 revised 2020-02-28; `RMOR.tex`); DOI: https://doi.org/10.1137/19M1269695; *SIAM Journal on Numerical Analysis* (2020), 58(4):2265–2293
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

- **Staged Source**: `RMOR.tex` (`RMOR_shared.tex`, `NOTICE`) from `arXiv:1905.12954v2`
- **Lean Module Root**: `Papers.arxiv_1905_12954` (`Papers/arxiv_1905_12954/`), with all paper declarations isolated inside `namespace Papers.arxiv_1905_12954`.
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`s and `0` custom axioms.
- **Scope**: Formalizes the theoretical definitions, assumptions, lemmas, theorems, remarks, a posteriori residual decompositions, multi-parameter extensions, parametric-problem models, and Appendix A polynomial norm bounds in compiled `RMOR.tex` (up to `\end{document}`, line 970) for **distinct sample points** (`Ξ : Finset ℂ`), with the following explicit boundaries:
  - Confluent/repeated-node Lagrange–Hermite interpolation mentioned in Section 2 (lines 63, 75) and Remark 3 (line 206) is outside the `Finset ℂ` scope (the algebraic cyclic repeated-node nodal-product identity `prod_norm_sub_mod_rpow_eq` is formalized, while confluent Hermite interpolation and fast LS Padé convergence are not).
  - Section 5's multivariate total-degree functional (`multiTotalDegFunctionalSq`) models the leading total-degree-$M$ functional on multivariate polynomial coefficient maps `(Fin d →₀ ℕ) →₀ V` (matching `RMOR.tex` line 701 leaving the multivariate interpolant $I^{\Xi_S}$ abstract).
  - Section 6 numerical finite-element simulations and empirical convergence plots are omitted; the algebraic normal-eigenvalue and Helmholtz mode models of Sections 6.1–6.2 and the offline calibration identity of Section 6.2 are formalized.
  - Four mathematical statement discrepancies requiring additional hypotheses are documented in `## Formalization Notes` with compiling Lean counterexamples and sharp amended statements.

## Module Structure

### Reusable Prerequisites (`PaperLib`)

| Module | Mathematical Scope |
|:--- |:--- |
| `PaperLib.NumericalAnalysis.Approximation.ModuleBarycentricLagrange` | Module-valued barycentric Lagrange interpolation, divided differences, interpolation error, Cauchy-kernel identities, and leading `(S - 1)!⁻¹ d^{S-1}/dμ^{S-1}` derivative formula |
| `PaperLib.Analysis.Complex.JordanCurveL2` | Normalized arclength $L^2(\Gamma)$ polynomial inner product/norm on rectifiable Jordan curves and interior Cauchy-integral root-product bounds |
| `PaperLib.Analysis.Complex.LogarithmicCapacity.Basic` | Chebyshev numbers, Fekete's limit theorem, logarithmic capacity, affine scaling, segment and continuum bounds, and Baker--Graves-Morris lemniscate capacity |
| `PaperLib.Analysis.Complex.LogarithmicCapacity.PolyaArea` | Ahlfors--Beurling Cauchy-transform bound, Pólya's planar area inequality, capacity-to-measure/probability convergence, and curve exclusion vs. typewriter sharpness |
| `PaperLib.Analysis.Complex.LogarithmicCapacity.ExteriorCapacity` | Closure invariance, exterior conformal capacity of Jordan domains, and Bieberbach's diameter upper bound |
| `PaperLib.Analysis.Complex.LogarithmicCapacity.ExteriorGreenPotential` | Exterior inverse Joukowsky map, admissible compact domains, scaled exterior conformal maps, and exterior Green's potential $\Phi_K$ |
| `PaperLib.Analysis.Complex.LogarithmicCapacity.FejerPoints` | Walsh's Fejér points (`Complex.fejerFinset`) and uniform nodal root-asymptotics |

### Paper Modules (`Papers/arxiv_1905_12954/`, `namespace Papers.arxiv_1905_12954`)

| File | Scope |
|:--- |:--- |
| `PolynomialNorms.lean` | Hilbertian norms on `Polynomial.degreeLE ℂ N`, shifted monomial norm (Eq. 14), uniform vs. fixed-degree root-product bounds (Assumption 4, Lemma 5), pigeonhole simple-root localization, Appendix A Jordan-curve $L^2(\Gamma)$ norms (Lemma 15), countable-set center avoidance |
| `MinimalRationalInterpolant.lean` | Extended-codomain `minRootDist`, target vector/functional (Definition 1, Eqs. 2–4), seminorm and Hilbertian minimal denominators, rational interpolants, Euler--Lagrange stationarity, SVD Gramian factor and quadratic form (Eq. 5) |
| `MeromorphicMap.lean` | Simple-pole meromorphic maps (Eq. 8), pole separation/reordering, orthogonal & $\ell^1$ Cauchy-series expansions and barycentric remainder identities |
| `NodalPotentials.lean` | General nodal potentials `IsNodalPotential` (Theorem 2, Remark 3), Fejér-point and cyclic repeated-node instantiations, normal eigenvalue and Helmholtz parametric-problem models (Section 2.1, Sections 6.1–6.2) |
| `FixedDegreeConvergence.lean` | Fixed-degree orthogonal convergence: Lemma 6 (optimal $j^{\Xi_S}$, Eqs. 15–16), Lemma 7 (denominator decay, Eq. 19), Theorem 8 & Eq. (22) (pole convergence), Theorem 10 & Eq. (30) (uniform error convergence) |
| `VariableDegreeConvergence.lean` | Variable-degree orthogonal convergence: Stolz--Cesàro geometric-mean limit, Theorem 9 (pole convergence), Theorem 11 (convergence in capacity), unconditional monomial & Jordan-$L^2$ specializations, probability and curve-exclusion corollaries |
| `NonOrthogonalConvergence.lean` | Fixed-degree non-orthogonal Banach-space convergence: Lemma 12 (double-series Gram identity & $\ell^1$ bounds), Theorem 13 (halved-rate pole convergence), Theorem 14 (halved-rate error convergence) |
| `ResidualIndicators.lean` | Section 4 affine separable residual decompositions (Eqs. 35–39), offline-online Gram expansions, Section 6.2 offline calibration identity, Section 5 multi-parameter pMOR pencil (Eq. 40) & multivariate total-degree functional |
| `Counterexamples.lean` | Compiling fixed-degree counterexamples for Discrepancies 1–2 in `## Formalization Notes` (linearly dependent non-orthogonal residues, missing potential separation) and routine nonvanishing-residue sharpness examples |
| `VariableDegreeCounterexamples.lean` | Compiling capacity counterexample for Discrepancy 3 in `## Formalization Notes` (limsup curve containment) and routine variable-degree nonvanishing-residue sharpness example |
| `CenterAtPoleCounterexample.lean` | Compiling variable-degree counterexample for Discrepancy 4 in `## Formalization Notes` (pole at root-bound center $\mu_0 \in \Lambda$) |
| `Witnesses.lean` | Simultaneous intended-domain joint-hypothesis non-vacuity witnesses on the closed unit disc (monomial norm) and Chebyshev segment `[-1, 1]` (exterior circle $L^2(\Gamma)$ norm) |

## Source Correspondence

All paper declarations below reside in `namespace Papers.arxiv_1905_12954` unless prefixed with `Complex.`. Numbering follows compiled `RMOR.tex` (`RMOR_shared.tex` shares a single counter across `definition`, `theorem`, `lemma`, `remark`, and `assumption`).

| Source Reference (`RMOR.tex`) | Lean Declarations |
|:--- |:--- |
| Section 2, Definition 1 (Eqs. 2–4) | `targetVector`, `targetFunctional`, `IsMinimalDenom`, `exists_isMinimalDenom`, `minimalDenom`, `rationalInterpolant`, `minimalRationalInterpolant` |
| Section 2, Eq. (5) | `gramianFactor`, `targetFunctional_sq_eq_sum_norm_sq_gramianFactor`, `targetFunctional_sq_eq_gramian_quadForm`, `IsMinimalDenom.inner_moduleDividedDiff_eq` |
| Section 2.1, Eqs. (6)–(8) | `meromorphicPoleMap`, `IsParametricSolution`, `isParametricSolution_normalEigenLinearMap`, `isParametricSolution_helmholtzModeResidual` |
| Section 3.1, Eqs. (9)–(10), Theorem 2 (Eqs. 12–13), Remark 3 | `Complex.sqrt_div_pi_volume_le_logCapacity`, `Complex.logCapacity_le_div_two_diam`, `Complex.exteriorGreenPotential`, `Complex.fejerFinset`, `IsNodalPotential`, `isNodalPotential_fejerFinset`, `prod_norm_sub_mod_rpow_eq` |
| Section 3.1, Assumption 4, Eq. (14), Lemma 5 | `HasUniformRootBoundsAt`, `HasUniformRootBounds`, `monomialInnerCore`, `hasUniformRootBoundsAt_monomialInnerCore`, `exists_no_scale_root_bounds` |
| Section 3.2, Lemma 6 (Eqs. 15–16) | `targetFunctional_sq_meromorphicPoleMap`, `targetFunctional_minimalDenom_le_of_finset`, `targetFunctional_minimalDenom_eventually_le`, `exists_perm_targetFunctional_minimalDenom_eventually_le` |
| Section 3.2, Lemma 7 (Eq. 19) | `exists_norm_eval_minimalDenom_eventually_le_nodal`, `exists_norm_eval_minimalDenom_eventually_le` |
| Section 3.2, Theorem 8 (Eqs. 20 & 22) | `eventually_natDegree_minimalDenom_eq`, `minRootDist_minimalDenom_eventually_le`, `minRootDist_minimalDenom_fejerFinset_eventually_le` |
| Section 3.2.1, Theorem 9 | `tendsto_minRootDist_variable_degree`, `exists_mem_roots_lt_variable_degree`, `tendsto_minRootDist_variable_degree_monomialInnerCore`, `tendsto_minRootDist_variable_degree_curveL2InnerCore` |
| Section 3.3, Theorem 10 (Eq. 30) | `exists_error_rationalInterpolant_eventually_le`, `tendstoUniformlyOn_rationalInterpolant_fixed_degree`, `exists_error_minimalRationalInterpolant_fejerFinset_eventually_le` |
| Section 3.3.1, Theorem 11 & corollaries (lines 530–536) | `tendsto_logCapacity_error_variable_degree`, `tendsto_logCapacity_error_variable_degree_monomialInnerCore`, `tendsto_logCapacity_error_variable_degree_curveL2InnerCore`, `tendstoInMeasure_error_variable_degree`, `tendstoInMeasure_probability_error_variable_degree`, `not_frequently_curve_subset_error_variable_degree`, `not_curve_subset_biInter_error_variable_degree` |
| Section 3.4, Lemma 12 | `ofReal_targetFunctional_sq_meromorphicPoleMap`, `targetFunctional_minimalDenom_le_of_finset_of_summable_norm`, `targetFunctional_minimalDenom_eventually_le_of_summable_norm`, `exists_perm_targetFunctional_minimalDenom_eventually_le_of_summable_norm` |
| Section 3.4, Theorem 13 | `eval_div_norm_nodal_minimalDenom_eventually_le_of_summable_norm`, `eval_minimalDenom_eventually_le_of_summable_norm`, `poles_minimalDenom_eventually_le_of_summable_norm`, `fejer_poles_minimalDenom_eventually_le_of_summable_norm` |
| Section 3.4, Theorem 14 | `error_minimalRationalInterpolant_eventually_le_of_summable_norm`, `tendstoUniformlyOn_minimalRationalInterpolant_of_summable_norm`, `fejer_error_minimalRationalInterpolant_on_domain_of_summable_norm` |
| Section 4, Eqs. (35)–(39) & Section 6.2 calibration | `affineParametricOp`, `eval_smul_affineParametricOp_rationalInterpolant_eq_barycentric`, `eval_smul_affineParametricOp_rationalInterpolant_eq_sub_interpError`, `norm_sq_affineParametricOp_rationalInterpolant_sum_sq`, `norm_sq_affineParametricOp_rationalInterpolant_offline_online`, `linearParametricOp`, `norm_linearParametricOp_rationalInterpolant`, `norm_linearParametricOp_rationalInterpolant_le`, `norm_linearParametricOp_rationalInterpolant_calibration` |
| Section 5, Eq. (40) & multivariate functional | `multiParamPencilOp`, `norm_multiParamPencilOp_rationalInterpolant`, `norm_multiParamPencilOp_rationalInterpolant_le`, `multiTotalDegFunctionalSq`, `convexOn_multiTotalDegFunctionalSq`, `multiTotalDegFunctionalSq_univariateInterpolant_eq_targetFunctional_sq` |
| Appendix A, Lemma 15 (Eqs. 43–47) | `curveL2InnerCore`, `degreeLENorm_curveL2InnerCore_sum_orthonormal`, `hasUniformRootBoundsAt_curveL2InnerCore`, `exists_notMem_hasUniformRootBoundsAt_curveL2InnerCore` |
| Discrepancies 1–4, Sharpness & Non-vacuity | `counterexample_nonorthogonal_linearly_dependent_residues`, `counterexample_no_potential_gap_poles`, `counterexample_no_potential_gap_error_and_poles`, `counterexample_limsup_contains_curve`, `counterexample_center_at_pole_variable_degree`, `counterexample_zero_residue_fixed_degree`, `counterexample_zero_residue_error_fixed_degree`, `counterexample_zero_residue_variable_degree`, `exists_intended_domain_unitDisk_witness`, `exists_intended_domain_segment_jordanL2_witness` |
