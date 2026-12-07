# The Convex Information Bottleneck Lagrangian (`arXiv:1911.11000v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
and remarks of *The Convex Information Bottleneck Lagrangian* by Borja Rodríguez-Gálvez, Ragnar
Thobaben, and Mikael Skoglund (`arXiv:1911.11000v2`, *Entropy* **22**(1), 98, 2020), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
*The Convex Information Bottleneck Lagrangian* by Borja Rodríguez-Gálvez, Ragnar Thobaben, and
Mikael Skoglund (`arXiv:1911.11000v2`, DOI: https://doi.org/10.3390/e22010098). Each item cites
its exact location in the compiled LaTeX source (`main.tex` in
`arXiv:1911.11000v2`), states the discrepancy, points to a compiling Lean 4 counterexample on
genuine carriers in `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`, and identifies the
amended statement proved in the formalization.

---

### 1. Omitted Logarithm in Instantaneous Representation Cross-Entropy Cost (Section 2.2, Definition 7)

- **Source location (`arXiv:1911.11000v2`)**: `main.tex`, line 202, Definition 7
  (`def:cross_entropy_cost`).
- **Source text**: Line 202 defines the instantaneous representation cross-entropy cost as
  $$\mathscr{j}_{\mathrm{CE}}(x, y; \theta) = -\mathbb{E}_{t \sim q_{T \mid X = x}}\bigl[q_{\hat{Y} \mid T = t}(y \mid t; \theta)\bigr],$$
  omitting $\log$ inside the expectation, whereas equation (6) on lines 198–200 defines
  $J_{\mathrm{CE}}(p_{(X,Y)}; \theta) = \mathbb{E}_{(x, t) \sim q_{T \mid X} p_X}[\mathbb{C}(q_{Y \mid T = t} \Vert q_{\hat{Y} \mid T = t})]$
  with $\mathbb{C}(p_Z \Vert q_Z) = -\mathbb{E}_{z \sim p_Z}[\log q_Z(z)]$ (line 195), and the
  proof of Proposition 1 (`prop:min_jce_max_ity`) in Appendix A (`main.tex`, line 447,
  `eq:prop1_kldiv_pos`) explicitly expands the instantaneous term with $\log q_{\hat{Y} \mid T = t}(y \mid t; \theta)$.
- **Note**: Without $\log$, the two expressions in equation (6) disagree and Proposition 1
  ($I(T; Y) \ge H(Y) - J_{\mathrm{CE}}(p_{(X,Y)}; \theta)$) fails. On the uniform perfectly
  correlated binary source `diagonalBoolMeasure` on `Bool × Bool` ($H(Y) = \log 2 > 0$) with the
  lossless identity encoder $T = X$ ($I(T; Y) = \log 2$) and Bayes-optimal identity decoder
  $q_{\hat{Y} \mid T = t}(y) = \mathbf{1}_{y = t}$, the literal line-202 formula evaluates to
  $J_{\mathrm{CE}}^{\mathrm{lit}} = -1$, giving
  $$H(Y) - J_{\mathrm{CE}}^{\mathrm{lit}} = \log 2 + 1 > \log 2 = I(T; Y).$$
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_1911_11000.literalRepCrossEntropyCost_diagonalBool_eq` and
    `Papers.arxiv_1911_11000.erratum1_literal_crossEntropyCost_violates_prop1` in
    `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`.
  - Amended definition and Proposition 1 proof:
    `Papers.arxiv_1911_11000.kernelInstCrossEntropyCost`,
    `Papers.arxiv_1911_11000.kernelRepCrossEntropyCost_eq_refEntropy_sub_ibRelevance_add_klDiv`,
    `Papers.arxiv_1911_11000.refEntropy_sub_kernelRepCrossEntropyCost_le_ibRelevance`,
    `Papers.arxiv_1911_11000.shannonEntropy_sub_discreteTargetCrossEntropyCost_le_ibRelevance`,
    `Papers.arxiv_1911_11000.instRepCrossEntropyCost`,
    `Papers.arxiv_1911_11000.repCrossEntropyCost_eq_expected_instRepCrossEntropyCost`,
    `Papers.arxiv_1911_11000.repCrossEntropyCost_eq_entropy_sub_mutualInfo_add_klDiv`, and
    `Papers.arxiv_1911_11000.entropy_sub_repCrossEntropyCost_le_mutualInfo` in
    `Papers/arxiv_1911_11000/SupervisedLearning.lean` (plus
    `Papers.arxiv_1911_11000.erratum1_repaired_crossEntropyCost_restores_prop1`,
    `Papers.arxiv_1911_11000.repaired_prop1_general_lower_bound`,
    `Papers.arxiv_1911_11000.repaired_prop1_discreteTarget_lower_bound`, and
    `Papers.arxiv_1911_11000.repaired_prop1_lower_bound` in
    `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`).

---

### 2. "Strictly Convex" Instead of "Strictly Concave" for $f_{\mathrm{IB}}$ (Section 4.2, Remark after Proposition 3)

- **Source location (`arXiv:1911.11000v2`)**: `main.tex`, lines 314–316, Remark 2.
- **Source text**: Remark 2 writes that the slope relation
  $\beta = df_{\mathrm{IB}}(I(X; T))/dI(X; T)$ from Tishby et al. (2000) "only allows for a
  bijection between $\beta$ and $I(X; T)$ if $f_{\mathrm{IB}}$ is a strictly convex, and known
  function".
- **Note**: As noted elsewhere in the paper (`main.tex`, lines 131, 249, 468, and 599,
  citing Lemma 5 of Gilad-Bachrach et al., 2003), the Information Bottleneck functional
  $f_{\mathrm{IB}}(r) = F_{\mathrm{IB},\max}(r)$ is always **concave** on $[0, \infty)$ with
  $f_{\mathrm{IB}}(0) = 0$ and $f_{\mathrm{IB}}(r) \ge 0$. Whenever $I(X; Y) > 0$, no IB curve can
  be strictly convex on $[0, \infty)$ (or on $[0, r_{\max}]$): concavity gives
  $f_{\mathrm{IB}}(\tfrac{1}{2} r_{\max}) \ge \tfrac{1}{2} f_{\mathrm{IB}}(0) + \tfrac{1}{2} f_{\mathrm{IB}}(r_{\max})$,
  reversing the strict Jensen inequality required by strict convexity. Injectivity of the positive
  non-increasing derivative $\beta(r) = f'_{\mathrm{IB}}(r)$ on $(0, r_{\max})$ instead holds when
  $f_{\mathrm{IB}}$ is **strictly concave** (so $f'_{\mathrm{IB}}$ is strictly decreasing).
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_1911_11000.erratum2_ibFunctional_diagonalBool_concave_not_strictConvex`
    and `Papers.arxiv_1911_11000.erratum2_not_strictConvexOn_of_concaveOn` in
    `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`.
  - Amended statement: `Papers.arxiv_1911_11000.erratum2_repaired_strictConcave_deriv_injOn` in
    `Papers/arxiv_1911_11000/ErrataCounterexamples.lean` and
    `Papers.arxiv_1911_11000.ibCurve_concavity_vs_convexity_remark` in
    `Papers/arxiv_1911_11000/ConvexLagrangian.lean`.

---

### 3. Unqualified Compression Domain $r \in [0, \infty)$ in IB Curve Duality (Appendix G, Theorem 3)

- **Source location (`arXiv:1911.11000v2`)**: `main.tex`, lines 661–673, Appendix G, Theorem 3
  (`app:alternatives_to_convex_ib_lagrangians`).
- **Source text**: Theorem 3 lets the IB curve be defined for varying $r \in [0, \infty)$ and
  states in equation (36) (`main.tex`, lines 663–665) that
  $$\forall r\; \exists i \;\text{s.t.}\; (r, F_{\mathrm{IB},\max}(r)) = (F_{\mathrm{IB},\min}(i), i).$$
- **Note**: Whenever $F_{\mathrm{IB},\max}$ saturates at $I(X; Y)$ at a finite minimal
  compression rate $r_{\max} < \infty$ (for instance in every finite-entropy deterministic setting,
  where $r_{\max} = I(X; Y)$ by Proposition 2), any $r > r_{\max}$ satisfies
  $F_{\mathrm{IB},\max}(r) = I(X; Y)$, which forces $i = I(X; Y)$; however, the dual functional
  selects the **minimal** compression achieving relevance at least $I(X; Y)$, so
  $F_{\mathrm{IB},\min}(I(X; Y)) = r_{\max} < r$. Concretely, on `diagonalBoolMeasure`
  ($I(X; Y) = \log 2 > 0$) at $r = 2 \log 2 \in [0, \infty)$, one has
  $F_{\mathrm{IB},\max}(2 \log 2) = \log 2$ while $F_{\mathrm{IB},\min}(\log 2) = \log 2 \ne 2 \log 2$
  (and moreover Definition 9 restricts $i$ to $[0, I(X; Y))$). Restricting $r$ to the strictly
  increasing regime $[0, r_{\max}]$ (with $i \in [0, I(X; Y)]$, or $r \in [0, r_{\max})$ with
  $i \in [0, I(X; Y))$) makes the primal–dual correspondence exact.
- **Lean counterexample & amended statement**:
  - Counterexample: `Papers.arxiv_1911_11000.erratum3_appendixG_thm3_counterexample_at_two_log_two`
    and `Papers.arxiv_1911_11000.erratum3_not_forall_nonneg_ibCurve_duality` in
    `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`.
  - Repaired duality theorems:
    `Papers.arxiv_1911_11000.ibCurve_duality_of_strictMonoOn_of_attained` and
    `Papers.arxiv_1911_11000.ibCurve_duality_Ico` in
    `Papers/arxiv_1911_11000/DualLagrangians.lean` (plus
    `Papers.arxiv_1911_11000.erratum3_repaired_diagonalBool_duality_iff` and
    `Papers.arxiv_1911_11000.erratum3_repaired_ibCurve_duality_of_strictMonoOn` in
    `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *The Convex Information Bottleneck Lagrangian*
- **Author(s)**: Borja Rodríguez-Gálvez, Ragnar Thobaben, Mikael Skoglund
- **Copyright**: Copyright © 2019 Borja Rodríguez-Gálvez, Ragnar Thobaben, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1911.11000 (`arXiv:1911.11000v2`); DOI: https://doi.org/10.3390/e22010098; *Entropy* **22**(1), 98 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized coverage**: All compiled mathematical definitions (Definitions 1–10), propositions
  (Propositions 1–4), theorems (Theorems 1–3), corollaries (Corollaries 1–3), the Appendix E lemma
  ($\sup_{T \in \Delta} \mathcal{L}_{\mathrm{IB},u}(T; 0) = I(X; Y)$), mathematical remarks
  (Section 4.1 Remark on $u = \mathrm{id}$ and Section 4.2 Remark on concavity of $f_{\mathrm{IB}}$),
  the Achille–Soatto nuisance data processing inequality (Section 2.2), and the analytical
  properties of the power, exponential, and shifted-exponential IB Lagrangian families (Section 5
  and Appendix I, including value convergence and compression-rate stability).
- **Empirical material**: Neural network training runs, kernel-density mutual information
  estimators, and DBSCAN cluster-count plots on MNIST, Fashion-MNIST, California Housing, and
  TREC-6 (Section 5 experimental narrative and Appendix H) are empirical illustrations without
  formal theorem statements and are outside mathematical scope.
- **Formalization notes**: Three discrepancies in the compiled `arXiv:1911.11000v2` LaTeX source (an omitted
  logarithm in Definition 7's instantaneous cross-entropy formula, "strictly convex" in place of
  "strictly concave" in Remark 2, and an unqualified $\forall r \in [0, \infty)$ domain in
  Appendix G Theorem 3) are documented in `## Formalization Notes` with compiling genuine-carrier counterexamples
  and sharp amended theorems in `Papers/arxiv_1911_11000/ErrataCounterexamples.lean`.

## Section-to-Module Mapping

All modules below live in `namespace Papers.arxiv_1911_11000`.

| Source section (`arXiv:1911.11000v2`) | Mathematical content | Lean 4 module |
|:--- |:--- |:--- |
| Section 1 (`sec:introduction`) | Definitions 1–4 (`ibFunctional`, `ibCurve`, `ibInfoPoint`, `ibLagrangian`), Markov chain $Y \leftrightarrow X \leftrightarrow T$, data processing bounds, time-sharing concavity of $F_{\mathrm{IB},\max}$ | `Papers/arxiv_1911_11000/Defs.lean` |
| Section 2 & Appendix A (`sec:ib_supervised_learning`, `app:min_jce`) | Definitions 5–8 (`expectedCost`, `empiricalCost`, `generalizationGap`, `predictiveKernel`, `kernelRepCrossEntropyCost`, `discreteTargetCrossEntropyCost`, `repCrossEntropyCost`, `IsNuisance`), Proposition 1 variational lower bound $I(T; Y) \ge H(Y) - J_{\mathrm{CE}}$ and posterior equality characterization on standard Borel spaces and finite alphabets, nuisance DPI bound $I(\Xi; T) \le I(X; T)$ | `Papers/arxiv_1911_11000/SupervisedLearning.lean` |
| Section 3 & Appendix B (`sec:ib_deterministic`, `app:det_ib_curve_not_explorable`) | Deterministic relation $Y = f(X)$ (`IsDeterministicPair`), Proposition 2 piecewise linear IB curve $F_{\mathrm{IB},\max}(r) = \min(r, I(X; Y))$, Theorem 1 non-explorability of $\mathcal{L}_{\mathrm{IB}}(T; \beta)$ for $\beta = 1$, $\beta = 0$, and $\beta \in (0, 1)$ | `Papers/arxiv_1911_11000/Deterministic.lean` |
| Section 4 & Appendices C–F (`sec:convex_ib_lagrangian`, `proof:ib_convex_lagrangians`–`proof:bound_domain_beta`) | Theorem 2 (`IsConvexIBMultiplier`, Lagrangian sufficiency, strict antitonicity on `ibFunctional` & unrestricted uniqueness of $\beta_u$), Remark 1 ($u = \mathrm{id}$), Corollary 1 ($\beta_u = \beta / u'(I(X; T))$), Proposition 3 (bijective `ibCurve` rate–multiplier mapping), Remark 2 ($f_{\mathrm{IB}}$ concavity), Appendix E Lemma ($\beta_u = 0$ supremum), Corollary 2 (`ibRMax`, $B_u = [\beta_{u,\min}, \beta_{u,\max}]$), Corollary 3 (`ibCriticalBeta0`, $B_u \subseteq [0, \beta_{u,\mathrm{top}}] \subseteq [0, \beta_{u,\mathrm{top}}^+]$) | `Papers/arxiv_1911_11000/ConvexLagrangian.lean` |
| Section 5, Appendix G & Appendix I (`sec:experiments`, `app:alternatives_to_convex_ib_lagrangians`, `app:guidelines_on_choosing_proper_h`) | Definition 9 (`ibDualFunctional`), amended Theorem 3 IB curve duality on $[0, r_{\max}]$, dual/concave/dual-concave/dual-convex Lagrangians (`IsConcaveIBMultiplier`, `IsConcaveIBLagrangianMinimizer`), Proposition 4 convex–concave multiplier conversion on `MarkovEncoder`, Power/Exponential/Shifted-Exponential IB Lagrangian maximizers, Definition 10 $\mu$-strong convexity, $u''$ bounds, and shifted-exponential compression stability $|r - r^*| = |\log(\eta \beta_{\mathrm{sh\text{-}exp}} / f')| / \eta$ | `Papers/arxiv_1911_11000/DualLagrangians.lean` |
| Formalization notes verification (`## Formalization Notes`) | Genuine-carrier counterexamples and amended statements for Definition 7 (L202), Remark 2 (L315), and Theorem 3 (L661–665) | `Papers/arxiv_1911_11000/ErrataCounterexamples.lean` |
