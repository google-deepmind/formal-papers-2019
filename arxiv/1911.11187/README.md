# Formalization of `arXiv:1911.11187v1`: Reverse Integral Hardy Inequality on Metric Measure Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Aidyn Kassymov, Michael Ruzhansky, and Durvudkhan
Suragan, *Reverse integral Hardy inequality on metric measure spaces* (`arXiv:1911.11187v1`), proved
from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Upfront Scope Summary**: All definitions from the paper (metric measure spaces with polar
coordinates, the extended-real negative-power convention $0^q = +\infty$ and $(+\infty)^q = 0$ for
$q < 0$ of Remark 2.3, reverse integral Hardy operators, Muckenhoupt-type infimum constants $D_1$
and $D_2$, homogeneous Lie groups, hyperbolic spaces, and constant-curvature Cartan–Hadamard
manifolds) together with the upstream functional inequalities in Section 2 (Theorem 2.1 reverse
Hölder inequality, Theorem 2.2 reverse integral Minkowski inequality, and the Step 2 variational
supremum identity) are formalized and proved. Because Step 1 of Theorem 2.4 (`main.tex:419-421`) and
Step 1 of Theorem 2.5 (`main.tex:566-567`) apply reverse Minkowski with negative exponent $q/p < 0$
to characteristic functions $\chi_{\{s < r\}}$ and $\chi_{\{r < s\}}$—where $0^{q/p} = +\infty$ on
the complementary ray collapses the lower bound to $(+\infty)^{p/q} = 0$—the main sufficiency and
sharp-constant claims in Theorems 2.4–2.5 and Section 3 Corollaries 3.1–3.5 are false as stated on
every non-degenerate space. Each of Theorems 2.4–2.5 and Corollaries 3.1–3.5(i)–(iv) is formalized
with every standing and local hypothesis retained, accompanied by a public joint non-vacuity theorem
on a concrete non-degenerate model ($\mathbb{R}^2$, the non-abelian 3D Heisenberg Lie group
`TauCeti.Nil`, the hyperbolic plane `TauCeti.UpperHalfSpace ℝ`, and flat/negatively curved
Cartan–Hadamard manifolds) and a public disproof theorem; see `## Formalization Notes` for mathematical details.

## Formalization Notes

### Mathematical Errata for `arXiv:1911.11187v1`

This document records mathematical issues identified during the Lean 4 formalization of Aidyn
Kassymov, Michael Ruzhansky, and Durvudkhan Suragan, *Reverse integral Hardy inequality on metric
measure spaces* (`arXiv:1911.11187v1`). All upstream definitions, polar coordinate structures, and
preliminary reverse Hölder and reverse Minkowski inequalities in Section 2 are sound and proved from
standard Lean axioms; however, a subtle domain-of-positivity oversight in Step 1 of Theorem 2.4 and
Step 1 of Theorem 2.5 renders the sufficiency direction (`⇐`) and sharp-constant existence claims of
Theorems 2.4–2.5 and Section 3 Corollaries 3.1–3.5 false as stated on every non-degenerate metric
measure space with polar coordinates.

---

### 1. Root Cause: Negative Powers of Characteristic Functions in Reverse Minkowski

In Remark 2.3 (`main.tex:340-345`), the authors adopt the extended-real convention for negative
exponents $q < 0$:
$$0^q = (+\infty)^{-q} = +\infty, \qquad 0^{-q} = (+\infty)^q = 0,$$
formalized in `Papers.arxiv_1911_11187.ennreal_neg_rpow_zero_top`. Under this convention, if a
nonnegative measurable function $f \ge 0$ vanishes on a ball $B(a, r_0)$ of positive measure while
remaining positive on a subset of $X \setminus B(a, r_0)$ of positive measure, then for every
$x \in B(a, r_0)$ one has $B(a, |x|_a) \subseteq B(a, r_0)$ and therefore
$$\int_{B(a, |x|_a)} f(y)\,d\mu(y) = 0 \implies \left(\int_{B(a, |x|_a)} f(y)\,d\mu(y)\right)^q = 0^q = +\infty.$$
Since $u > 0$ a.e. and $\mu(B(a, r_0)) > 0$, integrating against $u(x)\,d\mu(x)$ yields $+\infty$,
and raising to the negative outer power $1/q < 0$ collapses the left-hand side of Eq. `(2.9)`
(`main.tex:356-357`) to $(+\infty)^{1/q} = 0$, whereas the right-hand side
$C \left(\int_X f^p v\,d\mu\right)^{1/p}$ is strictly positive for every $C > 0$.

Dually, for the conjugate operator in Eq. `(2.25)` (`main.tex:506-507`), taking
$f = \mathbf{1}_{B(a, r_0)}$ makes $\int_{X \setminus B(a, |x|_a)} f(y)\,d\mu(y) = 0$ for every
$x \in X \setminus B(a, r_0)$, which again forces the outer integral to $+\infty$ and the
$1/q$-power left-hand side to $0$, while the right-hand side is strictly positive. These two general
obstructions are proved in `Papers.arxiv_1911_11187.not_reverseHardyInequalityWith_of_ball_compl_pos`
and `Papers.arxiv_1911_11187.not_conjugateReverseHardyInequalityWith_of_ball_compl_pos`.

### Where the proof in `main.tex` breaks down

1. **Step 1 of Theorem 2.4 (`main.tex:419-425`)**: On lines `main.tex:419-421`, the authors rewrite
   the radial integral over $s \in (0, r)$ as an integral over $(0, \infty)$ against the
   characteristic function $\chi_{\{s : s < r\}}(r, s)$ and apply Theorem 2.2 (Eq. `(2.2)`,
   `main.tex:311-312`) with negative exponent $q/p < 0$:
   $$\left(\int_0^\infty \left(\int_0^\infty \chi_{\{s < r\}} H_3(s)\,ds\right)^{q/p} U(r)\,dr\right)^{p/q}
     \ge \int_0^\infty H_3(s) \left(\int_0^\infty \chi_{\{s < r\}}^{q/p} U(r)\,dr\right)^{p/q} ds.$$
   For each fixed $s > 0$ and every $r \in (0, s]$, one has $\chi_{\{s < r\}}(r, s) = 0$, so by
   Remark 2.3 (`main.tex:340-345`), $\chi_{\{s < r\}}(r, s)^{q/p} = 0^{q/p} = +\infty$ on $(0, s]$.
   Consequently, whenever $\int_0^s U(r)\,dr > 0$,
   $$\int_0^\infty \chi_{\{s < r\}}(r, s)^{q/p} U(r)\,dr = +\infty + \int_s^\infty U(r)\,dr = +\infty,$$
   and not $\int_s^\infty U(r)\,dr$ as written on `main.tex:422`. Raising $+\infty$ to the negative
   exponent $p/q < 0$ reduces the right-hand side of `main.tex:421` to the trivial lower bound $0$.

2. **Step 1 of Theorem 2.5 (`main.tex:565-571`)**: Analogously, on `main.tex:566-567`, applying
   reverse Minkowski with negative exponent $q/p < 0$ to $\chi_{\{r < s\}} H_3(s)$ produces
   $\chi_{\{r < s\}}^{q/p} = 0^{q/p} = +\infty$ for all $r \ge s$, so
   $\int_0^\infty \chi_{\{r < s\}}^{q/p} U(r)\,dr = +\infty$ rather than $\int_0^s U(r)\,dr$
   (`main.tex:568`), again collapsing the lower bound to $(+\infty)^{p/q} = 0$.

3. **Failure even for strictly positive continuous integrable test functions**: One cannot salvage
   Theorem 2.4 merely by restricting $f \ge 0$ to strictly positive continuous integrable functions
   $f > 0$ on $X$ (so that $\int_{B(0, |x|)} f(y)\,dy > 0$ for every $x \neq 0$ and the convention
   $0^q = +\infty$ is never invoked away from $x = 0$). On $\mathbb{R}^2$ with $p = 1/2$, $q = -1$,
   and $u = v = \mathrm{witnessWeight}$ (for which $0 < D_1 < +\infty$), testing the single strictly
   positive continuous integrable function $f = \mathrm{witnessWeight} > 0$ gives
   $\int_{B(0, \|x\|)} f(y)\,dy \le |B(0, 1)|\,\|x\|^2$ for $\|x\| < 1$, which makes the outer
   integral diverge to $+\infty$ and forces $\mathrm{reverseHardyLHS} = 0 < C \cdot \mathrm{reverseHardyRHS}$
   for every $C > 0$, as proved in
   `Papers.arxiv_1911_11187.not_reverse_hardy_even_for_strictly_positive_functions`.
   By contrast, the one-dimensional classical reverse Hardy inequality on $(0, \infty)$ holds only
   under a dual weight condition on $\int_0^s u(r)\,dr$ (rather than $\int_s^\infty u(r)\,dr$) or
   with conjugate integration domains.

---

### 2. Catalog of Refuted Results and Lean Verification

All standing and local hypotheses of each refuted result below are retained verbatim and paired with
a public joint non-vacuity theorem exhibiting a genuine non-degenerate space and parameters
satisfying every hypothesis simultaneously.

### Section 2: General Metric Measure Spaces

- **Theorem 2.4 (`main.tex:354-367`, equations `(2.9)`, `(2.10)`, `(2.11)`)**:
  - *Issue*: Claims that for $p \in (0, 1)$, $q < 0$, and weights $u, v > 0$ a.e. locally integrable
    on a metric measure space $\mathbb{X}$ with polar coordinates at $a$, Eq. `(2.9)` holds for
    all measurable $f \ge 0$ if and only if $D_1 > 0$, with optimal constant $C$ satisfying
    Eq. `(2.11)`. On $(\mathbb{R}^2, |\cdot|, \mathrm{volume})$ at $a = 0$ with $p = 1/2$, $q = -1$,
    and $u(x) = v(x) = (1 + \|x\|^2)^{-2}$, one has $D_1 > 0$ while no $C > 0$ satisfies
    Eq. `(2.9)` (even when restricted to strictly positive functions $f > 0$).
  - *Lean theorems*:
    - Joint non-vacuity: `Papers.arxiv_1911_11187.euclidean_d1_d2_nonvacuous`
    - Equivalence refutation: `Papers.arxiv_1911_11187.not_reverse_hardy_iff_d1_pos`
    - Sharp-constant interval refutation: `Papers.arxiv_1911_11187.not_reverse_hardy_constant_bounds`
    - Strictly positive test-function refutation:
      `Papers.arxiv_1911_11187.not_reverse_hardy_even_for_strictly_positive_functions`

- **Theorem 2.5 (`main.tex:504-518`, equations `(2.25)`, `(2.26)`)**:
  - *Issue*: Claims that under the same standing hypotheses on $(\mathbb{X}, d, \mu)$, the conjugate
    reverse integral Hardy inequality Eq. `(2.25)` holds for all measurable $f \ge 0$ if and only
    if $D_2 > 0$, with optimal constant in $[k(p, q) D_2, D_2]$. On $(\mathbb{R}^2, |\cdot|, \mathrm{volume})$
    with $p = 1/2$, $q = -1$, and $u(x) = v(x) = (1 + \|x\|^2)^{-2}$, one has $D_2 > 0$ while no
    $C > 0$ satisfies Eq. `(2.25)`.
  - *Lean theorems*:
    - Joint non-vacuity: `Papers.arxiv_1911_11187.euclidean_d1_d2_nonvacuous`
    - Equivalence refutation: `Papers.arxiv_1911_11187.not_conjugate_reverse_hardy_iff_d2_pos`
    - Sharp-constant interval refutation:
      `Papers.arxiv_1911_11187.not_conjugate_reverse_hardy_constant_bounds`

### Subsection 3.1: Homogeneous Lie Groups

- **Corollary 3.1 (`main.tex:665-682`, equation `(3.4)`)**:
  - *Issue*: Claims that on any homogeneous Lie group $\mathbb{G}$ of homogeneous dimension $Q$ with
    homogeneous quasi-norm $|\cdot|$, $q < 0$, and $p \in (0, 1)$, Eq. `(3.4)` holds for some
    $C > 0$ if and only if $\alpha + Q < 0$, $\beta(1 - p') + Q > 0$, and
    $\frac{Q + \alpha}{q} + \frac{Q + \beta(1 - p')}{p'} = 0$, with sharp constant bounds. In
    addition to inheriting the failure of Theorem 2.4, $\alpha + Q < 0$ makes the weight
    $|x|^\alpha$ non-locally-integrable at the identity ($\int_{B(0, r)} |x|^\alpha\,dx = +\infty$).
    Instantiated on the non-abelian 3D Heisenberg Lie group `TauCeti.Nil` ($Q = 4$, $p = 1/2$,
    $q = -1$, $\alpha = -8$, $\beta = 0$).
  - *Lean theorems*:
    - Joint non-vacuity (including non-commutativity):
      `Papers.arxiv_1911_11187.corollary_3_1_hypotheses_nonvacuous`
    - Equivalence refutation: `Papers.arxiv_1911_11187.not_corollary_3_1_iff`
    - Sharp-constant interval refutation: `Papers.arxiv_1911_11187.not_corollary_3_1_constant_bounds`

- **Corollary 3.2 (`main.tex:720-737`, equation `(3.11)`)**:
  - *Issue*: Claims the conjugate equivalence Eq. `(3.11)` under $\alpha + Q > 0$,
    $\beta(1 - p') + Q < 0$, and $\frac{Q + \alpha}{q} + \frac{Q + \beta(1 - p')}{p'} = 0$. Inherits
    the failure of Theorem 2.5 (and $\beta(1 - p') + Q < 0$ also makes $|x|^{\beta(1 - p')}$
    non-integrable near the identity). Refuted on the non-abelian 3D Heisenberg Lie group
    `TauCeti.Nil` ($Q = 4$, $p = 1/2$, $q = -1$, $\alpha = 0$, $\beta = -4$).
  - *Lean theorems*:
    - Joint non-vacuity (including non-commutativity):
      `Papers.arxiv_1911_11187.corollary_3_2_hypotheses_nonvacuous`
    - Equivalence refutation: `Papers.arxiv_1911_11187.not_corollary_3_2_iff`
    - Sharp-constant interval refutation: `Papers.arxiv_1911_11187.not_corollary_3_2_constant_bounds`

### Subsection 3.2: Hyperbolic Spaces

- **Corollary 3.3 (`main.tex:747-756`)**:
  - *Issue*: Claims that on hyperbolic space $\mathbb{H}^n$ with $q < 0$, $p \in (0, 1)$,
    $0 \le \alpha + n < 1$, $\beta(1 - p') + n > 0$, and
    $\frac{\alpha + n}{q} + \frac{\beta(1 - p') + n}{p'} \ge \frac{1}{q} + \frac{1}{p'}$, there
    exists $C > 0$ such that the $\sinh(|x|_a)$-weighted reverse Hardy inequality holds for all
    measurable $f \ge 0$. Refuted on the 2D hyperbolic upper half-plane `TauCeti.UpperHalfSpace ℝ`
    ($n = 2$, $p = 1/2$, $q = -1$, $\alpha = -3/2$, $\beta = -3/4$).
  - *Lean theorems*:
    - Joint non-vacuity: `Papers.arxiv_1911_11187.corollary_3_3_hypotheses_nonvacuous`
    - Disproof: `Papers.arxiv_1911_11187.not_corollary_3_3`

- **Corollary 3.4 (`main.tex:803-810`)**:
  - *Issue*: Claims the conjugate $\sinh(|x|_a)$-weighted reverse Hardy inequality on $\mathbb{H}^n$
    under $\alpha + n > 0$, $1 > \beta(1 - p') + n \ge 0$, and
    $\frac{\alpha + n}{q} + \frac{\beta(1 - p') + n}{p'} \ge \frac{1}{q} + \frac{1}{p'}$. Refuted on
    `TauCeti.UpperHalfSpace ℝ` ($n = 2$, $p = 1/2$, $q = -1$, $\alpha = -3/2$, $\beta = -3/4$).
  - *Lean theorems*:
    - Joint non-vacuity: `Papers.arxiv_1911_11187.corollary_3_4_hypotheses_nonvacuous`
    - Disproof: `Papers.arxiv_1911_11187.not_corollary_3_4`

### Subsection 3.3: Cartan–Hadamard Manifolds with Constant Sectional Curvature

- **Corollary 3.5 (`main.tex:864-894`, cases (i)–(iv))**:
  - *Issue*: Specializes Theorems 2.4–2.5 and Corollaries 3.1–3.4 to Cartan–Hadamard manifolds $M$
    of constant sectional curvature $K_M \le 0$ (`K_M = 0` in cases (i)–(ii) and `K_M < 0` in cases
    (iii)–(iv)). Cases (i)–(ii) are refuted on the flat 2D Cartan–Hadamard manifold
    `euclideanCartanHadamard2` ($K_M = 0$, $n = 2$), and cases (iii)–(iv) are refuted on the
    negatively curved 2D Cartan–Hadamard manifold `upperHalfSpaceHyperbolic2` ($K_M = -1 < 0$,
    $n = 2$).
  - *Lean theorems*:
    - Case (i) (`main.tex:866-870`): `Papers.arxiv_1911_11187.corollary_3_5_i_hypotheses_nonvacuous`,
      `Papers.arxiv_1911_11187.not_corollary_3_5_i`
    - Case (ii) (`main.tex:872-875`): `Papers.arxiv_1911_11187.corollary_3_5_ii_hypotheses_nonvacuous`,
      `Papers.arxiv_1911_11187.not_corollary_3_5_ii`
    - Case (iii) (`main.tex:876-884`):
      `Papers.arxiv_1911_11187.corollary_3_5_iii_hypotheses_nonvacuous`,
      `Papers.arxiv_1911_11187.not_corollary_3_5_iii`
    - Case (iv) (`main.tex:885-893`):
      `Papers.arxiv_1911_11187.corollary_3_5_iv_hypotheses_nonvacuous`,
      `Papers.arxiv_1911_11187.not_corollary_3_5_iv`

---

### 3. Minor Typographical Notes in `main.tex`

1. **`main.tex:662`**: The quasi-ball centered at $x \in \mathbb{G}$ is printed as
   $B(x, r) := \{x \in \mathbb{G} : |x^{-1} y| < r\}$ with $x$ bound inside set-builder notation in
   place of $y$; formalized as $\{y \in \mathbb{G} : |x^{-1} y| < r\}$ in
   `Papers.arxiv_1911_11187.HomogeneousLieGroup.quasiBall`.
2. **`main.tex:806-808` (Corollary 3.4)**: Writes $\mathbb{X} \setminus B(a, |x|_a)$ rather than
   $\mathbb{H}^n \setminus B(a, |x|_a)$ in the inner integral and omits the existential quantifier
   `there exists a positive constant C` before the displayed inequality (unlike Corollary 3.3 on
   `main.tex:752`); `Papers.arxiv_1911_11187.not_corollary_3_4` restores $\mathbb{H}^n$ and
   $\exists C > 0$ so the disproof targets the intended statement.
3. **`main.tex:869, 874, 878` (Corollary 3.5)**: Displays `|x|^\alpha` and `|x|^\beta` without the
   basepoint subscript $a$ in items (i) and (ii) (whereas `B(a, |x|_a)` retains $a$), and on
   `main.tex:878` writes `\sinh(|x|_a)` in prose before displaying `\sinh(\sqrt{-K_M}|x|_a)` in the
   equations on `main.tex:883, 892`; `Papers.arxiv_1911_11187.powerDistWeight` and
   `Papers.arxiv_1911_11187.sinhDistWeight` use the basepoint-consistent forms $|x|_a^\gamma$ and
   $(\sinh(\sqrt{-K_M}\,|x|_a))^\gamma$.

## Source & Attribution

- **Title**: *Reverse integral Hardy inequality on metric measure spaces*
- **Author(s)**: Aidyn Kassymov, Michael Ruzhansky, Durvudkhan Suragan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1911.11187 (`arXiv:1911.11187v1`); arXiv math.AP (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Sound Upstream Results

- `Defs.lean`:
  - Hölder conjugate $p' = \frac{p}{p - 1} < 0$ (`Papers.arxiv_1911_11187.conjugateExponent`),
    Remark 2.3 negative-power laws (`Papers.arxiv_1911_11187.ennreal_neg_rpow_zero_top`), and
    basepoint distance $|x|_a = d(a, x)$ (`Papers.arxiv_1911_11187.distFrom`).
  - Metric measure space polar decomposition Eq. `(1.4)`
    (`Papers.arxiv_1911_11187.PolarDecomposition`), instantiated on finite-dimensional normed
    spaces (`Papers.arxiv_1911_11187.normedSpacePolarDecomposition`) and Euclidean space
    $\mathbb{R}^n$ (`Papers.arxiv_1911_11187.euclideanPolarDecomposition`), together with the
    measure-splitting lemma `Papers.arxiv_1911_11187.PolarDecomposition.exists_radius_ball_pos_compl_pos`.
  - Extended-real reverse Hardy functionals (`reverseHardyLHS`, `conjugateReverseHardyLHS`,
    `reverseHardyRHS`), validity predicates (`ReverseHardyInequalityWith`,
    `ConjugateReverseHardyInequalityWith`), Muckenhoupt-type infimum constants $D_1, D_2$
    (`hardyConstantD1`, `hardyConstantD2`), and lower-bound factor $k(p, q) > 0$
    (`hardyLowerFactor`, `hardyLowerFactor_pos`).
- `ReverseInequalities.lean`:
  - **Theorem 2.1 (`main.tex:302-307`, Eq. `(2.1)`)**: Extended-real and real-valued reverse
    Hölder inequalities for $p \in (0, 1)$ (`Papers.arxiv_1911_11187.ennreal_reverse_holder_lintegral`,
    `Papers.arxiv_1911_11187.reverse_holder_real`) and non-vacuity on $(\mathbb{R}^2, \mathrm{volume})$
    (`Papers.arxiv_1911_11187.reverse_holder_real_nonvacuous`).
  - **Theorem 2.2 (`main.tex:309-314`, Eq. `(2.2)`)**: Extended-real and metric-measure reverse
    integral Minkowski inequalities for $q < 0$
    (`Papers.arxiv_1911_11187.ennreal_reverse_minkowski_lintegral`,
    `Papers.arxiv_1911_11187.reverse_minkowski_metric`) and non-vacuity on
    $(\mathbb{R}^2 \times \mathbb{R}^2, \mathrm{volume} \otimes \mathrm{volume})$
    (`Papers.arxiv_1911_11187.reverse_minkowski_metric_nonvacuous`).
  - **Step 2 Variational Supremum (`main.tex:486-496`, `613-622`)**: Proof that
    `hardyLowerFactor p q` equals $\sup_{\alpha \in (0, -1/p')} (-\alpha p')^{-1/q} (1 + \alpha p')^{-1/p'}$
    (`Papers.arxiv_1911_11187.hardyLowerFactor_isLUB`).
- `MainDisproofs.lean`: General zero-collapse obstructions (`not_reverseHardyInequalityWith_of_ball_compl_pos`,
  `not_conjugateReverseHardyInequalityWith_of_ball_compl_pos`), concrete integrable radial weight on
  $\mathbb{R}^2$ (`witnessWeight`), joint non-vacuity (`euclidean_d1_d2_nonvacuous`), and formal
  refutations of Theorems 2.4 and 2.5 (including strictly positive test functions $f > 0$).
- `HomogeneousGroups.lean` and `NilGroup.lean`: Bundled `HomogeneousLieGroup` carrier, general
  homogeneous-group reverse Hardy obstructions, concrete non-abelian instantiation
  `nilHomogeneousLieGroup` on the 3D Heisenberg Lie group `TauCeti.Nil` ($Q = 4$,
  `nil_not_mul_comm`), and joint non-vacuity + disproof theorems for Corollaries 3.1 and 3.2.
- `ManifoldConsequences.lean`: Connected metric measure space obstructions, bundled
  `CartanHadamardManifold` and `HyperbolicSpaceManifold` carriers, concrete instantiations on
  `TauCeti.UpperHalfSpace ℝ` (`upperHalfSpaceHyperbolic2`) and `EuclideanSpace ℝ (Fin 2)`
  (`euclideanCartanHadamard2`), and joint non-vacuity + disproof theorems for Corollaries 3.3, 3.4,
  and 3.5(i)–(iv).
