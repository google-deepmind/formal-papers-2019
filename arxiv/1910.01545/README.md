# Formalization of `arXiv:1910.01545v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Universal Approximation by Neural Networks with Uniform Guarantees on Approximation of Infinite Dimensional Maps*
- **Author(s)**: William H. Guss, Ruslan Salakhutdinov
- **Copyright**: Copyright © 2019 William H. Guss, Ruslan Salakhutdinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.01545 (`arXiv:1910.01545v1`); arXiv cs.LG (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_1910_01545` depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Every numbered definition, lemma, proposition, theorem, and
corollary in `arXiv:1910.01545v1` is formalized inside `namespace Papers.arxiv_1910_01545` using
canonical upstream carriers from Mathlib, TauCeti, and PaperLib (`EuclideanSpace ℝ (Fin d)`,
`C(K, ℝ)`, `MeasureTheory.volume.comap Subtype.val`, `NeuralNetwork.AffineLayer`,
`NeuralNetwork.ANN.singleHiddenLayerMulti`, `MeasureTheory.signedRieszMarkovEquiv`, and
`TauCeti.exists_finset_isCover_of_subset_closedBall`).

Numbering throughout follows the paper's compiled `jmlr2e.sty` single shared theorem counter
(Definition 1, Theorems 2–5, Corollary 6, Definition 7, Proposition 8, Lemma 9, Theorem 10,
Lemma 11, and Appendix Lemma 12). Where claims in `arXiv:1910.01545v1` require clarified
hypotheses or do not hold verbatim as stated, `## Formalization Notes` below and
[`Papers/arxiv_1910_01545/Errata.lean`](Papers/arxiv_1910_01545/Errata.lean) document the
discrepancies with compiling counterexamples and the repaired theorems.

## Module Map

- [`Papers/arxiv_1910_01545/Layers.lean`](Papers/arxiv_1910_01545/Layers.lean): Definition 1
  (`OperatorLayer`, `FunctionalLayer`, `BasisLayer`), two-layer network realizations
  (`realizeOperatorNet`, `realizeFunctionalBasisNet`, `realizeBasisNet`), approximate/exact
  diagram commutativity (`ApproxCommutesOn`, `ExactlyCommutesOn`), and `HasFullLebesgueSupport`
  (including `hasFullLebesgueSupport_closedBall`).
- [`Papers/arxiv_1910_01545/SampleFactorization.lean`](Papers/arxiv_1910_01545/SampleFactorization.lean):
  Definition 7 (`SampleFactorization`, `SampleFactorizable`), explicit nodal partition-of-unity
  interpolation (`pointEvalCLM`, `pouBasis`, `pouInterpCLM`), Lemma 9
  (`exists_sampleFactorization_of_isCompact`, `sampleFactorizable_of_isCompact`,
  `exists_sampleFactorization_lipschitz_bound`), and Proposition 8 (`inducedFiniteMap`,
  `realizedFactorMap`, `map_factorization`).
- [`Papers/arxiv_1910_01545/LayerApproximation.lean`](Papers/arxiv_1910_01545/LayerApproximation.lean):
  Appendix Lemma 12 (`riesz_weakStar_representation`,
  `dominated_integral_operator_representation`) and Lemma 11
  (`exists_functionalLayer_approx_clm`, `exists_operatorLayer_approx_clm`,
  `basisLayer_of_affine`, `basisLayer_of_affine_exact`, `layer_approximation`).
- [`Papers/arxiv_1910_01545/MainResults.lean`](Papers/arxiv_1910_01545/MainResults.lean):
  Theorem 10 (`neural_map_factorization`), Theorem 2 (`universal_approximation_operator_layers`,
  `closure_operatorNet_eq`), Theorem 3 (`universal_approximation_functional_basis_layers`,
  `closure_functionalBasisNet_eq`), and Theorem 4 (`universal_approximation_basis_layers`,
  `universal_approximation_basis_layers_pi`, `closure_basisNet_eq`).
- [`Papers/arxiv_1910_01545/SampleComplexity.lean`](Papers/arxiv_1910_01545/SampleComplexity.lean):
  Theorem 5 (`finite_nn_uniform_operator_approximation`,
  `finite_nn_uniform_operator_approximation_of_lipschitz_cover`), Arzelà–Ascoli compactness
  (`lipschitz_bounded_isCompact`), and repaired Corollary 6
  (`lipschitz_operator_sample_complexity`).
- [`Papers/arxiv_1910_01545/Errata.lean`](Papers/arxiv_1910_01545/Errata.lean): Self-contained
  counterexamples for Formalization Notes 1–3 (`sqrtUnitInterval`,
  `not_lipschitzWith_sqrt_unitInterval`, `exists_affine_interp_no_uniform_approx`,
  `dirac_not_absolutelyContinuous_of_ne`, `no_finite_measure_dominating_identity_operator`,
  `not_isCompact_lipschitzSet`, `lipschitz_modulus_inv_quarter`,
  `lipschitz_modulus_inv_quarter_ne`).

## Formalization Notes

The notes below record statement discrepancies and clarified hypotheses in William H. Guss and
Ruslan Salakhutdinov, *On Universal Approximation by Neural Networks with Uniform Guarantees on
Approximation of Infinite Dimensional Maps* (`arXiv:1910.01545v1`), together with compiling
counterexamples in [`Papers/arxiv_1910_01545/Errata.lean`](Papers/arxiv_1910_01545/Errata.lean)
and repaired formalizations in the corresponding modules.

---

### 1. Lipschitzness and Interpolator Quantifier in Lemma 9 and Theorem 5

- **Source location**: `sections/proofs.tex:75-119` (Lemma 9, specifically `sections/proofs.tex:93`)
  and `sections/problem_setup.tex:67-83` (Theorem 5, specifically `sections/problem_setup.tex:67-72`
  and `sections/problem_setup.tex:79-82`).
- **Discrepancies**:
  1. In the proof of Lemma 9 (`sections/proofs.tex:93`), the paper states that by compactness of
     $K \subset \mathbb{R}^d$, every $f' \in \mathcal{X}(K) \subseteq C(K)$ is uniformly continuous
     "and therefore has finite Lipschitz parameters $L_f$", and Theorem 5 defines
     $\ell(\epsilon) = \max\{L_f : f \in \mathcal{C}(E \cup D[E], \psi(\epsilon))\}$ for general
     compact $E \subset C(K)$.
  2. Immediately before Theorem 5 (`sections/problem_setup.tex:67`), the paper introduces
     $\mathsf{Interp}_{S_Y}: \mathbb{R}^M \to \mathcal{Y}$ as *any* affine map interpolating its
     input at the points in $S_Y$. Universal quantification over arbitrary affine interpolators
     does not hold as stated, because an oscillatory or unstable affine interpolator can blow up
     between sample nodes regardless of how the finite network chooses nodal outputs.
- **Counterexamples** (`Papers/arxiv_1910_01545/Errata.lean`):
  1. `Papers.arxiv_1910_01545.not_lipschitzWith_sqrt_unitInterval`: On the compact domain
     $K = [0, 1] \subset \mathbb{R}$, the continuous function $f(x) = \sqrt{x}$ belongs to
     $C([0, 1], \mathbb{R})$ (`sqrtUnitInterval`), so $\{f\}$ is compact, yet for every $L \ge 0$
     choosing $x = (n+1)^{-2}$ with $n > L$ gives $|f(x) - f(0)| / |x - 0| = n + 1 > L$.
  2. `Papers.arxiv_1910_01545.exists_affine_interp_no_uniform_approx`: On $K = [-1, 1]$ with node
     $x_0 = 0$, the affine interpolator $\mathsf{Interp}(y)(t) = y_0 + 10 t$ satisfies
     $\mathsf{Interp}(y)(x_0) = y_0$ for all $y \in \mathbb{R}$, yet no map
     $G : \mathbb{R} \to \mathbb{R}$ makes $\phi \mapsto \mathsf{Interp}(G(\phi(x_0)))$
     uniformly $1$-approximate the zero operator on $\{0\}$.
- **Formalization**: Lemma 9 (`exists_sampleFactorization_of_isCompact` in
  `SampleFactorization.lean`), Lemma 11 (`exists_functionalLayer_approx_clm`,
  `exists_operatorLayer_approx_clm` in `LayerApproximation.lean`), and Theorem 5
  (`finite_nn_uniform_operator_approximation` in `SampleComplexity.lean`) use the Heine–Cantor
  modulus of uniform continuity of the finitely many net centers on compact $K$ directly, without
  assuming Lipschitz constants exist. For Theorem 5, the universal quantifier over arbitrary affine
  interpolators $\mathsf{Interp}_{S_Y}$ is weakened to existential existence of a stable continuous
  linear partition-of-unity interpolator (`pouInterpCLM`, with operator norm $\le 1$). The
  quantitative cover-radius bound is proved separately under explicit Lipschitz hypotheses in
  `exists_sampleFactorization_lipschitz_bound` and
  `finite_nn_uniform_operator_approximation_of_lipschitz_cover` (binding the sample nodes to the
  cover via `Set.range x = (S : Set K)`).

---

### 2. Undominated Measure-Domination Step in Appendix Lemma 12

- **Source location**: `sections/appendix.tex:9-43` (Appendix Lemma 12, specifically
  `sections/appendix.tex:29` and `sections/appendix.tex:32-35`).
- **Discrepancy**: Appendix Lemma 12 asserts that for an arbitrary bounded linear operator
  $Q : C(K) \to C(K')$, there exists a single Borel regular measure $\nu$ and a family
  $W(t, \cdot) \in L^1(\nu)$ representing $(Qf)(t) = \int_K f(s) W(t, s)\,d\nu(s)$. In the proof
  (`sections/appendix.tex:29`), the paper argues from $\|\mu_t\| \le \|\mu_r\|$ to
  "Thus $\mu_t \ll \mu_r$", and then sums maximal measures over compacta in $K'$ to obtain a
  single dominating measure $\nu$.
- **Counterexamples** (`Papers/arxiv_1910_01545/Errata.lean`):
  1. `Papers.arxiv_1910_01545.dirac_not_absolutelyContinuous_of_ne`: For any distinct points
     $t \neq r \in [0, 1]$, the Dirac measures $\delta_t, \delta_r$ satisfy
     $\|\delta_t\| = \|\delta_r\| = 1$, yet $\delta_t(\{t\}) = 1 \neq 0 = \delta_r(\{t\})$, so
     $\delta_t \not\ll \delta_r$.
  2. `Papers.arxiv_1910_01545.no_finite_measure_dominating_identity_operator`: Taking
     $K = K' = [0, 1]$ and $Q = \mathrm{id}_{C([0,1])}$ (bounded linear with $\|Q\| = 1$), no
     finite Borel measure $\nu$ on $[0, 1]$ and kernel $W : [0, 1] \times [0, 1] \to \mathbb{R}$
     can satisfy $f(t) = \int_{[0,1]} f(s) W(t, s)\,d\nu(s)$ for all $t \in [0, 1]$ and
     $f \in C([0, 1], \mathbb{R})$, since testing with tent functions around $t$ forces
     $\nu(\{t\}) > 0$ for uncountably many $t \in [0, 1]$, contradicting finiteness of $\nu$.
- **Repair** (`LayerApproximation.lean`): `riesz_weakStar_representation` formalizes the valid
  Riesz–Markov–Kakutani Jordan representation and weak* continuity of $Q$, and
  `dominated_integral_operator_representation` proves the Radon–Nikodym kernel representation
  $Q f t = \int_K f(s) W(t, s)\,d\nu(s)$ with $W(t, \cdot) \in L^1(\nu)$ under an explicit uniform
  domination hypothesis $|Q f t| \le C(t) \int_K |f|\,d\nu$ by a finite Borel measure $\nu$.
  Moreover, Lemma 11 (`exists_functionalLayer_approx_clm`, `exists_operatorLayer_approx_clm`)
  bypasses Lemma 12 directly by approximating each coordinate functional against Lebesgue measure
  via continuous normalized bump kernels, so no downstream theorems are omitted.

---

### 3. Non-Compactness, Scaling, and Bound Direction in Corollary 6

- **Source location**: `sections/problem_setup.tex:82`, `sections/problem_setup.tex:86-87`, and
  `sections/proofs.tex:211-214` (Corollary 6).
- **Discrepancies**:
  1. The proof (`sections/proofs.tex:212`) asserts "Since $\mathcal{L}_\lambda(K)$ is compact"
     for the unbounded set $\mathcal{L}_\lambda(K) = \{f \in C(K) : \mathrm{Lip}(f) \le \lambda\}$,
     and applies Theorem 5 without assuming that $D$ preserves $\lambda$-Lipschitzness on its
     image or that $K$ is nonempty.
  2. While `sections/problem_setup.tex:82` defines $\psi(\epsilon) = \omega^{-1}_{D|_E}(\epsilon/4)/4$
     in general, `sections/proofs.tex:212` evaluates this for $\Lambda$-Lipschitz $D$ as
     $\psi(\epsilon) = \epsilon 16 / \Lambda$ instead of $\epsilon / (16\Lambda)$, and
     `sections/problem_setup.tex:86` accordingly places $\Lambda$ in the denominator rather than
     the numerator of the covering radius ratio.
  3. Corollary 6 (`sections/problem_setup.tex:86`) writes
     $M > \left(2 + 32 \frac{\mathrm{diam}(K)\lambda}{\Lambda\epsilon}\right)^d$ as a lower bound
     on the sufficient width $M$, whereas the volumetric covering argument bounds the minimal cover
     cardinality from *above*; also, a general compact set $K \subset \mathbb{R}^d$ need not lie
     in a ball of radius $\mathrm{diam}(K)/2$ (for example, an equilateral triangle in
     $\mathbb{R}^2$ has circumradius $\mathrm{diam}(K)/\sqrt{3} > \mathrm{diam}(K)/2$).
- **Counterexamples** (`Papers/arxiv_1910_01545/Errata.lean`):
  1. `Papers.arxiv_1910_01545.not_isCompact_lipschitzSet`: For any nonempty pseudometric space
     $K$ and $\lambda \ge 0$, $\{f \in C(K, \mathbb{R}) \mid \mathrm{LipschitzWith}\,\lambda\,f\}$
     contains all constant functions and therefore is not compact.
  2. `Papers.arxiv_1910_01545.lipschitz_modulus_inv_quarter` and
     `Papers.arxiv_1910_01545.lipschitz_modulus_inv_quarter_ne`: For $\Lambda, \epsilon > 0$,
     $(\epsilon / (4\Lambda)) / 4 = \epsilon / (16\Lambda) \neq 16\epsilon / \Lambda$.
- **Repair** (`SampleComplexity.lean`):
  1. `lipschitz_bounded_isCompact` proves via Arzelà–Ascoli that the uniformly bounded Lipschitz
     family $E = \{f \in C(K, \mathbb{R}) \mid \mathrm{LipschitzWith}\,\lambda\,f \wedge \forall u, |f(u)| \le R\}$
     is compact.
  2. `lipschitz_operator_sample_complexity` formalizes the repaired Corollary 6 for a nonempty
     compact domain $K \subset \mathbb{R}^d$ and globally $\Lambda$-Lipschitz operator $D$
     preserving $\lambda$-Lipschitzness on $E$, yielding an explicit two-layer finite neural
     network and partition-of-unity interpolator on a shared sample set of size
     $$M \le \left(1 + \frac{32\,\mathrm{diam}(K)\max(\Lambda, 1)(\lambda + 1)}{\epsilon}\right)^d.$$

---

### 4. Domain Support, Layer Composition, and Error-Budget Clarifications

- **Full Lebesgue support in Theorems 2 and 3 and Lemma 11** (`sections/problem_setup.tex:36-51`,
  `sections/proofs.tex:171-188`, `sections/appendix.tex:55`): The proof of Lemma 11 divides by
  $\mu(B_r(x))$ for $x \in K$. On Lebesgue-null compact sets such as $K = \{0\} \subset \mathbb{R}$,
  Lebesgue integral operators vanish identically and cannot separate distinct continuous functions.
  The formalization makes the hypothesis `HasFullLebesgueSupport K` explicit in Lemma 11
  (`exists_functionalLayer_approx_clm`, `exists_operatorLayer_approx_clm`, `layer_approximation`)
  as well as in Theorems 2 and 3 (`universal_approximation_operator_layers`,
  `closure_operatorNet_eq`, `universal_approximation_functional_basis_layers`,
  `closure_functionalBasisNet_eq`), and verifies it for positive-radius closed balls
  (`hasFullLebesgueSupport_closedBall`). In Theorem 2, the formalization also fixes index typos in
  the statement ($v \in K''$, $b \in C(K'')$, $b' \in C(K')$) and uses jointly continuous
  `OperatorLayer` kernels.
- **Hidden-layer bias and composition order in Theorem 4** (`sections/problem_setup.tex:54-59`):
  Equation (4) omits the hidden-layer bias $+ b_i$ inside $g(W_i^\top x + b_i)$ even though
  $b \in \mathbb{R}^N$ is quantified in the theorem prose (without $+ b_i$, universality fails for
  odd activations such as $\sin$), and line 58 swaps the composition order to
  $T^{\mathfrak{n}} \circ g \circ T^{\mathfrak{b}}$. The formalization restores $+ b_i$ and uses
  the well-typed composition $T^{\mathfrak{b}} \circ g \circ T^{\mathfrak{n}}$ (`realizeBasisNet`).
- **Error-budget factors in Proposition 8 and Theorem 10** (`sections/proofs.tex:39-70`,
  `sections/proofs.tex:128-166`): Proposition 8 takes an $(\epsilon/2)$-sample factorization on
  $F(E)$ (rather than $\epsilon$), and Theorem 10 accordingly takes an $(\epsilon/4)$-sample
  factorization on $F(E)$ (rather than $\epsilon/2$), so that the triangle inequality stays
  strictly below $\epsilon$.
