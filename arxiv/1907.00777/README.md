# Statistical convergence of nets through directed sets (`arXiv:1907.00777`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy, *Statistical
convergence of nets through directed sets* (`arXiv:1907.00777`), verified **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or sorrys.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor wording notes identified
during the Lean 4 formalization of AR. Murugan, J. Dianavinnarasi, and C. Ganesa Moorthy,
*Statistical convergence of nets through directed sets* (`arXiv:1907.00777`, DOI
`10.32323/ujma.539127`), compiled from `main.tex`. All
refutations, counterexamples, and amended statements below are formalized and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_1907_00777/Errata.lean` (under `namespace Papers.arxiv_1907_00777`).

### Summary of Statement Discrepancies

#### 1. Example 2.7 (`main.tex:175–177`): Divisibility order $(\mathbb{N}_+, \mid)$

Example 2.7 considers $D = \mathbb{N}_+$ ordered by divisibility ($m \le n \iff m \mid n$), denoted
`DivPNat` in Lean. While $(\mathbb{N}_+, \mid)$ and $(\mathbb{N}_+ \setminus \{1\}, \mid)$ do
satisfy the standing conditions `(D1)`–`(D2)` (`divPNat_isDirectedDensityBase`,
`divPNatGtOne_isDirectedDensityBase`), and $(\mathbb{N}_+ \setminus \{1\}, \mid)$ does satisfy
condition `(*)` (`divPNatGtOne_hasPosUpperUpsetDensity`), three statements on `ll. 175–177` for
$(\mathbb{N}_+, \mid)$ do not hold as written:

1. **Downset formula for $m = k^i$ (`main.tex:177`)**: For $k \in \mathbb{N}_+ \setminus \{1\}$ and
   $m = k^i$ ($i > 1$), the source writes
   $D_m = \{n \in \mathbb{N}_+ : n \le m\} = \{1, k, 2k, \dots, k^i\}$ and $A \cap D_m = \{1\}$ for
   $A = \{n \in \mathbb{N}_+ : k \nmid n\}$.
   - *Counterexample*: For $k = 6$, $i = 2$, $m = 36$, the divisor $2$ belongs to $D_{36}$ and is
     neither $1$ nor divisible by $6$, so $2 \in A \cap D_{36}$ and $A \cap D_{36} \neq \{1\}$;
     moreover $24 = 4 \cdot 6 \le 36$ does not divide $36$, so $D_{36} \neq \{1, 6, 12, \dots, 36\}$
     (and even for prime $k = p$, $D_{p^i} = \{1, p, p^2, \dots, p^i\}$ rather than multiples
     $\{1, p, 2p, \dots, p^i\}$).
   - *Formal verification*: `erratum_ex27_dm_formula_false` (`Papers/arxiv_1907_00777/Errata.lean`).

2. **Upper density and nonexistence of $\delta(A; D)$ for $A = \{n \mid k \nmid n\}$ (`main.tex:176–177`)**:
   The source computes $\limsup_{m \to \infty} |A \cap D_m| / |D_m| = 1$ using non-multiples $m \in
   \mathbb{N}_+ \setminus k\mathbb{N}_+$ and concludes that $\delta(A; \mathbb{N}_+)$ does not
   exist.
   - *Diagnosis*: Taking $m \to \infty$ along the usual order on $\mathbb{N}_+$ evaluates the
     empirical density along a sequence cofinal for $\le_{\mathbb{N}}$ (`empiricalDensity = 1`
     whenever $k \nmid m$, verified in `erratum_ex27_usual_order_empirical_one` and
     `erratum_ex27_usual_order_cofinal_one`). Under Definition 2.1, however, limits in
     $(\mathbb{N}_+, \mid)$ are taken along the directed order filter of `DivPNat`: once $k \mid m$,
     the factor $p^{\nu_p(m)}$ contributes $\nu_p(m) + 1$ divisors, of which only $\nu_p(k)$ fail to
     be divisible by $p^{\nu_p(k)}$, so $|A \cap D_m| / |D_m| \le \sum_{p \mid k} \nu_p(k) /
     (\nu_p(m) + 1) \to 0$ as $m \to \infty$ in `DivPNat`.
   - *Amended result*: Every principal upset `Set.Ici k` in `DivPNat` has asymptotic density $1$
     (`divPNat_hasDensity_Ici_one`), so $A = (\mathrm{Ici}\, k)^c$ has asymptotic density
     $\delta(A; \mathrm{DivPNat}) = 0$ and upper asymptotic density $0 \neq 1$
     (`erratum_ex27_density_exists_zero`, `erratum_ex27_upper_density_zero`,
     `erratum_ex27_upper_density_ne_one`, `erratum_ex27_density_exists`).

3. **Case $k = 1$ (`main.tex:177`)**: The source writes
   $A = \{n \in \mathbb{N}_+: n \text{ is not greater than or equal to } 1\} = \mathbb{N}_+ \setminus
   \{1\}$ and $\delta(A; \mathbb{N}_+) = 1$.
   - *Discrepancy*: Under divisibility, $1 \mid n$ for every $n \in \mathbb{N}_+$, so
     $\{n \in \mathrm{DivPNat} \mid \neg (1 \le n)\} = \emptyset$ (having density $0 \neq 1$),
     whereas the literal complement $\mathbb{N}_+ \setminus \{1\} = \{1\}^c$ has density $1$.
   - *Formal verification*: `erratum_ex27_k_one_set_empty` and `divPNat_hasDensity_compl_one`.

#### 2. Section 5 (`main.tex:364–366`): Reciprocal-gauge neighborhood sets $N_U$

For a topological vector space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, Section 5
defines on the bounded net space $M = \{(x_\alpha)_{\alpha \in D} : \{x_\alpha\} \text{ bounded}\}$
and each balanced neighborhood $U \in \mathcal{N}_0(X)$:
\[
  p_U((x_\alpha)) = \sup\{\lambda \ge 0: \forall \alpha \in D,\, \lambda x_\alpha \in U\},
  \qquad
  N_U = \{(x_\alpha) \in M: p_U((x_\alpha)) < 1\},
\]
and asserts (`main.tex:366`) that $\{N_U\}$ forms a local base at $0$ making $M$ a topological vector
space.

- *Discrepancy*: For the zero net $x = 0$, $\lambda \cdot 0 = 0 \in U$ holds for all $\lambda \ge 0$,
  so $p_U(0) = \infty$ (unbounded above in $\mathbb{R}$, hence $\top$ in $[0, \infty]$). Thus
  $0 \notin N_U$ and $N_U \notin \mathcal{N}_0(M)$ (`erratum_sec5_not_nhds_zero`,
  `not_mem_recipGauge_lt_one_zero`), and $\{N_U\}$ is not a local base at $0$
  (`erratum_sec5_not_local_base`). Writing $q_U(x) = \inf\{r > 0 : \forall \alpha,\, x_\alpha \in rU\}$
  for the Minkowski gauge, we have $p_U(x) = q_U(x)^{-1}$ in $[0, \infty]$
  (`recipGauge_eq_inv_minkowskiGauge`), so $N_U = \{x \in M : 1 < q_U(x)\}$ is the exterior of the
  closed unit $q_U$-ball (`erratum_sec5_recip_lt_one_mem_iff`, `erratum_sec5_recip_lt_one_iff`).
- *Concrete witness*: On $D = \mathbb{N}_+$, $X = \mathbb{R}$, $U = (-1, 1)$, we have $p_U(0) =
  \infty$, $0 \notin N_U$, $N_U \notin \mathcal{N}_0(M)$ (`erratum_sec5_real_witness`), and the
  constant net $x_2 \equiv 2$ satisfies $p_U(x_2) = 1/2 < 1$ ($x_2 \in N_U$) while $(1/2) \cdot x_2
  \equiv 1$ satisfies $p_U((1/2) x_2) = 1 \not< 1$ (`erratum_sec5_real_witness_not_balanced`), so
  $N_U$ is nonempty and not balanced.
- *Amended formulation*: Replacing `< 1` by `1 <` in $N_U$ gives
  $\widetilde{N}_U = \{x \in M : 1 < p_U(x)\} = \{x \in M : q_U(x) < 1\}$ (`correctedNetNhds`),
  which satisfies $B_{\frac{1}{2} U} \subseteq \widetilde{N}_U \subseteq B_U$ and forms a
  neighborhood basis at $0$ inducing the canonical topology of uniform convergence on $M$
  (`erratum_sec5_corrected_basis`, `hasBasis_nhds_zero_correctedNetNhds`,
  `hasBasis_nhds_zero_minkowskiGauge`, `hasBasis_nhds_zero_uniformBox`). Under this basis, $M$ is a
  TVS (`boundedNetSpace_continuousAdd`, `boundedNetSpace_continuousSMul`), complete whenever $X$ is
  complete (`boundedNetSpace_completeSpace`), and $M_{cy}$, $M_{ct}$ (when $X$ is complete), and
  $M_0$ are closed linear subspaces (`isClosed_statCauchySubspace`,
  `isClosed_statConvergentSubspace`, `isClosed_statNullSubspace`).

### Minor Notation and Wording Notes

- **Remark 4.7 (`main.tex:329`)**: The text reads "A net
  $(x_\alpha)_{\alpha \in D}$ is Cauchy in $X$ if and only if for every neighbourhood $U$ of $0$
  there is a $\gamma \in D$ such that $\delta(\{\alpha \in D: x_\alpha - x_\gamma \notin U,
  \alpha \ge \gamma\}; D) = 0$." The density-zero formula on `l. 332` and its application in
  Propositions 4.8 and 4.9 show that "statistically Cauchy in $X$" is intended; this is formalized
  in `isStatCauchyNet_iff_nhds_zero_tvs` (`Papers/arxiv_1907_00777/StatCauchy.lean`).

## Source & Attribution

- **Title**: *Statistical convergence of nets through directed sets*
- **Author(s)**: AR. Murugan, J. Dianavinnarasi, C. Ganesa Moorthy
- **Copyright**: Copyright © 2019 AR. Murugan, J. Dianavinnarasi, C. Ganesa Moorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.00777 (`arXiv:1907.00777v1`, submitted 2019-06-28); DOI: https://doi.org/10.32323/ujma.539127; Universal Journal of Mathematics and Applications, 2019
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Findings

This formalization covers all definitions, propositions, examples, remarks, and section results in
`main.tex` (Sections 1–5), built over canonical `Mathlib` order,
filter, topological, uniform, and topological-vector-space types and reusable directed-density
infrastructure in `PaperLib/Topology/UniformSpace/StatisticalConvergence/`. All paper declarations
reside inside `namespace Papers.arxiv_1907_00777`.

Two statement discrepancies in the compiled source text do not hold literally as stated and are
accompanied by compiling counterexamples and amended formulations in `Errata.lean` and
`## Formalization Notes`:

1. **Example 2.7 (`main.tex:175–177`, divisibility order on positive integers)**: The explicit
   enumeration of divisors of $k^i$, the claim that $\overline{\delta}(A; (\mathbb{N}_+, \mid)) = 1$
   (and nonexistence of $\delta(A; (\mathbb{N}_+, \mid))$) for $A = \{n \mid k \nmid n\}$, and the
   identification of $\{n \mid 1 \nleq n\}$ with $\mathbb{N}_+ \setminus \{1\}$ do not hold along the
   divisibility directed order (in fact $\delta((D^k)^c; (\mathbb{N}_+, \mid)) = 0$ for every
   $k \ge 1$). Meanwhile, the condition `(*)` conclusion for $(\mathbb{N}_+ \setminus \{1\}, \mid)$
   holds as stated (`divPNatGtOne_hasPosUpperUpsetDensity`).
2. **Section 5 (`main.tex:364–366`, neighborhood basis $N_U = \{x \in M \mid p_U(x) < 1\}$)**:
   Since $p_U(0) = \infty$, $0 \notin N_U$ and $N_U$ is never a neighborhood of $0$ in $M$.
   Reversing the inequality to $\{x \in M \mid 1 < p_U(x)\} = \{x \in M \mid q_U(x) < 1\}$
   (`correctedNetNhds`) yields the neighborhood basis at $0$ making $M$ a complete topological vector
   space (when $X$ is complete) with closed subspaces $M_{cy}$, $M_{ct}$, and $M_0$.

Additionally, Remark 4.7 (`main.tex:329`) contains a minor wording slip ("is Cauchy in $X$" where
"is statistically Cauchy in $X$" is intended), formalized in `isStatCauchyNet_iff_nhds_zero_tvs`.

## File Inventory

### Paper Formalization (`namespace Papers.arxiv_1907_00777`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1907_00777/Density.lean` | Sections 1–2 (`(D1)`–`(D2)`, Def. 2.1 – Def. 2.8) | `IsDirectedDensityBase`, `lowerDensity`, `upperDensity`, `HasDensity`, `ncard_Iic_finThree_pnat`, `hasDensity_diag_finThree_pnat`, `pnat_density_classical`, `isDirectedDensityBase_prod`, `hasDensity_prod_univ`, `hasDensity_prod_zero`, `hasDensity_Ici_one_pnat_pi`, `DivPNat`, `DivPNatGtOne`, `divPNat_hasDensity_Ici_one`, `divPNatGtOne_hasPosUpperUpsetDensity`, `SatisfiesConditionStar` |
| `Papers/arxiv_1907_00777/Convergence.lean` | Section 3 (Def. 3.1 – Rem. 3.9) | `IsStatConvergent`, `ordinary_not_implies_stat_witness`, `isStatConvergent_unique`, `isStatConvergent_prod_iff`, `isStatConvergent_common_prod_iff`, `isStatConvergent_pi_prod_iff`, `isStatConvergent_pi_iff`, `isStatConvergent_comp_continuousAt`, `isStatConvergent_add_prod`, `isStatConvergent_smul_prod`, `isStatConvergent_add`, `isStatConvergent_smul`, group/ring/algebra extensions |
| `Papers/arxiv_1907_00777/StatCauchy.lean` | Section 4 (Def. 4.1 – Prop. 4.9) | `IsStatCauchyNet`, `isStatCauchyNet_of_cauchy`, `isStatCauchyNet_of_isStatConvergent`, `isStatCauchyNet_prod_diag`, `isStatCauchyNet_iff_prod`, `isStatCauchyNet_prod`, `isStatCauchyNet_prod_iff`, `isStatCauchyNet_prod_sharpness`, `isStatCauchyNet_common_prod_iff`, `isStatCauchyNet_comp_uniformContinuous`, `isStatCauchyNet_iff_nhds_zero_tvs`, `isStatCauchyNet_add_prod`, `isStatCauchyNet_add` |
| `Papers/arxiv_1907_00777/NetSpaces.lean` | Section 5 (TVS $M$, $M_{cy}$, $M_{ct}$, $M_0$) | `BoundedNetSpace`, `statCauchySubspace`, `statConvergentSubspace`, `statNullSubspace`, `recipGauge`, `minkowskiGauge`, `uniformBoxNhds`, `correctedNetNhds`, `hasBasis_nhds_zero_correctedNetNhds`, `boundedNetSpace_continuousAdd`, `boundedNetSpace_continuousSMul`, `boundedNetSpace_completeSpace`, `isClosed_statCauchySubspace`, `isClosed_statConvergentSubspace`, `isClosed_statNullSubspace` |
| `Papers/arxiv_1907_00777/Errata.lean` | Formalization notes counterexamples & repairs | `erratum_ex27_dm_formula_false`, `erratum_ex27_density_exists_zero`, `erratum_ex27_upper_density_ne_one`, `erratum_ex27_usual_order_empirical_one`, `erratum_ex27_k_one_set_empty`, `erratum_sec5_not_nhds_zero`, `erratum_sec5_not_local_base`, `erratum_sec5_recip_lt_one_iff`, `erratum_sec5_real_witness`, `erratum_sec5_real_witness_not_balanced`, `erratum_sec5_corrected_basis` |
| `## Formalization Notes` | Formalization notes documentation | Statement discrepancies, counterexamples, and amended statements |

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/Topology/UniformSpace/StatisticalConvergence/DirectedDensity.lean`:
  `PaperLib.Order.HasFiniteIic`, `PaperLib.Order.HasInfiniteIci`,
  `PaperLib.Order.HasPosUpperUpsetDensity`, `PaperLib.Order.empiricalDensity`,
  `PaperLib.Order.lowerAsymptoticDensity`, `PaperLib.Order.upperAsymptoticDensity`,
  `PaperLib.Order.HasAsymptoticDensity`, `PaperLib.Order.asymptoticDensity`, and
  product/projection/cancellation laws.
- `PaperLib/Topology/UniformSpace/StatisticalConvergence/Convergence.lean`:
  `PaperLib.Filter.statFilter`, `PaperLib.Filter.TendstoStat`,
  `PaperLib.ContinuousAt.tendstoStat`, product and algebraic-topological laws, and
  `PaperLib.Order.SpineWithLeaves`.
- `PaperLib/Topology/UniformSpace/StatisticalConvergence/StatCauchy.lean`:
  `PaperLib.UniformSpace.IsStatCauchy`, `PaperLib.Filter.TendstoStat.isStatCauchy`,
  `PaperLib.UniformSpace.isStatCauchy_iff_prod`, product criteria, uniform continuity preservation,
  and TVS closure.
- `PaperLib/Topology/UniformSpace/StatisticalConvergence/BoundedNetSpace.lean`:
  `PaperLib.UniformFun.boundedNetSubmodule`, `PaperLib.UniformFun.statCauchySubmodule`,
  `PaperLib.UniformFun.statConvergentSubmodule`, `PaperLib.UniformFun.statNullSubmodule`,
  `PaperLib.UniformFun.uniformBox`, `PaperLib.UniformFun.netGauge`,
  `PaperLib.UniformFun.netRecipGauge`, local basis equivalences, completeness, and closedness
  results.

## Building

```bash
lake build Papers_arxiv_1907_00777
```
