# Integrality over ideal semifiltrations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg's preprint *Integrality over ideal semifiltrations* (`arXiv:1907.06125v1`, 2019-07-13).

## Formalization Notes

All formalizable statements in Sections 0–5 of Darij Grinberg's *Integrality over ideal semifiltrations* (`arXiv:1907.06125v1`, `integrality-merged.tex`, compiled text prior to `\end{document}`) hold as stated, with one minor discrepancy in an unnumbered prose remark immediately following Corollary 1.13.

### 1. Prose remark following Corollary 1.13 (`integrality-merged.tex`, lines 1885–1889)

- **Source passage (`arXiv:1907.06125v1`, `integrality-merged.tex`, lines 1885–1889)**:
  > Corollary 1.13 generalizes a folklore fact about integrality, which states that if $B$ is an $A$-algebra, and if an invertible $v \in B$ satisfies $v^{-1} \in A[v]$, then $v$ is integral over $A$. (Indeed, this latter fact follows from Corollary 1.13 by setting $u = v^{-1}$.)

- **Note**: Setting $u = v^{-1}$ in Corollary 1.13 (with $v u = 1$, which is $1$-integral over $A$) shows that $u = v^{-1}$ is integral over $A$, not $v$. Writing $v^{-1} \in A[v]$ means $v^{-1} = \sum_{i=0}^{n-1} b_i v^i$ for some $n \ge 1$ and $b_i \in A$; multiplying both sides by $v^{-(n-1)}$ yields the monic relation $v^{-n} = \sum_{i=0}^{n-1} b_i v^{i-(n-1)} = \sum_{i=0}^{n-1} b_i (v^{-1})^{n-1-i}$, which shows that $v^{-1}$ is $n$-integral over $A$, whereas $v$ need not be integral over $A$.

- **Counterexample (`Papers/arxiv_1907_06125/RingIntegrality.lean`)**:
  Take $A = \mathbb{Z}$, $B = \mathbb{Q}$, and $v = 1/2 \in \mathbb{Q}$. Then $v$ is invertible in $\mathbb{Q}$ and $v^{-1} = 2 \in \mathbb{Z} \subseteq \mathbb{Z}[1/2]$ is $1$-integral over $\mathbb{Z}$, yet $v = 1/2$ is not integral over $\mathbb{Z}$. Formalized in:
  - `not_isIntegral_half_int_rat`: proves $(1/2 : \mathbb{Q})^{-1} \in \mathbb{Z}[1/2]$ and $\neg \mathrm{IsIntegral}\;\mathbb{Z}\;(1/2 : \mathbb{Q})$.
  - `erratum_folklore_counterexample`: proves $\mathrm{IsUnit}\;(1/2 : \mathbb{Q}) \land (1/2 : \mathbb{Q})^{-1} \in \mathbb{Z}[1/2] \land \mathrm{IsIntegral}\;\mathbb{Z}\;(1/2 : \mathbb{Q})^{-1} \land \neg \mathrm{IsIntegral}\;\mathbb{Z}\;(1/2 : \mathbb{Q})$.

- **Amended statement (`Papers/arxiv_1907_06125/RingIntegrality.lean`)**:
  - `isNIntegral_inv_of_inv_mem_adjoin`: if $v \cdot v_{\mathrm{inv}} = 1$ in $B$ and $v_{\mathrm{inv}} = \sum_{i=0}^{n-1} b_i v^i$ with $n > 0$ and $b_i \in A$, then $v_{\mathrm{inv}}$ is $n$-integral over $A$.
  - `isIntegral_inv_of_inv_mem_adjoin`: if $v \in B^\times$ and $v^{-1} \in A[v]$, then $v^{-1}$ is integral over $A$ (applied to $(1/2 : \mathbb{Q})^{-1}$ in `isNIntegral_half_inv_int_rat` and `isIntegral_half_inv_int_rat`).

## Source & Attribution

- **Title**: *Integrality over ideal semifiltrations*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1907.06125v1 (`arXiv:1907.06125v1`, 2019-07-13); arXiv math.AC (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries in Sections 0 through 5 of `integrality-merged.tex` (`arXiv:1907.06125v1`, compiled text prior to `\end{document}`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Boundary & zero-ring generality**: Formal degree-$n$ monicity is modeled by `IsMonicOfFormalDegree P n` (`P.natDegree ≤ n ∧ P.coeff n = 1`), agreeing with `Polynomial.IsMonicOfDegree P n` over nontrivial rings (`isMonicOfFormalDegree_iff_isMonicOfDegree`) and remaining valid over the zero ring (which occurs as $A[v]$ when $B = \{0\}$).
- **Rees-algebra bijection (Proposition 2.10)**: The paper omits the proof of Proposition 2.10; the formalization supplies a complete proof equipping $A[X]$ with its standard degree grading (`polyGrade`, `instPolyGradedAlgebra`) and establishing the equivalence `idealSemifiltrationEquivGradedSubalgebra`.
- **Constructive Lombardi lemma (Lemma 5.1)**: `lemma18` is proved using double strong induction (`Nat.strongRecOn`) on the exponents, matching the detailed proof structure, and covers all $n = 0$, $m = 0$, $\mu = 0$, and $\nu = 0$ boundary cases subject to $0 < \mu + \nu$.
- **Note**: One unnumbered prose remark immediately following Corollary 1.13 (`integrality-merged.tex`, lines 1885–1889) swaps $v$ and $v^{-1}$; see `## Formalization Notes` and `erratum_folklore_counterexample` in `RingIntegrality.lean`.

## Module Mapping

| Paper section | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §0 Definitions & notations | Definitions 0.1–0.2, Lemma 0.3, Definitions 0.4–0.6 | `Papers/arxiv_1907_06125/RingIntegrality.lean` | `IsNGenerated`, `span_range_le_of_forall_mem`, `superring_algebraMap_apply`, `superring_smul_def` |
| §1 Integrality over rings | Theorem 1.1, Definition 1.2, Lemma 1.3, Proposition 1.4, Theorems 1.5–1.7, Lemma 1.8, Corollaries 1.9–1.10, Theorem 1.11, Corollaries 1.12–1.13 | `Papers/arxiv_1907_06125/RingIntegrality.lean` | `IsMonicOfFormalDegree`, `IsNIntegral`, `theorem1_tfae`, `lem_adj`, `prop_integr_u_v`, `theorem4`, `theorem5a`, `lem_monic_shift`, `theorem5b`, `theorem5c`, `cor_neg_int`, `cor_sub_int`, `theorem2`, `corollary3`, `corollary6`, `isNIntegral_inv_of_inv_mem_adjoin`, `erratum_folklore_counterexample` |
| §2 Ideal semifiltrations | Definition 2.1, Example 2.2, Definition 2.3, Propositions 2.4–2.5, Definitions 2.6–2.7, Lemma 2.8, Remark 2.9, Proposition 2.10, Theorems 2.11–2.14, Lemma 2.15, Theorem 2.16, Convention 2.17, Lemmas 2.18–2.19 | `Papers/arxiv_1907_06125/Semifiltration.lean` | `IsIdealSemifiltration`, `isIdealSemifiltration_pow`, `isIdealSemifiltration_const_succ`, `IsNIntegralOver`, `isNIntegral_of_isNIntegralOver`, `isNIntegralOver_bot_pow_iff`, `semifiltrationReesAlgebra`, `lem_rees_mult`, `polyGrade`, `idealSemifiltrationEquivGradedSubalgebra`, `theorem7`, `theorem8a`, `theorem8b`, `lem_I`, `theorem8c`, `lem_J`, `lem_K`, `theorem9a`, `theorem9b` |
| §3 Two ideal semifiltrations | Theorems 3.1–3.4, Lemma 3.5 | `Papers/arxiv_1907_06125/TwoSemifiltrations.lean` | `theorem10a`, `theorem10b`, `theorem11a`, `theorem11b`, `theorem12`, `lem_I'`, `theorem13` |
| §4 Acceleration | Theorems 4.1–4.4 | `Papers/arxiv_1907_06125/TwoSemifiltrations.lean` | `theorem14`, `theorem15a`, `theorem15b`, `theorem16`, `theorem17` |
| §5 Lombardi's lemma | Lemmas 5.1–5.3, Theorems 5.4–5.6, Lemma 5.7, second proof of Corollary 1.12 | `Papers/arxiv_1907_06125/Lombardi.lean` | `lemma18`, `lemma19`, `lemma20`, `theorem21`, `theorem22`, `lem_N_a`, `lem_N_b`, `theorem23a`, `theorem23b`, `corollary3_second_proof` |
