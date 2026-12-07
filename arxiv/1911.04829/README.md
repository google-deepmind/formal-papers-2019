# Formalization of *On Leinster groups of order $pqrs$* (`arXiv:1911.04829v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sekhar Jyoti Baishya, *On Leinster groups of order $pqrs$*
(`arXiv:1911.04829v1`, 2019-11-12, `CC0 1.0`), inside `namespace Papers.arxiv_1911_04829`.
All definitions, lemmas, propositions, theorems, remarks, examples, and concluding
classifications from the compiled LaTeX source (`main.tex`, ending at `\end{document}`)
are verified completely under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero additional axioms.
The finite group isomorphism checks proved by GAP in the source paper (orders $60$, $132$, $364$,
$380$, and $56$) are proved constructively in Lean. Two source statements with missing
side hypotheses are repaired with explicit hypotheses and accompanied by compiling counterexamples
documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On Leinster groups of order pqrs*
- **Author(s)**: Sekhar Jyoti Baishya
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1911.04829 (`arXiv:1911.04829`, version `arXiv:1911.04829v1`); arXiv math.GR (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

Note on source authorship metadata: the compiled LaTeX source (`main.tex`) names sole author
Sekhar Jyoti Baishya (`Ashish Kumar Das*` appears only in `%`-commented lines outside the
compiled document).

## Canonical Shared Carriers

- `Group.IsLeinster`, `Group.normalSubgroupCount` ($\tau(G)$), `Group.normalSubgroupOrderSum`
  ($\sigma(G)$), `Group.leinsterFiftySix` ($C_7 \rtimes C_8$) from
  `PaperLib.GroupTheory.Finite.{LeinsterGroup,LeinsterPrimePower,LeinsterNormalBound}`
- `Subgroup.normalSublattice`, `QuotientGroup.normalSublatticeOrderIsoIci` from
  `PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice`
- `QuaternionGroup` from `PaperLib.GroupTheory.SpecificGroups.Quaternion`
- `Group.card_eq_prime_mul_card_commutator_mul_card_center`,
  `Group.exists_normal_complement_of_isCyclic_sylow_minFac` from
  `PaperLib.GroupTheory.Finite.PrimeIndexAbelian`
- `Multiplicative (ZMod n)`, `Sylow`, `commutator G` from `Mathlib`

## Module Overview

- `Papers/arxiv_1911_04829/Introduction.lean`: Section 1 preliminary results (`thm_aqt`, `thm_alg`,
  `thm_alg_zmod`, `thm_mul`, `thm_sjb`, repaired `thm_zumud1` with `zumud1_counterexample`,
  `thm_sqfree`), Section 2 `rem_125_odd_normalSubgroups`, `rem_125_odd_order`, and verification of
  $Q_{20} \times C_{19}$ and $Q_{28} \times C_{13}$ (`isLeinster_quaternion20_prod_c19`,
  `isLeinster_quaternion28_prod_c13`).
- `Papers/arxiv_1911_04829/OrderPSqQRNormal.lean`: normal-sublattice uniqueness, divisor indexing
  (`p2qrDiv`), and commutator/center reductions for order $p^2 q r$.
- `Papers/arxiv_1911_04829/OrderPSqQRSylow.lean`: Section 2 `lem_506` ($T_p \not\trianglelefteq G$),
  `lem_6` ($|[G, G]| \neq r$), and `lem_60` ($|[G, G]| \neq qr$).
- `Papers/arxiv_1911_04829/OrderPSqQR.lean`: Section 2 `lem_61` ($|[G, G]| \neq pq$),
  `lem_62` ($|[G, G]| \neq pr$), and `thm_56` (classification of Leinster groups of order
  $p^2 q r$).
- `Papers/arxiv_1911_04829/OrderPQRSBase.lean`: squarefree-order sublattice infrastructure,
  Section 3 repaired `lem_51` ($H \times C_{2p}$ non-Leinster for nontrivial squarefree $H$),
  and `lem_51_counterexample` ($H = \mathrm{Unit}$).
- `Papers/arxiv_1911_04829/OrderPQRSBound.lean`: Section 3 `lem_52` ($8 \le \tau(G) \le 10$ for
  Leinster groups of order $pqrs$, $p < q < r < s$).
- `Papers/arxiv_1911_04829/OrderPQRSAnalysis.lean`: Section 3 `rem_133` and `lem_511`
  (elimination of $\tau(G) = 8$).
- `Papers/arxiv_1911_04829/OrderPQRSHelpers.lean`: shared commutator-quotient correspondence and
  the `770`-denominator order-sum upper bound for $\tau(G) \in \{9, 10\}$.
- `Papers/arxiv_1911_04829/OrderPQRSTauNine.lean`: Section 3 `rem_123` and `lem_257`
  (elimination of $\tau(G) = 9$).
- `Papers/arxiv_1911_04829/OrderPQRSMain.lean`: Section 3 `rem_923`, `lem_757` ($\tau(G) = 10$),
  `thm_711` (no group of order $pqrs$ with $p < q < r < s$ is Leinster), `prop_911` (order
  $p^3 q$), and Conclusion 3.11 (`concl_1711` / `concl_1711_summary`, leaving the open patterns
  $a b^2 c$ and $a b c^2$ explicitly open as in the paper).

## Source-to-Lean Correspondence

| Source item | Lean declaration(s) | File |
| :--- | :--- | :--- |
| Theorem 1.1 | `thm_aqt` | `Introduction.lean` |
| Theorem 1.2 | `thm_alg`, `thm_alg_zmod` | `Introduction.lean` |
| Theorem 1.3 | `thm_mul` | `Introduction.lean` |
| Theorem 1.4 | `thm_sjb` | `Introduction.lean` |
| Theorem 1.5 | `thm_zumud1`, `zumud1_counterexample` | `Introduction.lean` |
| Theorem 1.6 | `thm_sqfree` | `Introduction.lean` |
| Section 2 examples | `card_quaternion20_prod_c19`, `isLeinster_quaternion20_prod_c19`, `card_quaternion28_prod_c13`, `isLeinster_quaternion28_prod_c13` | `Introduction.lean` |
| Remark 2.1 | `rem_125_odd_normalSubgroups`, `rem_125_odd_order` | `Introduction.lean` |
| Lemma 2.2 | `lem_506` | `OrderPSqQRSylow.lean` |
| Lemma 2.3 | `lem_6` | `OrderPSqQRSylow.lean` |
| Lemma 2.4 | `lem_60` | `OrderPSqQRSylow.lean` |
| Lemma 2.5 | `lem_61` | `OrderPSqQR.lean` |
| Lemma 2.6 | `lem_62` | `OrderPSqQR.lean` |
| Theorem 2.7 | `thm_56` | `OrderPSqQR.lean` |
| Lemma 3.1 | `lem_51`, `lem_51_counterexample` | `OrderPQRSBase.lean` |
| Lemma 3.2 | `lem_52` | `OrderPQRSBound.lean` |
| Remark 3.3 | `rem_133` | `OrderPQRSAnalysis.lean` |
| Lemma 3.4 | `lem_511` | `OrderPQRSAnalysis.lean` |
| Remark 3.5 | `rem_123` | `OrderPQRSTauNine.lean` |
| Lemma 3.6 | `lem_257` | `OrderPQRSTauNine.lean` |
| Remark 3.7 | `rem_923` | `OrderPQRSMain.lean` |
| Lemma 3.8 | `lem_757` | `OrderPQRSMain.lean` |
| Theorem 3.9 | `thm_711` | `OrderPQRSMain.lean` |
| Proposition 3.10 | `prop_911` | `OrderPQRSMain.lean` |
| Conclusion 3.11 | `concl_1711`, `concl_1711_summary` | `OrderPQRSMain.lean` |

## Formalization Notes

Statement discrepancies and proof-level observations between the compiled LaTeX source
(`main.tex`, `arXiv:1911.04829v1`, 2019-11-12) of Sekhar Jyoti Baishya, *On Leinster groups of
order $pqrs$*, and the Lean 4 formalization in `Papers.arxiv_1911_04829`.

### Statement Discrepancies (Repaired with Compiling Counterexamples)

#### 1. Theorem 1.5 (Section 1, Berkovich–Zhmud Lemma 4, `main.tex:113–115`)

- **Source statement**: *"If a finite group $G$ has an abelian normal subgroup of prime index
  $p$, then $|G| = p |G'| |Z(G)|$."*
- **Discrepancy**: The non-abelian hypothesis on $G$ is omitted (Berkovich and Zhmud,
  *Characters of Finite Groups, Part 1*, Ch. 22, Lemma 4, assumes $G$ is non-abelian). When
  $G$ is abelian, $|G'| = 1$ and $|Z(G)| = |G|$, so $p |G'| |Z(G)| = p |G| \neq |G|$.
- **Counterexample**: `Papers.arxiv_1911_04829.zumud1_counterexample`
  (`Papers/arxiv_1911_04829/Introduction.lean`), witnessing $G = \mathbb{Z}/4\mathbb{Z}$
  (`Multiplicative (ZMod 4)`) with abelian normal subgroup $A = \langle 2 \rangle$ of prime
  index $2$, where $|G| = 4$ while $2 |G'| |Z(G)| = 8$.
- **Formalization repair**: `Papers.arxiv_1911_04829.thm_zumud1` includes
  `(hnc : ¬ IsMulCommutative G)`. Every invocation in Section 2 (`lem_506`, `lem_61`, `lem_62`)
  applies to a non-abelian Leinster group (non-abelianity established via `thm_alg`).

#### 2. Lemma 3.1 (Section 3, `main.tex:230–237`)

- **Source statement**: *"Let $H$ be a group of squarefree order and $p$ be any odd prime,
  $p \nmid |H|$. If $G = H \times C_{2p}$, then $G$ is not Leinster."*
- **Discrepancy**: The hypothesis that $H$ is nontrivial (`1 < |H|`) is omitted. When $H$ is the
  trivial group (`|H| = 1`, which is squarefree) and $p = 3$ ($3 \nmid 1$), the product
  $H \times C_6 \cong C_6$ is a cyclic Leinster group. (In the source proof, the odd-$|H|$
  branch deduces from $3 \mid |G|$ and $2 \mid |G|$ that $G$ has two distinct prime-index
  normal subgroups obstructing the Leinster property, which assumes $|H| > 1$.)
- **Counterexample**: `Papers.arxiv_1911_04829.lem_51_counterexample`
  (`Papers/arxiv_1911_04829/OrderPQRSBase.lean`), taking $H = \mathrm{Unit}$, $p = 3$, and
  $C = \mathbb{Z}/6\mathbb{Z}$ (`Multiplicative (ZMod 6)`), satisfying every literal assumption
  while `Group.IsLeinster (Unit × Multiplicative (ZMod 6))` holds.
- **Formalization repair**: `Papers.arxiv_1911_04829.lem_51` includes `[Nontrivial H]`. Its
  only paper application (`lem_52` in `Papers/arxiv_1911_04829/OrderPQRSBound.lean`) supplies a
  normal subgroup $A$ of order $a b$ ($a, b$ primes), which is nontrivial.

### Proof-Level Observations (No Statement Changes)

The compiled theorem statements below are true as written; only their internal proofs or minor
cross-reference details are strengthened or adjusted during formalization:

- **Lemmas 3.6 & 3.8 (`main.tex:375–384, 453–462`)**: Both proofs contain minor cross-reference
  typos in the $qr < 2s$ branch: Lemma 3.6 (`main.tex:381`) cites "(e) and (f) of Remark 3.5"
  (Remark 3.5 has parts (a)–(e) only; parts (d) and (e) are intended), and Lemma 3.8
  (`main.tex:459`) repeats "(e) and (f) of Remark 3.5" instead of citing Remark 3.7. In addition,
  Lemma 3.8's displayed upper bound (`main.tex:455, 461`) implicitly relies on $G$ having at most
  $3$ normal subgroups of order a product of two primes (not explicitly recorded in Remark 3.7,
  though valid when $\tau(G) = 10$), so that the remaining $4$ proper normal subgroups (of prime
  order $\le s = |G|/(2qr) \le |G|/70$, together with $\{1\}$ where $1 < |G|/70$) contribute at
  most $4|G|/70$. In the formalization, `pqrs_orderSum_bound_two_primes_commutator`
  (`Papers/arxiv_1911_04829/OrderPQRSHelpers.lean`) avoids counting the two-prime-order subgroups
  by bounding every normal subgroup outside $\{\bot, \top\}$, the two prime-index subgroups, and
  at most one subgroup each of index $2q, 2r, 2s, qr$ via index $\ge q s \ge 5 \cdot 11 = 55$,
  yielding $770\,\sigma(G) \le (14(\tau(G) - 4) + 1442)|G| + 770$, which closes both
  $\tau(G) = 9$ (`lem_257`) and $\tau(G) = 10$ (`lem_757`).
- **Remark 3.7(d) (`main.tex:439`)**: When eliminating prime-order $|G'|$, the source text writes
  out the order-sum equations for only two subcases—$|G'| = q$ with remaining prime-order normal
  subgroup $|K| = r$, giving $s = \frac{1 + r + 3q + 3qr}{qr - 3q}$, and $|G'| = r$ with
  $|K| = s$, giving $s = \frac{1 + 3r + 3qr}{qr - 3r - 1}$—omitting the complementary $|K|$
  subcases as well as $|G'| = s$, and concludes with a garbled claim that $q > 13$ (which neither
  follows from these equations nor yields a contradiction). In the formalization, `rem_923_d`
  (`Papers/arxiv_1911_04829/OrderPQRSMain.lean`) eliminates every prime case $|G'| \in \{q, r, s\}$
  and every possible remaining prime-order normal subgroup $|K|$ uniformly via
  `exists_prime_normal_of_tau_ten_commutator_prime` (together with
  `not_commutator_eq_qrs_of_tau_ten` for $|G'| = qrs$), establishing $|G'| \in \{qr, qs, rs\}$
  unconditionally.
- **Remarks 3.3(a) & 3.5(c) (`main.tex:271, 338`)**: In the $|G'| = qrs$ subcase (with $p = 2$),
  the source invokes Theorem 1.5 to conclude $|Z(G)| = 1$ and that $G$ is dihedral without first
  proving that $G'$ is abelian. The formalization (`rem_133_a` in
  `Papers/arxiv_1911_04829/OrderPQRSAnalysis.lean` and `rem_123_c` in
  `Papers/arxiv_1911_04829/OrderPQRSTauNine.lean`) eliminates $|G'| = qrs$ directly by bounding
  the normal-subgroup order sum via `sum_five_subset_le` and `sum_six_subset_le`.
- **Theorem 2.7 & Proposition 3.10 (`main.tex:214, 218, 484`)**: All finite-group uniqueness and
  non-existence checks attributed to GAP in the source paper (orders $60$, $132$, $364$, $380$,
  and $56$) are proved constructively in Lean under standard Lean axioms.
