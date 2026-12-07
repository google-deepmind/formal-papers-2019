# Formalization of *Arboretum for a generalization of Ramanujan polynomials* (`arXiv:1905.02083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucas Randazzo, *"Arboretum for a generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`, `math.CO`, May 2019; compiled source `greg.tex`). All declarations reside in `namespace Papers.arxiv_1905_02083` under `Papers/arxiv_1905_02083/`.

## Source & Attribution

- **Title**: *Arboretum for a generalization of Ramanujan polynomials*
- **Author(s)**: Lucas Randazzo
- **Copyright**: Copyright © 2019 Lucas Randazzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.02083 (`arXiv:1905.02083v1`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The paper studies the four-variable generalized Ramanujan polynomials $Q_n(x, y, z, t)$ introduced by Chapoton and Guo–Zeng and their shifted counterparts $R_n(x, y, z, t) = Q_n(x, y + 1, z, t - 1)$, establishing bijective and generating-function interpretations across ordered planar trees $\mathcal{O}_n$, Greg trees $\mathcal{G}_n$, and rooted Cayley trees $\mathcal{C}_n$.

1. **`Papers/arxiv_1905_02083/Polynomials.lean`**: Defines the Cayley polynomials $C_n(y)$ (`cayleyPoly`), bivariate Ramanujan polynomials $P_n(x, y)$ (`ramanujanPoly`), Ramanujan's double sequence $\psi_k(r, x)$ (`ramanujanPsi`) and exponential generating function identity (`ramanujanSeriesLHS_eq_sum_ramanujanPsi`), generalized Ramanujan polynomials $Q_n(x, y, z, t)$ (`genRamanujanPoly`), Greg tree polynomials $H_n(y)$ (`gregTreePoly` and literal `gregTreePolyRaw`), and shifted polynomials $R_n(x, y, z, t)$ (`shiftGenRamanujanPoly`), along with recurrences, specializations, and Ward number identities (`shiftGenRamanujanPoly_eval_ward`).
2. **`Papers/arxiv_1905_02083/Trees.lean`**: Defines ordered planar trees `PlanarTree n` (`youngRoot`, `elderListCount`, `eld`, `impe`, `impp`, Figure 2 `fig2PlanarTree`) and rooted `SimpleGraph` Cayley trees `CayleyTree n` (`card_cayleyTree`, `beta`, `impe`, `impp`, `degRoot`, `gap`, `isLeading`, `lead_eq_sub_impe`).
3. **`Papers/arxiv_1905_02083/CanonicalPlanar.lean`**: Constructs the canonical elder-free planar representation (`cayleyToOrderedTree`) and proves `cayleyTreeEquivCanonPlanar`.
4. **`Papers/arxiv_1905_02083/PlanarTheoremCore.lean` & `PlanarTheorem.lean`**: Proves Theorem 2.5 (`genRamanujanPoly_eq_sum_planarTree`) expressing $Q_n(x, y, z, t)$ as a sum over $\mathcal{O}_{n+1}$.
5. **`Papers/arxiv_1905_02083/GregTrees.lean` & `GregQuotient.lean`**: Defines raw Greg trees `RawGregTree n` (Flight's labelled/unlabelled trees with unlabelled degree $\ge 3$), Euler vertex-count bounds, label-fixing isomorphism quotient `GregTree n`, Figure 1 (`fig1GregTree`), and the Cayley embedding `cayleyTreeEquivGregTreeZero`.
6. **`Papers/arxiv_1905_02083/GregInsertionCore.lean`, `GregInsertionRaw.lean`, `GregInsertion.lean`, & `GregTheorem.lean`**: Constructs the eight-case vertex insertion bijection `gregInsertEquiv`, proves Theorem 3.1 (`shiftGenRamanujanPoly_eq_sum_gregTree`), deduces the first equality of Proposition 2.7 (`gregTreePoly_eq_sum_gregTree`), and proves the phylogenetic Greg tree / Ward-number characterization (`phylogenetic_gregTree_iff`, `card_trivalent_phylogenetic_gregTree`, `shiftGenRamanujanPoly_eval_ward_gregTree`).
7. **`Papers/arxiv_1905_02083/CayleySelectionCore.lean`, `CayleyPhiAt.lean`, `CayleySelection.lean`, `CayleyRewritingCore.lean`, & `CayleyPhiBijection.lean`**: Defines selection functions `Sel T` over improper parents, single-parent subdivision `phiAt`, simultaneous subdivision `phi`, the terminating locally confluent max-$\beta$ contraction system `MaxBetaStep` and its unique normal form `psi` (via Newman's Lemma), and proves Lemma 4.2 (`phi_injective`) and the bijection `cayleySelEquivGregTree`.
8. **`Papers/arxiv_1905_02083/PlanarBijectionCore.lean`, `PlanarBijectionStep.lean`, & `PlanarBijection.lean`**: Formalizes the sibling-block transfer $\zeta_i$ (`zetaAt`, `PlanarTree.zetaAt`), its inverse $\zeta_i^{-1}$ (`zetaInvAt`, `PlanarTree.zetaInvAt`), commuting compositions `zeta` and `zetaInv`, the canonical planar tree `canonPlanar`, the partition of $\mathcal{O}_n$ into cells $Z(T)$ (`zetaPartitionSet`), and the bijective proof of Proposition 5.1 (`prop_capla`, `prop_capla_shifted`).
9. **`Papers/arxiv_1905_02083/CayleyTheorem.lean`**: Proves Theorem 4.1 (`shiftGenRamanujanPoly_eq_sum_cayleyTree`), the second equality of Proposition 2.7 (`gregTreePoly_eq_sum_cayleyTree`), Shor's theorem on rooted labelled trees (`cayleyPoly_eq_sum_rootedTree`), and the algebraic change-of-variables derivation of Proposition 5.1 (`prop_capla_of_th_qn_main2`).
10. **`Papers/arxiv_1905_02083/Errata.lean`**: Formalizes standard-Lean-axioms counterexamples for the five index, variable, and rewriting discrepancies documented in `## Formalization Notes` below, alongside unconditional non-vacuity witnesses (`exists_nondegenerate_gregTree_witness`, `exists_trivalent_phylogenetic_witness`).

## Source-to-Lean Correspondence (`greg.tex`)

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_1905_02083`) |
| :--- | :--- | :--- |
| Cayley polynomials $C_n(y)$ & $C_n(1) = n^{n-1}$ | Section 1 (`greg.tex:85–88`) | `cayleyPoly`, `cayleyPoly_eval_one` |
| Shor's rooted-tree formula for $C_n(y)$ | Section 1 (`greg.tex:88`) | `RootedTree`, `card_rootedTree`, `cayleyPoly_eq_sum_rootedTree` |
| Ramanujan polynomials $P_n(x, y)$ & $P_n(0, y) = C_n(y)$ | Section 1 (`greg.tex:89–92`) | `ramanujanPoly`, `ramanujanPoly_eval_zero_y` |
| Ramanujan's double sequence $\psi_k(r, x)$ & EGF | Section 1, Eq. (1) (`greg.tex:93–100`) | `ramanujanPsi`, `ramanujanSeriesLHS_eq_sum_ramanujanPsi`, `ramanujanPoly_eq_sum_ramanujanPsi` |
| Generalized Ramanujan polynomials $Q_n(x, y, z, t)$ | Section 1, Eq. (2) (`greg.tex:102–109`) | `genRamanujanPoly`, `genRamanujanPoly_eval_one_zero` (see `## Formalization Notes` §1) |
| Cayley trees $\mathcal{C}_n$ & $|\mathcal{C}_n| = n^{n-2}$ | Section 2 (`greg.tex:115`) | `CayleyTree`, `card_cayleyTree` |
| Planar trees $\mathcal{O}_n$ | Section 2 (`greg.tex:115–116`) | `PlanarTree` |
| Definition 2.1: Greg trees $\mathcal{G}_n$ & $\mathrm{unl}(T)$ (Flight) | Section 2 (`greg.tex:117–121`) | `RawGregTree`, `GregTree`, `GregTree.unl` |
| Figure 1: Greg tree of size 9 | Section 2 (`greg.tex:125–131`, `figures/atree.tex`) | `fig1RawGregTree`, `fig1GregTree`, `exists_nondegenerate_gregTree_witness` |
| Definition 2.2: $\beta_T(i)$ & improper edges in $\mathcal{C}_n \cup \mathcal{G}_n$ (Shor) | Section 2 (`greg.tex:137–141`) | `CayleyTree.beta`, `CayleyTree.impe`, `RawGregTree.beta`, `GregTree.impe` |
| Definition 2.3: Elder/younger vertices & improper edges in $\mathcal{O}_n$ | Section 2 (`greg.tex:145–153`) | `elderListCount`, `youngRoot`, `eld`, `impe` |
| Figure 2: Planar tree of size 14 | Section 2 (`greg.tex:155–161`, `figures/aplanar.tex`) | `fig2PlanarTree` |
| Definition 2.4: Improper parents $\mathrm{impp}(T)$ | Section 2 (`greg.tex:168–171`) | `impp`, `CayleyTree.impp`, `GregTree.impp` |
| Theorem 2.5 (Guo–Zeng) | Section 2 (`greg.tex:180–186`) | `genRamanujanPoly_eq_sum_planarTree` |
| Definition 2.6: Greg tree polynomials $H_n(y)$ & $H_{n+1}(y) = Q_n(1, y+1, 1, 0)$ | Section 2, Eqs. (3)–(4) (`greg.tex:190–201`) | `gregTreePoly`, `gregTreePoly_succ_eq_genRamanujanPoly` (see `## Formalization Notes` §2) |
| Proposition 2.7 (Josuat-Vergès) | Section 2, Eq. (5) (`greg.tex:205–211`) | `gregTreePoly_eq_sum_gregTree`, `gregTreePoly_eq_sum_cayleyTree` |
| Definition 2.8: Shifted polynomials $R_n(x, y, z, t)$ & specializations | Section 2, Eq. (6) (`greg.tex:215–222`) | `shiftGenRamanujanPoly`, `shiftGenRamanujanPoly_eval_one_one`, `shiftGenRamanujanPoly_eval_doubleFactorial`, `shiftGenRamanujanPoly_eval_ward` (see `## Formalization Notes` §3) |
| Definitions 2.9–2.10: Greater ancestors path $\mathrm{gap}(i)$ & leading vertices | Section 2 (`greg.tex:226–235`) | `CayleyTree.gap`, `CayleyTree.isLeading`, `RawGregTree.gap`, `GregTree.lead` (see `## Formalization Notes` §4) |
| Lemma 2.11: Leading vertices in Cayley trees | Section 2, Eq. (7) (`greg.tex:239–243`) | `CayleyTree.lead_eq_sub_impe` |
| Theorem 3.1 (Greg tree expansion of $R_n$) | Section 3, Eqs. (8)–(9) (`greg.tex:257–270`) | `shiftGenRamanujanPoly_eq_sum_gregTree` |
| Phylogenetic trees & Ward numbers $R_n(0, y, 0, 0)$ | Section 3 (`greg.tex:321`) | `phylogenetic_gregTree_iff`, `card_trivalent_phylogenetic_gregTree`, `shiftGenRamanujanPoly_eval_ward_gregTree`, `exists_trivalent_phylogenetic_witness` |
| Theorem 4.1 (Cayley tree expansion of $R_n$) | Section 4, Eq. (10) (`greg.tex:325–331`) | `shiftGenRamanujanPoly_eq_sum_cayleyTree` |
| Selection functions $\mathrm{Sel}(T)$, $\varphi_{a, S(a)}$, $\varphi(S, T)$, $\psi(G)$ | Section 4, Figure 3 (`greg.tex:335–362`, `figures/phinal.tex`, `figures/phi2.tex`) | `Sel`, `phiAt`, `phi`, `MaxBetaStep`, `psi` (see `## Formalization Notes` §5) |
| Lemma 4.2 (Injectivity of $\varphi$) | Section 4, Eqs. (11)–(12) (`greg.tex:369–390`) | `phi_injective`, `cayleySelEquivGregTree` |
| Proposition 5.1 (Cayley–planar identity) | Section 5, Eq. (13) (`greg.tex:430–439`) | `prop_capla`, `prop_capla_shifted`, `prop_capla_of_th_qn_main2` |
| Definition 5.2: Bijective sibling-block operations $\zeta_i$, $\zeta$, $\zeta^{-1}$ | Section 5, Figure 4 (`greg.tex:448–472`, `figures/zetanal.tex`, `figures/zeta2.tex`) | `zetaAt`, `zetaInvAt`, `PlanarTree.zetaAt`, `PlanarTree.zetaInvAt`, `zeta`, `zetaInv` |
| Definition 5.3: Canonical planar tree $\mathrm{R}(T)$ & cell identity | Section 5, Eq. (14) (`greg.tex:475–488`) | `cayleyToOrderedTree`, `canonPlanar`, `cayleyTreeEquivCanonPlanar`, `eq_zetacn` |

## Formalization Notes

Five minor typographical or convention discrepancies were noted in the compiled LaTeX source (`greg.tex`, `arXiv:1905.02083v1`). Each is locally repairable without affecting the main theorems; standard-Lean-axioms counterexamples to the literal source formulations and sharp repairs for all downstream results are verified in `namespace Papers.arxiv_1905_02083`.

### 1. Specialization of $Q_n(x, y, z, t)$ to Ramanujan's Polynomials $P_n(x, y)$ (`greg.tex:106`, `arXiv:1905.02083v1`)

- **Source text (`greg.tex:106`)**: *"verifying $Q_n(x, y, 0, 1) = P_n(x, y)$."*
- **Note**: Evaluating the recurrence in Eq. (2), $Q_{n+1}(x, y, z, t) = [x + nz + (y + t)(n + y\partial_y)] Q_n$ (`greg.tex:104`), at $n = 3$ gives $Q_3(x, y, 0, 1) = x^2 + 3xy + 3x + 3y^2 + 5y + 2$, whereas $P_3(x, y) = x^2 + 3xy + 3x + 3y^2 + 4y + 2$. The arguments $z$ and $t$ are transposed.
- **Repair**: Setting $(z, t) = (1, 0)$ yields $Q_n(x, y, 1, 0) = P_n(x, y)$ for all $n \ge 1$.
- **Lean declarations (`Papers.arxiv_1905_02083`)**: Counterexamples `genRamanujanPoly_eval_zero_one_three_ne` and `genRamanujanPoly_eval_zero_one_three_ne_eval_one_zero` (`Errata.lean`); repair `genRamanujanPoly_eval_one_zero` (`Polynomials.lean`).

### 2. Recurrence Relation for Greg Tree Polynomials $H_n(y)$ (Definition 2.6, Eqs. (3)–(5), Proposition 2.7; `greg.tex:193`, `200`, `209`, `arXiv:1905.02083v1`)

- **Source text (Definition 2.6, Eq. (3), `greg.tex:193`)**: $H_1 = 1$, $H_{n+1}(y) = (2n - 1 + (n + 1)y) H_n(x) + (1 + y)^2 H_n'(x)$.
- **Note**: Eq. (3) writes $(n + 1)y$ in place of $(n - 1)y$ and $x$ in place of $y$ on the right-hand side. Under the literal recurrence (`gregTreePolyRaw`), $H_2^{\mathrm{raw}}(y) = 1 + 2y \neq 1 = Q_1(1, y + 1, 1, 0) = H_2(y)$, so Eq. (4) (`greg.tex:200`) fails at $n = 1$ and Proposition 2.7 / Eq. (5) (`greg.tex:209`) fail at $n = 2$.
- **Repair**: With $H_1(y) = 1$ and $H_{n+1}(y) = (2n - 1 + (n - 1)y) H_n(y) + (1 + y)^2 H_n'(y)$, Eq. (4) ($H_{n+1}(y) = Q_n(1, y + 1, 1, 0)$) holds for all $n \ge 1$, and both combinatorial identities in Proposition 2.7 (Eq. (5)) hold for all $n \ge 1$.
- **Lean declarations (`Papers.arxiv_1905_02083`)**: Counterexamples `gregTreePolyRaw_two_ne_genRamanujanPoly`, `gregTreePolyRaw_two_ne_sum_gregTree`, and `gregTreePolyRaw_two_ne_sum_cayleyTree` (`Errata.lean`); repairs `gregTreePoly`, `gregTreePoly_succ_eq_genRamanujanPoly` (`Polynomials.lean`), `gregTreePoly_eq_sum_gregTree` (`GregTheorem.lean`), and `gregTreePoly_eq_sum_cayleyTree` (`CayleyTheorem.lean`).

### 3. Index Shift in $R_n(1, y, 1, 1) = H_n(y)$ (after Definition 2.8; `greg.tex:222`, `arXiv:1905.02083v1`)

- **Source text (`greg.tex:222`)**: *"we have $R_n(1, y, 1, 1) = H_n(y)$."*
- **Note**: By Definition 2.8 / Eq. (6) ($R_n(x, y, z, t) = Q_n(x, y + 1, z, t - 1)$) and Eq. (4), $R_n(1, y, 1, 1) = Q_n(1, y + 1, 1, 0) = H_{n+1}(y)$, not $H_n(y)$. At $n = 2$, $R_2(1, y, 1, 1) = 3 + y \neq 1 = H_2(y)$.
- **Repair**: $R_n(1, y, 1, 1) = H_{n+1}(y)$ for all $n \ge 1$.
- **Lean declarations (`Papers.arxiv_1905_02083`)**: Counterexample `shiftGenRamanujanPoly_eval_one_one_two_ne_gregTreePoly_two` (`Errata.lean`); repair `shiftGenRamanujanPoly_eval_one_one` (`Polynomials.lean`).

### 4. Greater Ancestors Path Example $\mathrm{gap}(6)$ on Figure 1 (`greg.tex:230`, `arXiv:1905.02083v1`)

- **Source text (`greg.tex:230`)**: *"For example, in Figure 1, we have $\mathrm{gap}(3) = (4, 5, 3)$, $\mathrm{gap}(2) = (4, 2)$ and $\mathrm{gap}(6) = (6)$."*
- **Note**: In Figure 1 (`figures/atree.tex`), the path from the root $1$ to $6$ is $(1, 7, u, 6)$, where $7 \ge 6$ is labelled and $u$ is unlabelled. By Definition 2.9 (`greg.tex:227`), $\mathrm{gap}(6) = (7, u, 6)$ rather than $(6)$.
- **Repair**: $\mathrm{gap}(6) = (7, u, 6)$ on Figure 1 (`fig1RawGregTree`).
- **Lean declarations (`Papers.arxiv_1905_02083`)**: Counterexample `fig1RawGregTree_gap_six_ne_singleton` (`Errata.lean`); exact value `fig1RawGregTree_gap_six` (`GregTrees.lean`).

### 5. Child-Selection Rule in the Rewriting Inverse $\psi$ of $\varphi$ (Section 4, proof of Theorem 4.1; `greg.tex:358–360`, `378`, `arXiv:1905.02083v1`)

- **Source text (`greg.tex:358–360`, `378`)**: *"Let $G \in \mathcal{G}_{n+1}$, let $i \in G$ be an unlabelled vertex, and let $j$ be its only child that verifies $\beta_G(i) = \beta_G(j)$. Let $G'$ be the tree we obtain by merging $i$ and $j$. Then $G \rightarrow G'$."*
- **Note**: Merging an unlabelled vertex $i$ with its minimum-$\beta$ child $j$ ($\beta_G(j) = \beta_G(i)$) does not invert $\varphi(S, T)$. For $n = 3$, taking $T_0 \in \mathcal{C}_3$ as the path $1 \to 3 \to 2$ and $S_0(3) = \{2\}$ yields $\varphi(S_0, T_0)$ with $1 \to u \to 3$ and $u \to 2$; merging $u$ with its minimum-$\beta$ child $2$ produces $1 \to 2 \to 3 \neq T_0$.
- **Repair**: As explained in the immediately following paragraph (`greg.tex:362`) and `figures/phi2.tex`, each unlabelled vertex $u$ introduced by $\varphi_{a, S(a)}$ has a unique child attaining $\max_{c \in \mathrm{ch}(u)} \beta_G(c)$ along the chain to $a$. Contracting each unlabelled vertex into its unique maximum-$\beta$ child defines a terminating, locally confluent rewriting system whose unique normal form $\psi(G)$ (by Newman's Lemma) satisfies $\psi(\varphi(S, T)) = T$ for all $T \in \mathcal{C}_n$ and $S \in \mathrm{Sel}(T)$, leaving Lemma 4.2 and Theorem 4.1 intact.
- **Lean declarations (`Papers.arxiv_1905_02083`)**: Counterexample `minBetaContract_S0_ne_T0` (`Errata.lean`); repair and bijection `MaxBetaStep`, `psi` (`CayleyRewritingCore.lean`), `psi_phi`, `cayleySelEquivGregTree` (`CayleyPhiBijection.lean`), and `shiftGenRamanujanPoly_eq_sum_cayleyTree` (`CayleyTheorem.lean`).
