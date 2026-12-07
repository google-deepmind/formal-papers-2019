# Formalization of *On self-conjugate $(s, s+1,\ldots, s+k)$-core partitions* (`arXiv:1905.00570v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On self-conjugate $(s, s+1,\ldots, s+k)$-core partitions*
- **Author(s)**: Sherry H. F. Yan, Yao Yu, Hao Zhou
- **Copyright**: Copyright © 2019 Sherry H. F. Yan, Yao Yu, Hao Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.00570 (`arXiv:1905.00570v1`); arXiv math.CO (2019-05-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, poset and lattice-path bijections, greedy walks, main
equinumerosity theorems, the $k = 2$ Cho–Huh–Sohn / symmetric Motzkin specialization, and worked
examples in `main.tex`
(`arXiv:1905.00570v1`).

All declarations live strictly inside `namespace Papers.arxiv_1905_00570`, build cleanly on
canonical `Mathlib` and `PaperLib` carriers (`Nat.Partition`, `YoungDiagram`,
`YoungDiagram.IsCore`, `YoungDiagram.IsSelfConjugate`, `YoungDiagram.mainDiagHooks`,
`YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks`, and `Combinatorics.MotzkinPath`), and are
proved unconditionally under standard Lean axioms with zero `sorry`s and zero extra axioms.

Four compiled statement discrepancies in `arXiv:1905.00570v1`—together with Lean-verified
counterexamples and sharp repairs—are documented in [Formalization Notes](#formalization-notes). In addition, when
combining Theorems , , and  at `main.tex:1330` to
prove Conjecture 1.1, the paper takes $m \ge 1$ in , which leaves
$s = 1$ with odd $k$ uncovered unless $m = 0$ is allowed; our
`selfConjugateCorePartitionOddSuccEquivAll` covers all $m \ge 0$, so `con1` is proved for every
$s \ge 1$ and $k \ge 1$.

Although `main.tex:91` casually introduces a partition of a "positive integer $n$", the paper's
actual characterization, bijections, and enumeration formulas (, ,
, , , and the $k = 2$ sum at $s = 1$, which equals
$1$) include the empty partition $\emptyset$ ($n = 0$, matching the empty ideal $\bot$ and the
empty Dyck path); accordingly, `SelfConjugateCorePartition s k` grades over all `n : ℕ`.

---

## Module Map

| Module | Role |
| :--- | :--- |
| [`Papers/arxiv_1905_00570.lean`](Papers/arxiv_1905_00570/) | Root export umbrella importing all 11 modules |
| [`CorePoset.lean`](Papers/arxiv_1905_00570/CorePoset.lean) | Odd-hook core poset $P(s, k)$, coordinate poset $P'(s, k)$, $\chi$, `main1`, `chi`, `mainth2` repair ($2k$) & counterexample, partition $(5,3,3,1,1)$ |
| [`BallotPath.lean`](Papers/arxiv_1905_00570/BallotPath.lean) | Ballot $(s, k)$-paths, $\mathcal{SD}(s, k)$, $\mathcal{FB}_n$, $\mathcal{Q}$, $\mathcal{Q}'$, $\mathcal{Q}^*$, $\alpha$, $\beta$, and worked path examples |
| [`SymmetricBijections.lean`](Papers/arxiv_1905_00570/SymmetricBijections.lean) | Canonical middle decomposition `symmDyckMidEquiv`, shift bijection $\xi$, $\delta$ ($1 \le k \le m + 1$), and $(1, 3)$ counterexample |
| [`OddSymmetricBijections.lean`](Papers/arxiv_1905_00570/OddSymmetricBijections.lean) | $\gamma$ ($k \le m$), $\eta$ ($1 \le k \le m + 1$), $k = 0$ bijection `symmDyckKOneOddEquiv`, small-span powerset bijection `symmDyckSmallEquivPowerset`, counterexamples |
| [`PhiWalk.lean`](Papers/arxiv_1905_00570/PhiWalk.lean) | Integer grid coloring `isBlackEven`, downward monotonicity, and greedy walk $\varphi$ (`phiStepsAuxGen`, `phiStepsAux`, `phiSteps`) |
| [`PhiCutoff.lean`](Papers/arxiv_1905_00570/PhiCutoff.lean) | Cutoff `evenBlackCutoff`, polygonal ordinate `evenPathEvalY`, `lemphi3`, `lemphi1`, `lemphi2`, Lipschitz bound |
| [`PhiBijection.lean`](Papers/arxiv_1905_00570/PhiBijection.lean) | Inverse $\varphi^{-1}$, `phiEquiv` ($1 \le k \le m + 1$), `niceCoordIdealSmallEquivPowerset` ($s < K$), worked ideal example, $(1, 3)$ counterexample |
| [`PsiWalk.lean`](Papers/arxiv_1905_00570/PsiWalk.lean) | Doubled-coordinate visibility `IsVisibleOdd`, coloring `isBlackOdd`, greedy walk $\psi$, and cutoff `oddBlackCutoff` |
| [`PsiCutoff.lean`](Papers/arxiv_1905_00570/PsiCutoff.lean) | Walk invariant, `oddPathEvalY`, `lempsi2`, `lempsi1` ($k \le m$), agreement with paper Case 1/2 (`k ≥ 1`), and `(1, 0)` Case-1-guard counterexample |
| [`PsiBijection.lean`](Papers/arxiv_1905_00570/PsiBijection.lean) | Inverse $\psi^{-1}$, `psiEquiv` ($k \le m$), `JStarCoordIdeal`, `psiStarEquiv` ($1 \le k \le m + 1$), $k = 0$ boundary bijection, worked example, counterexamples |
| [`Main.lean`](Papers/arxiv_1905_00570/Main.lean) | `theven`, `thodd`, `thodd1`, `con1` (all $s, k \ge 1$), Cho–Huh–Sohn $k = 2$ Motzkin isomorphism & binomial formula, worked complement example |

---

## Key Results Correspondence

- **Poset characterization & shift invariance (`CorePoset.lean`)**:
  - `YoungDiagram.IsSelfConjugate.isCore_iff_mainDiagHooks` (`PaperLib.Combinatorics.Young.SelfConjugate`) formalizes Ford–Mai–Sze.
  - `mem_leftCoreSet_iff_forall_sub_mem`, `mem_rightCoreSet_iff_forall_sub_mem`, `mem_corePosetSet_iff_forall_sub_mem` formalize Lemma 2.2.
  - `selfConjugateCoreDiagramEquivNiceCoreIdeal`, `selfConjugateCorePartitionEquivNiceCoreIdeal` formalize Theorem 2.3.
  - `chiOrderIso`, `niceCoreIdealEquivNiceCoordIdeal` formalize the poset isomorphism $\chi$ and Theorem 2.4.
  - `selfConjugateCorePartitionEvenEquivOdd` repairs Theorem 2.5 to step width $2k$, alongside `mainth2_as_stated_counterexample` at $(m, k) = (1, 1)$.
- **Path decompositions (`BallotPath.lean`, `SymmetricBijections.lean`, `OddSymmetricBijections.lean`)**:
  - `alphaEquiv` ($\alpha : \mathcal{FB}_0(s, k) \simeq \mathcal{B}^e(s, k)$, Theorem 2.10 ), `betaEquiv` ($\beta : \mathcal{FB}_{-1}(s, k) \simeq \mathcal{B}^o(s, k)$, Theorem 2.11 ).
  - `deltaEquiv` ($\delta : \mathcal{Q}(m, k) \simeq \mathcal{SD}(2m, 2k)$ for $1 \le k \le m + 1$, Theorem 2.12 ), `xiEquiv` ($\xi : \mathcal{SD}(2m, 2k) \simeq \mathcal{SD}(2m + 1, 2k)$, Lemma 2.13 ).
  - `gammaEquiv` ($\gamma : \mathcal{Q}'(m, k) \simeq \mathcal{SD}(2m, 2k + 1)$ for $k \le m$, Theorem 2.18 ), `etaEquiv` ($\eta : \mathcal{Q}^*(m + 1, k) \simeq \mathcal{SD}(2m + 1, 2k + 1)$ for $1 \le k \le m + 1$, Theorem 2.21 ).
- **Greedy walks $\varphi, \psi, \psi'$ (`PhiWalk/Cutoff/Bijection.lean`, `PsiWalk/Cutoff/Bijection.lean`)**:
  - `lemphi3` (all $m \ge 0, k \ge 1$), `lemphi2` (all $m \ge 0, k \ge 1$), `lemphi1`, and `phiEquiv : NiceCoordIdeal (2 * m) (2 * k) ≃ QEvenSet m k` ($1 \le k \le m + 1$, Theorem 2.9 ).
  - `lempsi2`, `lempsi1`, `psiEquiv : NiceCoordIdeal (2 * m) (2 * k + 1) ≃ QOddSet m k` ($k \le m$, Theorem 2.17 ).
  - `niceCoordIdealOddSuccEquivStar` (Equation ) and `psiStarEquiv : JStarCoordIdeal m k ≃ QOddStarSet (m + 1) k` ($1 \le k \le m + 1$, Theorem 2.20 ).
  - Boundary bijections: `niceCoordIdealSmallEquivPowerset` & `symmDyckSmallEquivPowerset` ($s < K$), plus `niceCoordIdealOddZeroEquivFreeBallot` & `symmDyckKOneOddEquiv` ($k = 0$).
- **Main enumeration theorems & $k = 2$ specialization (`Main.lean`)**:
  - `selfConjugateCorePartitionEvenEquiv`, `theven` (Theorem 2.14 , all $s, k \ge 1$).
  - `selfConjugateCorePartitionOddEvenEquiv`, `thodd` (Theorem 2.19 , all $m \ge 1, k \ge 0$).
  - `selfConjugateCorePartitionOddSuccEquiv`, `selfConjugateCorePartitionOddSuccEquivAll`, `thodd1` (Theorem 2.22 , all $m \ge 1, k \ge 0$, plus $m = 0$).
  - `selfConjugateCorePartitionEquivSymmDyck`, `con1`, `con1_diagram`, `con1_fintype` (Conjecture 1.1 , all $s, k \ge 1$).
  - `dyckPathTwoEquivMotzkin`, `symmDyckPathTwoEquivSymmMotzkin`, `natCard_symmDyckPath_two_eq`, `cho_huh_sohn_k_two`, `natCard_symmMotzkinPath_eq` ($k = 2$ Cho–Huh–Sohn / symmetric Motzkin specialization).

## Formalization Notes

This document records the mathematical statement discrepancies found while formalizing Sherry H. F.
Yan, Yao Yu, and Hao Zhou, *On self-conjugate $(s, s+1,\ldots, s+k)$-core partitions*,
`arXiv:1905.00570v1` (`main.tex`).
Each item cites the exact compiled location in `arXiv:1905.00570v1`, gives a Lean-verified
counterexample satisfying the source's stated hypotheses, and describes the sharp repair proved in
the formalization.

---

### 1. Even-Width Shift Theorem (, Theorem 2.5, `main.tex:697–699`)

- **Compiled statement (`arXiv:1905.00570v1`, Section 2.1, `main.tex:697–699`)**:
  For positive integers $m$ and $k$, self-conjugate $(2m, 2m+1, \ldots, 2m+k)$-core partitions are
  equinumerous with self-conjugate $(2m+1, 2m+2, \ldots, 2m+k+1)$-core partitions.
- **Discrepancy**: The preceding observation (`main.tex:694`) shows $P'(2m, 2k) = P'(2m+1, 2k)$ for
  an even step width $2k$, as subsequently used in Theorem  (Theorem 2.14). Writing
  $k$ instead of $2k$ makes Theorem 2.5 false whenever $k$ is odd.
- **Verified counterexample (`Papers/arxiv_1905_00570/CorePoset.lean`)**:
  At $(m, k) = (1, 1)$ (both positive integers), there are $2$ self-conjugate $(2, 3)$-core
  partitions ($\emptyset$ and $(1)$) versus $3$ self-conjugate $(3, 4)$-core partitions
  ($\emptyset$, $(1)$, and $(3, 1, 1)$). Proved in:
  - `Papers.arxiv_1905_00570.card_niceCoreIdeal_two_one` (`= 2`) and
    `Papers.arxiv_1905_00570.card_niceCoreIdeal_three_one` (`= 3`),
  - `Papers.arxiv_1905_00570.natCard_selfConjugateCoreDiagram_two_one` (`= 2`) and
    `Papers.arxiv_1905_00570.natCard_selfConjugateCoreDiagram_three_one` (`= 3`),
  - `Papers.arxiv_1905_00570.mainth2_as_stated_counterexample`
    (`IsEmpty (SelfConjugateCorePartition 2 1 ≃ SelfConjugateCorePartition 3 1)`).
- **Sharp repair (`Papers/arxiv_1905_00570/CorePoset.lean`)**:
  Replace $k$ with $2k$ to match `main.tex:694`. Formalized as the explicit order isomorphism
  `coordPosetEvenOrderIsoOdd` and partition bijection
  `Papers.arxiv_1905_00570.selfConjugateCorePartitionEvenEquivOdd` for all $m \ge 1, k \ge 1$.

---

### 2. Missing Upper Bound $k \le m + 1$ for Even-Width $\varphi$ and $\delta$ (Section 2.1, `main.tex:1002–1004`, `1047–1059`, `1112–1137`)

- **Compiled statements (`arXiv:1905.00570v1`, Section 2.1)**:
  - Lemma 2.7 (, `main.tex:1002–1004`): asserts $\varphi(I) \in \mathcal{Q}(m, k)$
    for all $I \in J(P'(2m, 2k))$ (with $m, k \ge 1$ implicit from Section 2.1).
  - Theorem 2.9 (, `main.tex:1047–1049`): asserts $\varphi$ is a bijection
    between $J(P'(2m, 2k))$ and $\mathcal{Q}(m, k)$.
  - Theorem 2.12 (, `main.tex:1112–1114`): asserts a bijection between
    $\mathcal{Q}(m, k)$ and $\mathcal{SD}(2m, 2k)$.
- **Discrepancy**: All three statements require $k \le m + 1$. When $k \ge m + 2$, the proof of Lemma
  2.7 notes that $(k, -1)$ lies outside $P'(m, k)$ (actually $P'(2m, 2k)$), which only forces a
  first step when $(k, -1)$ lies inside the coloring strip $0 \le a \le m + 1$, i.e., $k \le m + 1$.
  For $k \ge m + 2$:
  - On the empty ideal $\bot \in J(P'(2m, 2k))$, $(k, -1)$ has $k > m + 1$ so the greedy walk
    $\varphi(\bot)$ stops immediately at $(0, 0)$ with empty step list `[]`, whereas every path in
    $\mathcal{Q}(m, k)$ begins with a horizontal or down step ( fails).
    (Note that Lemma 2.8, (i)–(iii) at `main.tex:1025–1032`, holds unconditionally
    for all $m \ge 0$ and $k \ge 1$: when $\varphi(I) = []$, $m + 1 < k$ forces every point $(a, b)$
    with $0 < a \le m + 1$ to be black for $b < 0$ and white for $b \ge 0$, and when
    $\varphi(I) \ne []$, the path ends at $(m - i, 0)$ with $0 \le i \le k - 2$ or $(m + 1, -1)$.)
  - Meanwhile $|J(P'(2m, 2k))| = |\mathcal{SD}(2m, 2k)| = 2^m$, whereas $\mathcal{Q}(m, k)$ lacks
    the $\mathcal{FB}'_{-1}(m+1, 2k)$ paths and some $\mathcal{FB}'_0(m-i, 2k)$ paths (so
    $|\mathcal{Q}(m, k)| < 2^m$), refuting both  and .
- **Verified counterexamples (`PhiBijection.lean`, `SymmetricBijections.lean`, `Main.lean`)**:
  At $(m, k) = (1, 3)$ (positive integers with $k = m + 2$):
  - `Papers.arxiv_1905_00570.phi_k_gt_m_add_one_counterexample`: proves `phiSteps 1 3 ⊥ = []`,
    `Fintype.card (NiceCoordIdeal 2 6) = 2`, `Fintype.card (QEvenSet 1 3) = 1`, and
    `¬ Nonempty (NiceCoordIdeal 2 6 ≃ QEvenSet 1 3)`.
  - `Papers.arxiv_1905_00570.phiSteps_one_three_bot_not_mem_qEven`: proves `phiSteps 1 3 ⊥ = []`
    is not the step sequence of any element of `QEvenSet 1 3`.
  - `Papers.arxiv_1905_00570.card_qEvenSet_one_three` and
    `Papers.arxiv_1905_00570.not_nonempty_delta_one_three`: prove `Fintype.card (QEvenSet 1 3) = 1`
    whereas `SymmDyckPath 2 6` has at least two elements ($[H_2]$ and $[H_1, H_1]$), so
    `IsEmpty (QEvenSet 1 3 ≃ SymmDyckPath 2 6)`.
- **Sharp repair (`PhiCutoff.lean`, `PhiBijection.lean`, `SymmetricBijections.lean`, `Main.lean`)**:
  - Restrict `lemphi1`, `phiEquiv`, and `deltaEquiv` to
    $1 \le k \le m + 1$ (`lemphi3`, `lemphi2`, `lemphi2_on_path`, `lemphi2_right_neg`, and
    `lemphi2_right_nonneg` all hold unconditionally for every $m \ge 0$ and $k \ge 1$).
  - For $s < 2k$ (covering $m + 1 < k$, and in fact all $m + 1 \le k$), combine
    `niceCoordIdealSmallEquivPowerset` and `symmDyckSmallEquivPowerset` in
    `niceCoordIdealEvenEquivSymmDyck`, establishing Theorem  (`theven`) for all
    $s \ge 1, k \ge 1$.

---

### 3. Case 1 Guard at $k = 0$ and Missing Upper Bound $k \le m$ for $\psi$ and $\gamma$ (Section 2.2, `main.tex:1169–1273`)

- **Compiled statements (`arXiv:1905.00570v1`, Section 2.2)**:
  - Walk $\psi$ (`main.tex:1170–1171`): Case 1 is entered only if there exists a black point
    $(a_{i-1} + \ell, b_{i-1})$ with $1 \le \ell \le 2k$, and only inside Case 1 does it check whether
    $(a_{i-1} + k + \tfrac{1}{2}, b_{i-1} + 1)$ is black to take an upward step.
  - Lemma 2.15 (, `main.tex:1219–1221`), Theorem 2.17 (,
    `main.tex:1242–1244`), and Theorem 2.18 (, `main.tex:1248–1250`) assert
    well-definedness of $\psi$ and bijections $J(P'(2m, 2k+1)) \simeq \mathcal{Q}'(m, k)$ and
    $\mathcal{Q}'(m, k) \simeq \mathcal{SD}(2m, 2k+1)$ without restricting $k \le m$ (in the setting
    $m \ge 1, k \ge 0$ of Theorem ).
- **Discrepancies**:
  1. **Case 1 guard at $k = 0$**: Theorem  explicitly allows $k = 0$. When $k \ge 1$,
     blackness of $(a_{i-1} + k + \tfrac{1}{2}, b_{i-1} + 1)$ implies blackness of
     $(a_{i-1} + k, b_{i-1})$ (`isBlackOdd_horiz_of_up_of_pos`), so Case 1's horizontal precondition
     holds automatically whenever an upward step is available. At $k = 0$, however, the range
     $1 \le \ell \le 2k = 0$ is empty, so the literal Case 1 guard forces Case 2 even when
     $(a_{i-1} + \tfrac{1}{2}, b_{i-1} + 1)$ is black; starting from $\bot \in J(P'(2, 1))$
     ($m = 1, k = 0$), this produces $[D_{1/2}, D_{1/2}, D_{1/2}]$ of height $-3 \notin \mathcal{Q}'(1, 0)$.
  2. **Upper bound $k \le m$**: When $k > m$, the step width $2k + 1$ exceeds $2m + 1$. On
     $\bot \in J(P'(2m, 2k+1))$, $\psi(\bot) = [] \notin \mathcal{Q}'(m, k)$, and
     $|\mathcal{Q}'(m, k)| < 2^m = |J(P'(2m, 2k+1))| = |\mathcal{SD}(2m, 2k+1)|$.
- **Verified counterexamples (`PsiCutoff.lean`, `PsiBijection.lean`, `OddSymmetricBijections.lean`, `Main.lean`)**:
  - `Papers.arxiv_1905_00570.psiLiteral_k_zero_counterexample`: at $m = 1, k = 0$, the literal Case
    1/2 rule `psiStepsLiteral 1 0 (emptyNiceCoordIdeal 2 1)` produces `[.down, .down, .down]`,
    which matches no path in `QOddSet 1 0`, whereas testing the upward step unconditionally gives
    `[.down, .down, .up] ∈ QOddSet 1 0`.
  - `Papers.arxiv_1905_00570.psiSteps_one_two_bot_not_mem_qOdd` and
    `Papers.arxiv_1905_00570.psi_k_gt_m_counterexample`: at $m = 1, k = 2$ ($k > m$),
    `psiSteps 1 2 (emptyNiceCoordIdeal 2 5) = [] ∉ QOddSet 1 2`,
    `Fintype.card (NiceCoordIdeal 2 5) = 2`, `Fintype.card (QOddSet 1 2) = 1`, and
    `¬ Nonempty (NiceCoordIdeal 2 5 ≃ QOddSet 1 2)`.
  - `Papers.arxiv_1905_00570.card_qOddSet_one_two` and
    `Papers.arxiv_1905_00570.not_nonempty_gamma_one_two`: prove `Fintype.card (QOddSet 1 2) = 1`
    whereas `SymmDyckPath 2 5` contains $[H_2]$ and $[H_1, H_1]$, so
    `IsEmpty (QOddSet 1 2 ≃ SymmDyckPath 2 5)`.
- **Sharp repairs (`PsiWalk.lean`, `PsiCutoff.lean`, `PsiBijection.lean`, `OddSymmetricBijections.lean`, `Main.lean`)**:
  - Define `psiSteps` by testing the upward target $(a_{i-1} + k + \tfrac{1}{2}, b_{i-1} + 1)$ first
    (proved identical to the literal Case 1/2 rule for all $k \ge 1$ in
    `psiStepsFrom_eq_paper_cases_of_pos`).
  - Restrict `lempsi1`, `psiEquiv`, and `gammaEquiv` to
    $k \le m$ (valid for all $0 \le k \le m$; note `lempsi2` holds unconditionally).
  - For $m < k$ (so $2m < 2k + 1$), combine `niceCoordIdealSmallEquivPowerset` and
    `symmDyckSmallEquivPowerset` in `niceCoordIdealOddEvenEquivSymmDyck`, establishing Theorem
     (`thodd`) for all $m \ge 1, k \ge 0$.

---

### 4. Missing Bounds $1 \le k \le m + 1$ for $\psi'$ and $\eta$ (Section 2.2, `main.tex:1290–1321`)

- **Compiled statements (`arXiv:1905.00570v1`, Section 2.2)**:
  - Theorem 2.20 (, `main.tex:1290–1292`): asserts $\psi$ induces a bijection between
    $J^*(P'(2m+2, 2k+1))$ and $\mathcal{Q}^*(m+1, k)$.
  - Theorem 2.21 (, `main.tex:1296–1298`): asserts a bijection between
    $\mathcal{Q}^*(m+1, k)$ and $\mathcal{SD}(2m+1, 2k+1)$.
  Neither statement specifies $1 \le k \le m + 1$, even though Theorem  includes
  $k = 0$ and the proof of  uses $1 \le i \le k - 1$ and $H_{2k-1}$ (`main.tex:1301–1318`).
- **Discrepancies**:
  1. **Lower bound $1 \le k$**: At $k = 0$, $\mathcal{Q}^*(m+1, 0) = \mathcal{FB}'_{-1}(m + \tfrac{3}{2}, 1)$
     has strictly larger cardinality than $J^*(P'(2m+2, 1)) \simeq \mathcal{SD}(2m+1, 1)$
     (e.g. $6$ vs $3$ at $m = 1$, and $2$ vs $1$ at $m = 0$).
  2. **Upper bound $k \le m + 1$**: At $k > m + 1$, the span $2m + 2$ is too short for the step width
     $2k + 1$, so $|\mathcal{Q}^*(m+1, k)| < |J^*(P'(2m+2, 2k+1))| = |\mathcal{SD}(2m+1, 2k+1)|$
     (e.g. $1 < 2$ at $m = 1, k = 3$, and $0 < 1$ at $m = 0, k = 2$).
- **Verified counterexamples (`PsiBijection.lean`, `OddSymmetricBijections.lean`)**:
  - `Papers.arxiv_1905_00570.psiStar_k_zero_counterexample`: at $m = 1, k = 0$,
    `Fintype.card (JStarCoordIdeal 1 0) = 3`, `Fintype.card (QOddStarSet 2 0) = 6`,
    `¬ Nonempty (JStarCoordIdeal 1 0 ≃ QOddStarSet 2 0)`, and
    `¬ Nonempty (QOddStarSet 2 0 ≃ SymmDyckPath 3 1)`.
  - `Papers.arxiv_1905_00570.card_qOddStarSet_one_zero`,
    `Papers.arxiv_1905_00570.card_symmDyckPath_one_one`, and
    `Papers.arxiv_1905_00570.not_nonempty_eta_zero_zero`: at $m = 0, k = 0$,
    `Fintype.card (QOddStarSet 1 0) = 2 ≠ 1 = Fintype.card (SymmDyckPath 1 1)`.
  - `Papers.arxiv_1905_00570.psiStar_k_gt_m_add_one_counterexample`: at $m = 1, k = 3$,
    `Fintype.card (JStarCoordIdeal 1 3) = 2`, `Fintype.card (QOddStarSet 2 3) = 1`,
    `¬ Nonempty (JStarCoordIdeal 1 3 ≃ QOddStarSet 2 3)`, and
    `¬ Nonempty (QOddStarSet 2 3 ≃ SymmDyckPath 3 7)`.
  - `Papers.arxiv_1905_00570.isEmpty_qOddStarSet_one_two`,
    `Papers.arxiv_1905_00570.nonempty_symmDyckPath_one_five`, and
    `Papers.arxiv_1905_00570.not_nonempty_eta_zero_two`: at $m = 0, k = 2$,
    `QOddStarSet 1 2` is empty while `SymmDyckPath 1 5` contains `[H_1]`.
- **Sharp repairs (`PsiBijection.lean`, `OddSymmetricBijections.lean`, `Main.lean`)**:
  - Restrict `psiStarEquiv` and `etaEquiv` to $1 \le k \le m + 1$.
  - At $k = 0$ (all $m \ge 0$), construct direct bijections through free ballot paths of span
    $m + \tfrac{1}{2}$ and height $-1$: `jStarZeroEquivFreeBallot`,
    `niceCoordIdealOddZeroEquivFreeBallot`, and `symmDyckKOneOddEquiv`.
  - At $k > m + 1$ (so $2m + 1 < 2k + 1$), combine `niceCoordIdealSmallEquivPowerset` and
    `symmDyckSmallEquivPowerset` in `niceCoordIdealOddSuccEquivSymmDyck`, proving Theorem
     (`thodd1` and `selfConjugateCorePartitionOddSuccEquivAll` for all $m \ge 0$)
    unconditionally.
