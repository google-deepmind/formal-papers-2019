# Homogeneous Length Functions on Groups: Intertwined Computer & Human Proofs (`arXiv:1904.05214v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siddhartha Gadgil, *"Homogeneous length functions on Groups: Intertwined computer & human proofs"* ([arXiv:1904.05214v1](https://arxiv.org/abs/1904.05214)).

## Source & Attribution

- **Title**: *Homogeneous length functions on Groups: Intertwined computer & human proofs*
- **Author(s)**: Siddhartha Gadgil
- **Copyright**: Copyright © 2019 Siddhartha Gadgil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.05214 (`arXiv:1904.05214v1`); arXiv cs.LO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, conjecture, remark, proof tree, rational commutator bound, generator-symmetry orbit count, and asymptotic usefulness theorem in `main.tex` is formalized in `namespace Papers.arxiv_1904_05214` with **zero `sorry`s** and strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conjecture axioms.

- **Canonical carriers reused**: `GroupSeminorm` and `GroupNorm` (`Mathlib.Analysis.Normed.Group.Seminorm`), `GroupSeminorm.IsConjInvariant` (`TauCeti.Analysis.Normed.Group.ConjInvariant`), `FreeGroup` (`Mathlib.GroupTheory.FreeGroup.Reduce`), `FreeGroup.reduceCyclically` and `FreeGroup.IsCyclicallyReduced` (`Mathlib.GroupTheory.FreeGroup.CyclicallyReduced`, `TauCeti.GroupTheory.FreeGroup.CyclicallyReduced`, `TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic`), `PresentedGroup` (`Mathlib.GroupTheory.PresentedGroup`), `PiLp` / `EuclideanSpace` (`Mathlib.Analysis.Normed.Lp.PiLp`, `Mathlib.Analysis.InnerProductSpace.PiL2`), and `Equiv.Perm (Fin 4)` (`Mathlib.GroupTheory.Perm.Fin`, `Mathlib.GroupTheory.Perm.Cycle.Concrete`).
- **Statement discrepancies and algorithmic conventions**: Four statement discrepancies in the source preprint are disproved under standard Lean axioms and repaired with faithful formalizations, alongside one monotonic bound-capping note for Remark 3.6.1; see [Formalization Notes](#formalization-notes).
- **Expository remarks and floating-point output**: Historical discussion of the earlier GitHub proof extract (`main.tex:180-193`), runtime/JAR deployment notes (`main.tex:440`), and heuristic tree-search commentary (Section 4, `main.tex:470-480`) are non-theorem prose. The concrete bounds of Section 3.7 (`9/10`, `328/405`, and `59777/76500`) are verified in Lean via certified `WordSplitTree` evaluators; note that `main.tex:434` displays the double-precision approximation `0.8098765432098762` prior to the exact rational lift `328/405` at `main.tex:438`.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_1904_05214/Basic.lean) | §1 (`main.tex:113-167`), Definition 1.3 note | `IsHomogeneous`, `normSeminormOfModule`, `normOfModule`, `l1R2`, `l2R2`, `genA`, `genB`, `commAB`, `IsNormalized`, `ExistsHomogConjInvLength`, `IsSignedZHomogeneous` |
| [`InternalRepetition.lean`](Papers/arxiv_1904_05214/InternalRepetition.lean) | §2 (`main.tex:171-215`) | `rainbow_le`, `rainbow_le_of_isConj`, `fritzF`, `fritz_le`, `fritzF_le_binomial_avg`, `sum_choose_sub_half_sq_eq`, `sum_choose_abs_sub_le`, `fritzF_zero_le_sqrt`, `commutator_eq_zero`, `commAB_eq_zero`, `not_existsHomogConjInvLength` |
| [`MaximalLengths.lean`](Papers/arxiv_1904_05214/MaximalLengths.lean) | §§3.1–3.4 & Footnote 3 (`main.tex:239-303`) | `wordNormSeminorm`, `maxHomogLength`, `maxConjLength`, `maxElemBoundLength`, `maxElemBoundLength_zero_bounds_eq_zero_iff`, `IsAdmissibleBounds`, `homogSeqState`, `maxHomogLength_le_homogSeqState_upper` |
| [`RecursiveAlgorithm.lean`](Papers/arxiv_1904_05214/RecursiveAlgorithm.lean) | §§3.5–3.6 (`main.tex:304-419`), Figure 1 & Remark 3.6.1 notes | `recbound_plus1`, `recbound_pair`, `algoMemo`, `algoBound`, `algoConjBound`, `homogSeqBoundConj`, `pairAlgoBoundConj`, `homogSeqBound_lt_pairAlgoBound_memoGapSeq`, `algoBound_gamma_commAB`, `WordSplitTree` |
| [`ProofTreesAndBounds.lean`](Papers/arxiv_1904_05214/ProofTreesAndBounds.lean) | Bridges, Figure 2, §3.7 (`main.tex:233, 371-405, 421-446`), Figure 2 note | `maxHomogLength_commAB_le_min_pow`, `ProofTree`, `figTreeCommAB`, `perm4ConjSeminorm`, `maxConjLength_commAB`, `maxHomogLength_commAB_le_nine_tenths`, `maxHomogLength_commAB_le_328_div_405`, `maxHomogLength_commAB_le_59777_div_76500` |
| [`SymmetryAndAsymptotics.lean`](Papers/arxiv_1904_05214/SymmetryAndAsymptotics.lean) | §3.8 (`main.tex:453-468`), Section 3.8 note | `usefulnessRatio`, `maxConjLength_le_usefulnessRatio_mul`, `not_isConj_genB_pow_mul_genA`, `GenSym`, `CycWord`, `card_cycSymQuot_one`–`card_cycSymQuot_four`, `maxHomogLength_eq_maxConjLength_of_length_le_four`, `tendsto_usefulnessRatio_mul_pow` |

## Source Correspondence

- **§1 Definitions 1.1–1.4: Pseudo-length, conjugacy invariance, homogeneity, length function (`main.tex:113-136`)**: `GroupSeminorm`, `GroupSeminorm.IsConjInvariant`, `IsHomogeneous` (plus Definition 1.3 signed-exponent analysis via `IsSignedZHomogeneous`), `GroupNorm`, `normSeminormOfModule`, `normOfModule`, `l1R2`, `l2R2`.
- **§1 Free group and Question 1.5 (`main.tex:140-157, 167`)**: `genA`, `genB`, `commAB`, `IsNormalized`, `ExistsHomogConjInvLength`.
- **§2 Internal repetition (Conjecture 2.1, Lemma 2.2, Lemma 2.3, Theorem 2.4, `main.tex:171-215`)**: `rainbow_le`, `fritzF`, `fritz_le`, `fritzF_le_binomial_avg`, `fritzF_le_of_isNormalized`, `sum_choose_abs_sub_le`, `fritzF_zero_le_sqrt`, `commutator_eq_zero`, `commAB_eq_zero`, `mul_comm_of_isConjInvariant_of_isHomogeneous`, `not_isGroupNorm_of_isConjInvariant_of_isHomogeneous`, `not_existsHomogConjInvLength`.
- **§3 Overview & §§3.1–3.4 Maximal pseudo-lengths and homogeneity sequences (`main.tex:233, 239-303`)**: `maxHomogLength_commAB_le_min_pow`, `maxHomogSeminorm` / `maxHomogLength`, `maxConjSeminorm` / `maxConjLength`, `maxElemBoundSeminorm` / `maxElemBoundLength`, `maxElemBoundLength_zero_bounds_eq_zero_iff` (`PresentedGroup` word-problem equivalence from Footnote 3), `isAdmissibleBounds_map_conjUpperBound`, `homogSeqState`, `maxHomogLength_le_homogSeqState_upper`, `maxElemBoundLength_homogSeqState_antitone`.
- **§§3.5–3.6 Recursive algorithm, Lemma 3.1, Figure 1, Section 3.6, Remark 3.6.1 (`main.tex:304-419`)**: `recbound_plus1`, `recbound_pair`, `algoMemo`, `algoBound`, `algoConjBound`, `algoMemo_nil_isNat`, `homogSeqBound`, `homogSeqBoundConj`, `pairAlgoBound`, `pairAlgoBoundConj`, `homogSeqBound_le_pairAlgoBound`, `homogSeqBoundConj_le_pairAlgoBoundConj`, and strict separation witness `homogSeqBound_lt_pairAlgoBound_memoGapSeq`.
- **Figure 2, Section 3.7 Bounds, and Remark 3.7.1 (`main.tex:371-405, 421-446`)**: `ProofTree`, `figTreeCommAB_eval`, `perm4ConjSeminorm`, `maxConjLength_commAB`, `gammaWord`, `resultsSeq`, `maxHomogLength_commAB_le_nine_tenths` ($N=10$, $9/10$), `maxHomogLength_commAB_le_328_div_405` ($N=20$, $328/405$), and `maxHomogLength_commAB_le_59777_div_76500` ($N=20$, $k \in \{1,2,3,6\}$, $59777/76500$).
- **Section 3.8 Symmetries and asymptotics (`main.tex:453-468`)**: `usefulnessRatio`, `one_le_usefulnessRatio`, `maxConjLength_le_usefulnessRatio_mul`, `usefulnessRatio_eq_one_iff`, `GenSym`, `genSymEquiv`, `CycWord`, `cycSymSetoid`, `card_cycSymQuot_{one,two,three,four}` ($1, 2, 2, 6$), `abelianL1Seminorm`, `isCommABClass`, `maxHomogLength_eq_maxConjLength_of_length_le_four`, `one_le_maxHomogLength_of_length_le_four`, `usefulnessRatio_mul_pow_le`, and `tendsto_usefulnessRatio_mul_pow`.

## Formalization Notes

This section records statement discrepancies and algorithmic conventions encountered when formalizing Siddhartha Gadgil, *"Homogeneous length functions on Groups: Intertwined computer & human proofs"* (`arXiv:1904.05214v1`, `main.tex`), together with the verified Lean 4 counterexamples/disproofs (all proved strictly under standard Lean axioms) and sharp repairs used in the formalization.

---

### 1. Signed Integer Exponents in Definition 1.3 (`main.tex:128-130`)

- **Literal source statement**: Definition 1.3 (`main.tex:128-130`, `arXiv:1904.05214v1`) states that a pseudo-length function $l : G \to [0, \infty)$ is homogeneous if $l(g^n) = n \cdot l(g)$ for all $g \in G$ and $n \in \mathbb{Z}$.
- **Discrepancy**: Combined with the symmetry axiom $l(g^{-1}) = l(g)$ (`main.tex:117`), taking $n = -1$ gives $l(g) = l(g^{-1}) = -l(g)$, forcing $l(g) = 0$ identically for every $g \in G$. This contradicts `main.tex:136`, which states that norms on real vector spaces (and specifically $l_1$ and $l_2$ on $\mathbb{R}^2$) are homogeneous, conjugacy-invariant length functions.
- **Lean disproofs**:
  - `Papers.arxiv_1904_05214.IsSignedZHomogeneous` (`Basic.lean`): literal $\mathbb{Z}$-homogeneity condition $l(g^k) = k \cdot l(g)$ for all $k : \mathbb{Z}$.
  - `Papers.arxiv_1904_05214.eq_zero_of_isSignedZHomogeneous`: any `GroupSeminorm G` satisfying `IsSignedZHomogeneous` vanishes identically (`ℓ g = 0`).
  - `Papers.arxiv_1904_05214.not_isSignedZHomogeneous_l1R2` and `Papers.arxiv_1904_05214.not_isSignedZHomogeneous_l2R2`: concrete counterexamples on `l1R2` and `l2R2` (`main.tex:136`).
- **Sharp repair**: Require $l(g^n) = n \cdot l(g)$ for $n \in \mathbb{N}$ (equivalently $l(g^k) = |k| \cdot l(g)$ for $k \in \mathbb{Z}$), formalized as `Papers.arxiv_1904_05214.IsHomogeneous` and `Papers.arxiv_1904_05214.isHomogeneous_iff_zpow`, which holds for `normSeminormOfModule`, `l1R2`, and `l2R2`.

---

### 2. Missing Conjugacy Closure in Figure 1 and Section 3.6 (`main.tex:355, 363-365, 411-415`)

- **Literal source statement**: Figure 1 (`main.tex:355, 363-365`) and Section 3.6 (`main.tex:411-415`) specify a dictionary $L_0 : D \to \mathbb{R}$ updated only at $g_i$ itself (`L_0(g) = x` / `L_0(g_i) = x_i`), checking membership `g \in D` (printed as `d \in D` at `main.tex:355`) literally without closing the dictionary under conjugacy (cyclic shifts).
- **Discrepancy**: On words of the family $\gamma_k = \alpha(\alpha\beta\alpha^{-1}\beta^{-1})^k$ ($k \ge 1$) used in Section 3.7 (`main.tex:423`), the reduced word of $\gamma_k$ begins with two adjacent letters $\alpha\alpha$, whereas no power $(\alpha\beta\alpha^{-1}\beta^{-1})^n$ contains $\alpha\alpha$ as a contiguous subword. Consequently, without closing the dictionary under cyclic permutations of cyclically reduced words, `algoBound` ignores every elementary bound coming from $\gamma_k$ and returns `2` on $\alpha\beta\alpha^{-1}\beta^{-1}$ rather than sub-$1$ bounds such as $9/10$ or $328/405$.
- **Lean disproofs**:
  - `Papers.arxiv_1904_05214.not_infix_aa_commAB_pow` and `Papers.arxiv_1904_05214.infix_aa_gamma` (`RecursiveAlgorithm.lean`).
  - `Papers.arxiv_1904_05214.algoBound_gamma_commAB_pow` and `Papers.arxiv_1904_05214.algoBound_gamma_commAB`: for any list `B` of bounds on words containing adjacent `(0, true)` letters, `algoBound B commAB = 2`.
- **Sharp repair**: Close each added bound `(g, x)` under cyclic shifts of `g.toWord` (`cycShifts`, justified by conjugacy invariance via `isConj_mk_of_mem_cycShifts`), giving `homogSeqBoundConj` and `pairAlgoBoundConj`. Using `homogSeqBoundConj`, all Section 3.7 bounds (`9/10`, `328/405`, and `59777/76500`) hold in `ProofTreesAndBounds.lean`.

---

### 3. Root Bound in Figure 2 (`main.tex:374, 378`)

- **Literal source statement**: The caption and root entry of Figure 2 (`main.tex:374, 378`, `arXiv:1904.05214v1`) state the bound $l(\alpha\beta\alpha^{-1}\beta^{-1}) \le 1$, derived via the triangle inequality from $l(\alpha) \le 1$ and $l(\beta\alpha^{-1}\beta^{-1}) \le 1$.
- **Discrepancy**: Summing the two branch bounds yields $l(\alpha\beta\alpha^{-1}\beta^{-1}) \le 1 + 1 = 2$, not $1$. Moreover, without homogeneity, the sharp maximal normalized conjugacy-invariant pseudo-length satisfies $l_c(\alpha\beta\alpha^{-1}\beta^{-1}) = 2$, so no conjugacy-invariant pseudo-length derivation can establish $l(\alpha\beta\alpha^{-1}\beta^{-1}) \le 1$.
- **Lean disproofs and witness**:
  - `Papers.arxiv_1904_05214.figTreeCommAB_eval` (`ProofTreesAndBounds.lean`): evaluating the proof tree of Figure 2 produces `(commAB, 2)`.
  - `Papers.arxiv_1904_05214.perm4ConjSeminorm` (via `FreeGroup (Fin 2) →* Equiv.Perm (Fin 4)` sending $\alpha \mapsto (0\;1\;2)$, $\beta \mapsto (1\;2\;3)$) witnesses $l_c(\alpha\beta\alpha^{-1}\beta^{-1}) = 2$ (`maxConjLength_commAB`).
  - `Papers.arxiv_1904_05214.not_maxConjLength_commAB_le_one` and `Papers.arxiv_1904_05214.not_forall_conjInv_commAB_le_one`: refutations of `maxConjLength commAB ≤ 1` and of the universal conjugacy-invariant bound `≤ 1`.
- **Sharp repair**: Replace the root bound `1` in Figure 2 with `2` (`figTreeCommAB_eval`), which together with `perm4ConjSeminorm` gives `maxConjLength_commAB : maxConjLength commAB = 2`.

---

### 4. Monotonic Bound Capping in Remark 3.6.1 (`main.tex:417-419`)

- **Source statement**: Remark 3.6.1 (`main.tex:417-419`, `arXiv:1904.05214v1`) explains that evaluating a homogeneity pair sequence with a fresh dictionary at each step (Section 3.4) yields bounds at least as sharp as persistent memoization (Section 3.6), noting that recomputation improves a subword bound whenever an earlier homogeneity step yields $L(g_1^{n_1}) < n_1 L(g_1)$.
- **Formalization convention**: In `RecursiveAlgorithm.lean`, `Papers.arxiv_1904_05214.homogMemoStep` and `Papers.arxiv_1904_05214.homogMemoStepConj` cap each inserted elementary bound by `min (L(g^n)/n) (L(g))` (using `(algoMemo eb p.1.toWord).1` / `(algoMemo acc w').1`), and `Papers.arxiv_1904_05214.insertMemo` retains `min x v` whenever a key is already present in the dictionary.
- **Why this cap is needed**: Without capping each inserted value by `min (L(g^n)/n) (L(g))` (and taking the minimum on duplicate keys), an uninformative homogeneity step where $L(g^n)/n > L(g)$ could record a looser bound at $g$ than the recursive bound already derivable from the current dictionary, allowing fresh-dictionary evaluation to exceed persistent memoization on sequences containing such steps. With this monotonic tightening guard in place (which preserves soundness and matches Remark 3.6.1's tightening criterion), `Papers.arxiv_1904_05214.homogSeqBound_le_pairAlgoBound` and `Papers.arxiv_1904_05214.homogSeqBoundConj_le_pairAlgoBoundConj` hold universally for every homogeneity pair sequence and group element, alongside strict separation witnesses (`homogSeqBound_lt_pairAlgoBound_memoGapSeq`, `homogSeqBoundConj_lt_pairAlgoBoundConj_memoGapSeq`).

---

### 5. Conjugacy Claim for $b^k a$ in Section 3.8 (`main.tex:460`)

- **Literal source statement**: Section 3.8 (`main.tex:460`, `arXiv:1904.05214v1`) writes: *"As $b^k a$ is conjugate to $a^{-1} b^k$, families of the form $b^k a$ are equivalent to those we considered."*
- **Discrepancy**: In the free group $\langle \alpha, \beta \rangle$ with $a = \alpha$ and $b = \beta$, $\beta^k \alpha$ is not conjugate to $\alpha^{-1} \beta^k$ for any $k \in \mathbb{Z}$, since the abelianization homomorphism counting the $\alpha$-exponent maps $\beta^k \alpha$ to $1$ and $\alpha^{-1} \beta^k$ to $-1$.
- **Lean disproof**: `Papers.arxiv_1904_05214.not_isConj_genB_pow_mul_genA` (`SymmetryAndAsymptotics.lean`), proving `¬ IsConj (genB ^ k * genA) (genA⁻¹ * genB ^ k)` for all `k : ℤ`.
- **Sharp repair**: Two valid identities support the symmetry-reduction argument in Section 3.8:
  1. `Papers.arxiv_1904_05214.isConj_mul_zpow_swap`: in any group, $b^k a$ is conjugate to $a b^k$ (via conjugation by $a$).
  2. `Papers.arxiv_1904_05214.inv_mul_zpow`: $(b^k a)^{-1} = a^{-1} (b^{-1})^k$, so by pseudo-length symmetry $l(g^{-1}) = l(g)$ (`map_inv_eq_map`), the lengths along $b^k a$ coincide with those along $a' (b')^k$ for $a' = a^{-1}$, $b' = b^{-1}$.
