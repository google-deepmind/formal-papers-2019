# *(Re)constructing Code Loops* (`arXiv:1903.02748`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Nagy and David Michael Roberts, *(Re)constructing Code Loops*.

## Formalization Notes

No mathematical errors were identified in the compiled TeX source `code_loops_sandbox.tex`
(`arXiv:1903.02748v2`, manuscript dated 10 March 2020, compiled lines `1–516` ending at
`\end{document}`); the cocycle definitions and all results built from them hold under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). The notes below record two minor
typographical/indexing slips in the manuscript.

### 1. Corner-Label Typo ($v\setminus w$ vs. $w\setminus v$) in the Section 2 Displayed $4 \times 4$ Cocycle Table

- **Source location**: `code_loops_sandbox.tex` (`arXiv:1903.02748`),
  Section 2 (*Extensions and cocycles*), lines 129–155 (table at lines 147–153).
- **Note**: Section 2 specifies the section $s \colon V_4 \to Q_8$ by
  $s(0,0) = 1$, $s(1,0) = i$, $s(0,1) = j$, and $s(1,1) = k$ (with $i j = k$ and $j i = -k$) and
  defines $d \colon V_4 \times V_4 \to \mathbb{F}_2$ by
  \[
    (-1)^{d(v, w)} = s(v) s(w) s(v + w)^{-1}.
  \]
  With this section and product rule,
  $s(1,0) s(0,1) s(1,1)^{-1} = i j k^{-1} = 1$, so $d((1,0), (0,1)) = 0$, whereas
  $s(0,1) s(1,0) s(1,1)^{-1} = j i k^{-1} = (-k) k^{-1} = -1$, so $d((0,1), (1,0)) = 1$.
  Across all $16$ pairs $(v, w) \in V_4 \times V_4$, the displayed $4 \times 4$ table
  (`lines 147–153`) matches $d(v, w)$ cell for cell when $v$ indexes columns and $w$ indexes rows;
  thus the table is exact once its corner label is read as $w\setminus v$ rather than
  $v\setminus w$ (a single-pair axis-label typo rather than an error in the cocycle itself).
- **Formalization in Lean**:
  - [`QuaternionCocycle.lean`](Papers/arxiv_1903_02748/QuaternionCocycle.lean) formalizes both the
    formula-derived cocycle `Papers.arxiv_1903_02748.quatCocycle` (satisfying
    `quatSignHom_quatCocycle`) and the displayed $4 \times 4$ table read row-first as
    `Papers.arxiv_1903_02748.quatDisplayedTable`.
  - `Papers.arxiv_1903_02748.quatDisplayedTable_eq_swap` proves
    `quatDisplayedTable v w = quatCocycle w v` for all $v, w \in V_4$ (with
    `Papers.arxiv_1903_02748.quatDisplayedTable_ne_quatCocycle_apply` and
    `Papers.arxiv_1903_02748.quatSignHom_quatDisplayedTable_ne` recording that the row-first reading
    differs from $d(v, w)$ at $v = (1, 0)$, $w = (0, 1)$).
  - Even if read row-first, `Papers.arxiv_1903_02748.areCoboundaryEquiv_quatCocycle_quatDisplayedTable` and
    `Papers.arxiv_1903_02748.isNormalizedCocycle_quatDisplayedTable` prove that
    `quatDisplayedTable` differs from `quatCocycle` by the normalized $2$-coboundary of
    $(v_1, v_2) \mapsto v_1 v_2$ (corresponding to replacing $s(1,1) = k$ with $-k = j i$), so its
    central extension still yields a group isomorphism
    `Papers.arxiv_1903_02748.quatDisplayedCentralTwistEquiv` onto `QuaternionGroup 2`.

### 2. Loop Upper Bound Typo in Algorithm 1

- **Source location**: `code_loops_sandbox.tex` (`arXiv:1903.02748`),
  Section 5 (*Griess's algorithm and its output*), Algorithm 1, line 467 (with input basis at line
  457 and base step at line 465).
- **Note**: Algorithm 1 takes a $0$-indexed basis $B = \{b_0, b_1, \ldots, b_{k-1}\}$ of length
  $k = \mathrm{length}(B)$, initializes $\theta(b_0, b_0) \leftarrow \frac{1}{4}|b_0|$, and prints
  the loop header `1 ≤ i ≤ length(B)` while accessing $b_i$ and
  $V_i := \mathrm{span}\{b_0, \ldots, b_{i-1}\}$. For the $0$-indexed basis
  $\{b_0, \ldots, b_{k-1}\}$, the intended upper bound is `1 ≤ i < length(B)` (so the final
  iteration processes $b_{k-1}$, and $i = k$ would index past the end of $B$).
- **Formalization in Lean**:
  - [`GriessAlgorithm.lean`](Papers/arxiv_1903_02748/GriessAlgorithm.lean) indexes directly over
    `i : Fin k` starting from the empty prefix subcode $V_0 = \{0\}$ in
    `Papers.arxiv_1903_02748.griessPrefixCocycle`, so the $i = 0$ step sets
    $\theta(b_0, b_0) = \frac{1}{4}|b_0| \pmod 2$ and steps $1 \le i < k$ execute stages (D1)–(D4)
    through $b_{k-1}$ (`Papers.arxiv_1903_02748.griessBasisCocycle`).

## Source & Attribution

- **Title**: *(Re)constructing Code Loops*
- **Author(s)**: Ben Nagy, David Michael Roberts
- **Copyright**: Copyright © 2019–2020 Ben Nagy, David Michael Roberts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1903.02748 (`arXiv:1903.02748v2`, submitted 2019-03-07, updated 2020-03-11, manuscript dated 10 March 2020); DOI: https://doi.org/10.1080/00029890.2021.1852047; American Mathematical Monthly 128 Issue 2 (2021) 151–161
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Formalized directly from compiled lines `1–516` (up to `\end{document}`) of `code_loops_sandbox.tex` (`arXiv:1903.02748`, dated 10 March 2020; trailing post-`\end{document}` bibliography text at lines `517–644` excluded).
- **Formalization notes summary**: Two minor manuscript typos—the $v\setminus w$ vs. $w\setminus v$ corner label on the Section 2 displayed $4 \times 4$ cocycle table ([`QuaternionCocycle.lean`](Papers/arxiv_1903_02748/QuaternionCocycle.lean)) and the $0$-indexed loop upper bound in Algorithm 1 (line 467, formalized via `i : Fin k` in [`GriessAlgorithm.lean`](Papers/arxiv_1903_02748/GriessAlgorithm.lean))—are documented in `## Formalization Notes`.

## Modules

- [`QuaternionCocycle.lean`](Papers/arxiv_1903_02748/QuaternionCocycle.lean) — Section 2 reconstruction of $Q_8$ from $V_4$ and $\mathbb{F}_2$ (Eq. (1)), plus axis-orientation verification of the displayed $4 \times 4$ cocycle table.
- [`CodesAndGolay.lean`](Papers/arxiv_1903_02748/CodesAndGolay.lean) — Example 2 Hamming `(8, 4)` code, Example 3 explicit 12-vector Golay basis `golayCode`, `golayCode = golayV ⊕ golayW`, `golayW = golayW₁Sub ⊕ golayW₂Sub`, Example 4 subcode `m16Code`, and basis weight-divisibility lemmas.
- [`GriessAlgorithm.lean`](Papers/arxiv_1903_02748/GriessAlgorithm.lean) — Algorithm 1 stages `(D1)–(D4)` for arbitrary bit choices $\rho$, slice consistency, coboundary shift against `Loop.griessCanonicalStep`, iterative prefix tower `griessPrefixCocycle`, and coincidence with `Loop.griessCocycle` when $\rho \equiv 0$.
- [`MoufangM16.lean`](Papers/arxiv_1903_02748/MoufangM16.lean) — Central twisted extensions (Eq. (2), Lemma 1), Moufang identities, Example 1 and Figure 2 cocycle `m16Cocycle`, Chein's $M_{16}(C_2 \times C_4)$, splitting $M|_U \simeq \mathbb{F}_2 \times U$, and Example 4 realization of `MoufangM16` and `CheinM16` as code loops over `m16Code`.
- [`ParkersLoop.lean`](Papers/arxiv_1903_02748/ParkersLoop.lean) — Parker's cocycle and Parker's loop $\mathcal{P}$ of order `8192`, Moufang/diassociativity/non-associativity, permutation-equivalence uniqueness on `BinaryGolay.code`, vanishing on `golayV` yielding $(\mathbb{F}_2)^7 < \mathcal{P}$, Lemma 2 decomposition formulas (`codeCocycle_decomposition`, `codeCocycle_decomposition_upper`, `card_union_sq_eq`, Eq. (6)), simplified 8-term identity, and `(golayV ∪ golayW)²` size `16129`.
- [`ParkersStructure.lean`](Papers/arxiv_1903_02748/ParkersStructure.lean) — Evaluation of `parkerCocycle` on `golayW`, $8 \times 8$ block invariance under `golayW₁`, $\mathcal{P}|_W \simeq (\mathbb{F}_2)^3 \times M_{16}$, the elementary subgroup $(\mathbb{F}_2)^6 < (\mathbb{F}_2)^3 \times M_{16} < \mathcal{P}$, subloop generation by $\mathcal{P}|_V$ and $\mathcal{P}|_W$, and full multiplication reconstruction.
- Reusable upstream library modules (`PaperLib`):
  - `PaperLib.Algebra.Loop.TwistedCocycle`
  - `PaperLib.Algebra.Loop.CodeCocycle`
  - `PaperLib.Algebra.Loop.GriessConstruction`
  - `PaperLib.InformationTheory.Coding.BinaryHamming`

## Source-to-Lean Correspondence

| Paper Item (`code_loops_sandbox.tex`) | Lean Declarations | Module |
|:--- |:--- |:--- |
| Sec. 2 ($Q_8$, $\pi$, $Z(Q_8) \simeq \mathbb{F}_2$, $s$, $d$, Eq. (1), $Q_8 \simeq \mathbb{F}_2 \times_d V_4$) | `quatProj`, `quatSignHom`, `ker_quatProj_eq_center`, `quatSection`, `quatCocycle`, `isNormalizedCocycle_quatCocycle`, `quatCentralTwistEquiv` | `QuaternionCocycle.lean` |
| Sec. 2 displayed $4 \times 4$ table (`lines 147–153`) | `quatDisplayedTable`, `quatDisplayedTable_ne_quatCocycle_apply`, `quatDisplayedTable_eq_swap`, `areCoboundaryEquiv_quatCocycle_quatDisplayedTable`, `quatDisplayedCentralTwistEquiv` | `QuaternionCocycle.lean` |
| Sec. 3 Def. loop, Eq. (2) & Lemma 1 ($\mathbb{F}_2 \times_\alpha V$, kernel, $f=0 \implies$ group) | `Loop`, `Loop.CentralTwist.loopOfNormalized`, `centralTwist_proj_surjective`, `ker_proj_eq_range_inl`, `centralTwistGroupOfTwistEqZero`, `centralTwist_mul_assoc_of_twist_eq_zero` | `Loop/TwistedCocycle.lean`, `MoufangM16.lean` |
| Sec. 3 Def. Moufang loop & consequences | `Loop.IsMoufang`, `Loop.CodeLoop.mul_assoc_of_two_gen`, `moufang_left_alt`, `moufang_right_alt`, `moufang_cube_assoc`, `moufang_existsUnique_inv` | `Loop/Basic.lean`, `Loop/CodeCocycle.lean`, `MoufangM16.lean` |
| Sec. 3 Example 1 & Fig. 2 ($M = M_{16}(C_2 \times C_4)$, $M\mid_U \simeq \mathbb{F}_2 \times U$) | `m16Cocycle`, `m16FigureTable`, `m16Cocycle_eq_figureTable`, `MoufangM16`, `CheinM16`, `cheinM16MulEquiv`, `m16SubspaceU`, `m16Cocycle_eq_zero_of_mem_U`, `moufangM16RestrictEquivProd` | `MoufangM16.lean` |
| Sec. 4 bitwise AND, weight, inclusion/exclusion, `IsDoublyEven` | `BinaryWord.quarterWeight`, `BinaryWord.halfInterWeight`, `BinaryWord.tripleInterParity`, `BinaryWord.hammingNorm_add_mul_add_two_mul_triple`, `BinaryWord.two_dvd_hammingNorm_mul` | `Loop/CodeCocycle.lean` |
| Sec. 4 Example 2 (Hamming $(8, 4)$ code) | `hamming84Matrix`, `hamming84Code`, `isDoublyEven_hamming84Code`, `isSelfDual_hamming84Code`, `isPermutationEquivalent_hamming84Code`, `hammingMinDist_hamming84Code` | `CodesAndGolay.lean` |
| Sec. 4 Example 3 (Extended binary Golay code basis) | `golayMatrix`, `golayBasis`, `golayCode`, `golayCodeBasis`, `isDoublyEven_golayCode`, `isSelfDual_golayCode`, `isPermutationEquivalent_golayCode`, `hammingMinDist_golayCode` | `CodesAndGolay.lean` |
| Sec. 4 Definition of code cocycle & code loop (Eqs. (3)–(5)) & Example 4 | `Loop.IsCodeCocycle`, `Loop.CodeLoop`, `Loop.IsCodeLoop`, `m16Code`, `m16CodeCocycle`, `isCodeCocycle_m16CodeCocycle`, `moufangM16EquivCodeLoop`, `isCodeLoop_moufangM16`, `isCodeLoop_cheinM16` | `Loop/CodeCocycle.lean`, `CodesAndGolay.lean`, `MoufangM16.lean` |
| Sec. 4 Griess Thm 10 uniqueness (`areCoboundaryEquiv`, loop iso) | `Loop.IsCodeCocycle.areCoboundaryEquiv`, `Loop.CodeLoop.mulEquivOfIsCodeCocycle`, `Loop.CodeLoop.areEquivalentExtensionsOfIsCodeCocycle` | `Loop/CodeCocycle.lean` |
| Sec. 5 Griess existence (`griessCanonicalStep`, `griessCocycle`) | `Loop.griessCanonicalStep`, `Loop.isCodeCocycle_griessCanonicalStep`, `Loop.griessCocycle`, `Loop.griessCocycle_eq_cubic_sum`, `Loop.exists_codeLoop` | `Loop/GriessConstruction.lean` |
| Sec. 5 Algorithm 1 ($\rho$ general & $\rho \equiv 0$, stages D1–D4) | `griessAlgoStep`, `griessAlgoStep_eq_canonical_add_coboundary`, `griessPrefixCocycle`, `griessBasisCocycle`, `griessCocycle_eq_griessBasisCocycle_zero` | `GriessAlgorithm.lean` |
| Sec. 5 Lemma 2 (Eq. (6), $(V \cup W)^2$ cardinality) | `codeCocycle_decomposition`, `codeCocycle_decomposition_upper`, `card_union_sq_eq`, `parkerCocycle_decomposition`, `parkerCocycle_decomposition_upper`, `natCard_parker_union_sq` | `ParkersLoop.lean` |
| Sec. 5 Parker's loop $\mathcal{P}$, order `8192`, table sizes, $\mathcal{P}\mid_V \simeq (\mathbb{F}_2)^7$ | `parkerCocycle`, `parkerCocycle_eq_algo_zero`, `ParkersLoop`, `isMoufang_parkersLoop`, `natCard_parkersLoop`, `natCard_parkersLoop_mulTable`, `natCard_golayCode_sq`, `not_mul_assoc_parkersLoop`, `parkerCocycle_eq_zero_of_mem_golayV`, `parkersLoopRestrictVEquivFin7`, `natCard_parkersLoopRestrictV` | `ParkersLoop.lean` |
| Sec. 5 $8 \times 8$ block structure & $\mathcal{P}\mid_W \simeq (\mathbb{F}_2)^3 \times M$ | `parkerCocycle_mem_golayW_eq_m16Cocycle`, `parkerCocycle_add_mem_golayW₁`, `parkerCocycle_block_eq_figureTable`, `ParkersLoopRestrictW`, `parkersLoopRestrictWEquivFin3Prod`, `parkersLoopRestrictWEquivW₁ProdM16`, `natCard_parkersLoopRestrictW` | `ParkersStructure.lean` |
| Sec. 6 $(\mathbb{F}_2)^6 < (\mathbb{F}_2)^3 \times M < \mathcal{P}$, generation, Eq. (4) reduction | `parkerSubspaceWU`, `parkerCocycle_eq_zero_of_mem_WU`, `ParkersLoopRestrictWU`, `parkersLoopRestrictWUEquivFin6`, `range_parkersLoopRestrictWUIntoFin3Prod`, `parkersLoopRestrictWUHom`, `parkerCocycle_offDiag_swap`, `subloopClosure_parkersLoop_V_union_W`, `parkersLoop_mul_reconstruction` | `ParkersLoop.lean`, `ParkersStructure.lean` |
