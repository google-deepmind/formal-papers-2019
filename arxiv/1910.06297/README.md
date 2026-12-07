# Formalization of arXiv:1910.06297 — *Non trivial idempotents of the matrix rings over polynomial ring $Z_{pqr}[x]$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Gaurav Mittal's paper classifying all nontrivial
idempotents of the $2 \times 2$ matrix ring $M_2(\mathbb{Z}_{pqr}[x])$ for distinct primes
$p, q, r > 3$, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
over Mathlib alongside `PaperLib.RingTheory.Polynomial.Armendariz` and
`PaperLib.Data.ZMod.LocalStructure`. All package declarations live inside
`namespace Papers.arxiv_1910_06297`.

## Formalization Notes

Formalization of Gaurav Mittal, *Non trivial idempotents of the matrix rings over polynomial ring
$Z_{pqr}[x]$* ([arXiv:1910.06297](https://arxiv.org/abs/1910.06297),
`main.tex`).

All formal statements in the paper (Lemma 2.1, Theorem 2.1, Theorem 2.2, Lemma 2.2, Lemma 3.1,
Example 3.1, Lemma 3.2, Lemma 3.3, and Theorem 3.1) hold exactly as stated. Five typographical
discrepancies occur solely inside proof paragraphs of Section 3 (`main.tex`, lines 130, 132, 255,
262, and 287). Each is documented below with a compiling Lean counterexample over `ZMod (p * q * r)`
or `Matrix (Fin 2) (Fin 2) (ZMod (p * q * r))[X]` satisfying the paper's standing assumptions
(`p, q, r > 3` distinct primes) and its amended statement in
[`Papers/arxiv_1910_06297/Errata.lean`](Papers/arxiv_1910_06297/Errata.lean).

---

### 1. Lemma 3.1 proof, Case 3 (`main.tex`, line 130)

- **Source text**: For the system $y \equiv 0 \pmod{p}$, $y \equiv 1 \pmod{q}$,
  $y \equiv 0 \pmod{r}$, the proof writes $y \equiv (pr)^{r-1} \pmod{pqr}$.
- **Note**: The exponent $r - 1$ is a typographical slip for $q - 1$ (the statement of
  Lemma 3.1 at `main.tex`, line 115 lists $(pr)^{q-1}$ accurately). While $(pr)^{r-1}$ is divisible
  by $p$ and $r$, its reduction modulo $q$ need not equal $1$.
- **Lean counterexample**: `Papers.arxiv_1910_06297.ZMod.errata_lemma3_1_case3_counterexample`
  (`p = 5`, `q = 11`, `r = 7`) verifies
  `(ZMod.cast (((5 : ℕ) * 7 : ZMod (5 * 11 * 7)) ^ (7 - 1)) : ZMod 11) ≠ 1`.
- **Formalized statement**: `Papers.arxiv_1910_06297.ZMod.errata_lemma3_1_case3_repair` (and
  `Papers.arxiv_1910_06297.ZMod.crtTripleEquiv_mul_fst_thd_pow` in `Congruences.lean`) proves that
  $(pr)^{q-1}$ reduces to $(0, 1, 0)$ modulo $(p, q, r)$ for all distinct primes `p, q, r`.

### 2. Lemma 3.1 proof, Case 4 (`main.tex`, line 132)

- **Source text**: For the system $y \equiv 1 \pmod{p}$, $y \equiv 0 \pmod{q}$,
  $y \equiv 0 \pmod{r}$, the proof writes $y \equiv (qr)^{r-1} \pmod{pqr}$.
- **Note**: The exponent $r - 1$ is a typographical slip for $p - 1$ (the statement of
  Lemma 3.1 at `main.tex`, line 115 lists $(qr)^{p-1}$ accurately). While $(qr)^{r-1}$ is divisible
  by $q$ and $r$, its reduction modulo $p$ need not equal $1$.
- **Lean counterexample**: `Papers.arxiv_1910_06297.ZMod.errata_lemma3_1_case4_counterexample`
  (`p = 5`, `q = 7`, `r = 11`) verifies
  `(ZMod.cast (((7 : ℕ) * 11 : ZMod (5 * 7 * 11)) ^ (11 - 1)) : ZMod 5) ≠ 1`.
- **Formalized statement**: `Papers.arxiv_1910_06297.ZMod.errata_lemma3_1_case4_repair` (and
  `Papers.arxiv_1910_06297.ZMod.crtTripleEquiv_mul_snd_thd_pow` in `Congruences.lean`) proves that
  $(qr)^{p-1}$ reduces to $(1, 0, 0)$ modulo $(p, q, r)$ for all distinct primes `p, q, r`.

### 3. Theorem 3.1 proof, Case 2(4) (`main.tex`, line 255)

- **Source text**: When $\det G = 0$ and $e + h = p^{(q-1)(r-1)}$, the proof writes
  $e(x)(1 - e(x)) - f(x)g(x) = pq\, k(x)$ for some $k(x) \in \mathbb{Z}_{pqr}[x]$.
- **Note**: The factor $pq$ is a typographical slip for $qr$ (the statement of Theorem 3.1,
  Part 1(b) at `main.tex`, line 190 pairs $I = p^{(q-1)(r-1)}$ with $J = qr$ accurately). The
  printed condition $pq\, k(x)$ is neither necessary nor sufficient for idempotence when $\det G = 0$
  and $\mathrm{tr}\, G = p^{(q-1)(r-1)}$.
- **Lean counterexamples**:
  - `Papers.arxiv_1910_06297.Matrix.errata_thm3_1_case2_4_necessity_counterexample`: for `p = 5`,
    `q = 7`, `r = 11` and `I = 5 ^ ((7 - 1) * (11 - 1))`, taking `e = C 2`, `f = C 1`, `g = C 75`
    produces a nontrivial idempotent $G \in M_2(\mathbb{Z}_{385}[x])$ with $\det G = 0$ and
    $\mathrm{tr}\, G = C I$ for which $e(1 - e) - fg$ is not a multiple of $5 \cdot 7$.
  - `Papers.arxiv_1910_06297.Matrix.errata_thm3_1_case2_4_sufficiency_counterexample`: for the same
    primes and `I`, taking `e = C 2`, `f = C 1`, `g = C (-37)` satisfies
    $e(1 - e) - fg = C(5 \cdot 7) \cdot 1$, yet the resulting matrix $G$ is not idempotent.
- **Formalized statement**: `Papers.arxiv_1910_06297.Matrix.errata_thm3_1_case2_4_repair` (and
  `Papers.arxiv_1910_06297.Matrix.isDetZeroClass_iff` in `MatrixForms.lean`) characterizes
  idempotence when $\det G = 0$ and $\mathrm{tr}\, G = C(p^{(q-1)(r-1)})$ via
  $e(1 - e) - gf = C(qr) \cdot k$.

### 4. Theorem 3.1 proof, Case 3(1) (`main.tex`, line 262)

- **Source text**: In the subcase $\det G = (pq)^{r-1}$ and $e + h = 2(pq)^{r-1}$ (with $f = g = 0$
  and $e^2 = e$, $h^2 = h$), the proof writes: *"It can be easily seen that the only possible value
  of $e$ and $h$ in this case is $2(pq)^{r-1}$. Thus,
  $G = \begin{bmatrix} (pq)^{r-1} & 0 \\ 0 & (pq)^{r-1} \end{bmatrix}$."*
- **Note**: The coefficient $2$ in $2(pq)^{r-1}$ is a typographical slip for $(pq)^{r-1}$ (as
  correctly written in the displayed matrix immediately following it and in the theorem statement
  at `main.tex`, lines 197–199). When $r > 3$, $2(pq)^{r-1}$ is neither idempotent nor satisfies
  $x + x = x$.
- **Lean counterexample**: `Papers.arxiv_1910_06297.ZMod.errata_thm3_1_case3_1_counterexample`
  (`p = 5`, `q = 7`, `r = 11`) shows `e = 2 * (5 * 7) ^ 10` in `ZMod 385` satisfies
  `¬ IsIdempotentElem e` and `e + e ≠ e`.
- **Formalized statement**: `Papers.arxiv_1910_06297.Matrix.errata_thm3_1_case3_1_repair` proves
  that when `p, q, r > 3` are distinct primes, an idempotent $G \in M_2(\mathbb{Z}_{pqr}[x])$ has
  $\det G = C((pq)^{r-1})$ and $\mathrm{tr}\, G = C(2(pq)^{r-1})$ if and only if
  $G = \begin{bmatrix} (pq)^{r-1} & 0 \\ 0 & (pq)^{r-1} \end{bmatrix}$.

### 5. Theorem 3.1 proof, Case 3 symmetry remark (`main.tex`, line 287)

- **Source text**: *"For $\det G = (qr)^{p-1}$ or $(pr)^{q-1}$, idempotents can be determined with
  the similar approach as applied for $\det G = (pq)^{p-1}$."*
- **Note**: The exponent in $(pq)^{p-1}$ is a typographical slip for $(pq)^{r-1}$, which is
  the case analyzed in lines 258–285. In general $(pq)^{p-1}$ is not an idempotent of
  $\mathbb{Z}_{pqr}$.
- **Lean counterexample**: `Papers.arxiv_1910_06297.ZMod.errata_thm3_1_line287_counterexample`
  (`p = 5`, `q = 7`, `r = 11`) shows
  `¬ IsIdempotentElem (((5 : ℕ) * 7 : ZMod (5 * 7 * 11)) ^ (5 - 1))`.
- **Formalized statement**: `Papers.arxiv_1910_06297.Matrix.isPairDetClass_iff_of_eq`
  (`PrimePowerDet.lean`) and `Papers.arxiv_1910_06297.Matrix.isNontrivialIdempotent_zmod_triple_iff`
  (`Classification.lean`) cover the symmetric cases $\det G = C((pq)^{r-1})$, $C((qr)^{p-1})$, and
  $C((pr)^{q-1})$.

## Source & Attribution

- **Title**: *Non trivial idempotents of the matrix rings over polynomial ring $Z_{pqr}[x]$*
- **Author**: Gaurav Mittal
- **Copyright**: Copyright © 2019 Gaurav Mittal (retained under CC BY 4.0)
- **Source**: [arXiv:1910.06297v2](https://arxiv.org/abs/1910.06297) (submitted `2019-10-14`,
  updated `2020-11-15`; published in *Serdica Mathematical Journal*, Vol. 46, No. 1, 2020); LaTeX
  source at `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is licensed "as is" and without warranties of any
  kind (see Section 5 of the CC BY 4.0 license at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under
  `Papers/arxiv_1910_06297/` and `README.md`) is an AI-generated adaptation translating the
  mathematical statements and proofs of the source paper into Lean 4. No endorsement by or
  affiliation with the original author is implied.

## Scope

- **Coverage**: All formal definitions, lemmas, examples, and theorems from Sections 2 and 3 of
  `main.tex` (Sections 1 and 4 are narrative introduction and discussion).
- **Lean module root**: `Papers.arxiv_1910_06297` (`Papers/arxiv_1910_06297/`).

## Mathematical Overview

All declarations below reside in `namespace Papers.arxiv_1910_06297`.

1. **Preliminaries on Reduced Rings and $2 \times 2$ Idempotent Matrices
   ([`Preliminaries.lean`](Papers/arxiv_1910_06297/Preliminaries.lean))**:
   - Proves that $\mathbb{Z}_n$ is reduced whenever $n$ is squarefree
     (`ZMod.isReduced_of_squarefree`) and `IsReduced (ZMod n) ↔ Squarefree n` for $n \ne 0$
     (`ZMod.isReduced_iff_squarefree`), and proves via Armendariz's theorem that idempotents of
     $R[X]$ coincide with constant idempotents for any reduced ring $R$
     (`Polynomial.isIdempotentElem_iff_of_isReduced`).
   - Proves that for any $2 \times 2$ idempotent matrix $G$ over a commutative reduced ring $R$,
     both $\det G$ and $\mathrm{tr}\, G$ lie in $R$
     (`Matrix.det_and_trace_mem_range_C_of_isIdempotentElem`,
     `Matrix.zmod_det_and_trace_mem_range_C_of_isIdempotentElem`), alongside entrywise $2 \times 2$
     idempotence bridges and the $2^m$ count of idempotents in $\mathbb{Z}_n$
     (`ZMod.card_isIdempotentElem`).
2. **Chinese Remainder Congruences and Idempotents Modulo $pqr$
   ([`Congruences.lean`](Papers/arxiv_1910_06297/Congruences.lean))**:
   - Constructs `ZMod.crtTripleEquiv` and `Polynomial.zmodCrtTripleEquiv`, classifies and
     separates the $8$ idempotents of $\mathbb{Z}_{pqr}$ and $\mathbb{Z}_{pqr}[x]$
     (`ZMod.isIdempotentElem_triple_iff`, `ZMod.nodup_idempotents_triple`,
     `Polynomial.isIdempotentElem_zmod_triple_iff`), evaluates the concrete case $\mathbb{Z}_{105}$
     (`ZMod.idempotents_105_values`, `ZMod.isIdempotentElem_105_iff`), and determines all $8$
     solutions modulo $pqr$ of the quadratic congruences $x^2 \equiv x + 2 p^{(q-1)(r-1)}$ and
     $x^2 \equiv x + 2 (pq)^{r-1}$ (`ZMod.sq_eq_add_two_mul_single_pow_iff`,
     `ZMod.sq_eq_add_two_mul_pair_pow_iff`, proved without needing the odd-prime restriction).
3. **Matrix Forms and Zero-Determinant Classification
   ([`MatrixForms.lean`](Papers/arxiv_1910_06297/MatrixForms.lean))**:
   - Defines `Matrix.ofFinTwo`, all normal-form predicates (`IsDetZeroUnitTraceForm`,
     `detZeroIdempotentPairs`, `IsDetZeroScaledForm`, `IsDetZeroClass`, `IsPairDetScalarForm`,
     `IsPairDetSplitForm`, `pairDetMixedTrace`, `IsPairDetMixedForm`, `IsPairDetClass`,
     `IsSingleDetScalarForm`, `IsSingleDetSplitForm`, `IsSingleDetClass`), CRT divisibility criteria
     (`Matrix.exists_mul_C_eq_iff`), and Part 1 of Theorem 3.1 (`Matrix.isDetZeroClass_iff`, proved
     for all distinct primes `p, q, r`).
4. **Pair-Power and Single-Power Determinant Classifications
   ([`PrimePowerDet.lean`](Papers/arxiv_1910_06297/PrimePowerDet.lean))**:
   - Proves Parts 2 and 3 of Theorem 3.1 in full iff form (`Matrix.isPairDetClass_iff` for
     `3 < r` and `Matrix.isSingleDetClass_iff` for `3 < q, r`) together with their modulus-transport
     forms (`Matrix.isPairDetClass_iff_of_eq`, `Matrix.isSingleDetClass_iff_of_eq`).
5. **Complete Classification and Non-Constant Polynomial Witnesses
   ([`Classification.lean`](Papers/arxiv_1910_06297/Classification.lean))**:
   - Combines Parts 1–3 into the complete bidirectional classification
     `Matrix.isNontrivialIdempotent_zmod_triple_iff` and implication form
     `Matrix.classification_of_isNontrivialIdempotent_zmod_triple` for distinct primes $p, q, r > 3$.
   - Verifies joint consistency and non-degeneracy via six private non-constant polynomial matrix
     sanity-check witnesses over $\mathbb{Z}_{5 \cdot 7 \cdot 11}[X] = \mathbb{Z}_{385}[X]$ covering
     Parts 1(a), 1(b), 2(b), 2(c), 2(d), and 3(b).
6. **Witnessed Proof-Text Discrepancies
   ([`Errata.lean`](Papers/arxiv_1910_06297/Errata.lean), `## Formalization Notes`)**:
   - Provides compiling Lean counterexamples and adjusted formulations for five typographical slips
     inside the proof paragraphs of Section 3 (`main.tex`, lines 130, 132, 255, 262, and 287).

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_1910_06297`.

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Lemma 2.1 (lines 82–88) | `Preliminaries.lean` | `ZMod.isReduced_of_squarefree`, `ZMod.isReduced_iff_squarefree` |
| Sec. 2, Theorem 2.1 (lines 90–95) | `Preliminaries.lean` | `Matrix.det_and_trace_mem_range_C_of_isIdempotentElem`, `Matrix.zmod_det_and_trace_mem_range_C_of_isIdempotentElem` |
| Sec. 2, Theorem 2.2 (lines 97–103) | `Preliminaries.lean` | `Polynomial.isIdempotentElem_iff_of_isReduced`, `Polynomial.eq_C_coeff_zero_of_isIdempotentElem` |
| Sec. 2, Lemma 2.2 (lines 105–107) | `Preliminaries.lean` | `ZMod.card_isIdempotentElem` |
| Sec. 3, Lemma 3.1 (lines 113–144) | `Congruences.lean` | `ZMod.isIdempotentElem_triple_iff`, `ZMod.nodup_idempotents_triple`, `Polynomial.isIdempotentElem_zmod_triple_iff` |
| Sec. 3, Example 3.1 (lines 145–147) | `Congruences.lean` | `ZMod.idempotents_105_values`, `ZMod.isIdempotentElem_105_iff` |
| Sec. 3, Lemma 3.2 (lines 151–165) | `Congruences.lean` | `ZMod.sq_eq_add_two_mul_single_pow_iff` |
| Sec. 3, Lemma 3.3 (lines 167–173) | `Congruences.lean` | `ZMod.sq_eq_add_two_mul_pair_pow_iff` |
| Sec. 3, Theorem 3.1 Part 1 (lines 180–192, 237–256) | `MatrixForms.lean` | `Matrix.IsDetZeroUnitTraceForm`, `Matrix.detZeroIdempotentPairs`, `Matrix.IsDetZeroScaledForm`, `Matrix.IsDetZeroClass`, `Matrix.isDetZeroClass_iff` |
| Sec. 3, Theorem 3.1 Part 2 (lines 194–211, 258–287) | `MatrixForms.lean`, `PrimePowerDet.lean` | `Matrix.IsPairDetScalarForm`, `Matrix.IsPairDetSplitForm`, `Matrix.pairDetMixedTrace`, `Matrix.IsPairDetMixedForm`, `Matrix.IsPairDetClass`, `Matrix.isPairDetClass_iff`, `Matrix.isPairDetClass_iff_of_eq` |
| Sec. 3, Theorem 3.1 Part 3 (lines 212–224, 289–304) | `MatrixForms.lean`, `PrimePowerDet.lean` | `Matrix.IsSingleDetScalarForm`, `Matrix.IsSingleDetSplitForm`, `Matrix.IsSingleDetClass`, `Matrix.isSingleDetClass_iff`, `Matrix.isSingleDetClass_iff_of_eq` |
| Sec. 3, Theorem 3.1 Complete (lines 177–226, 305) | `Classification.lean` | `Matrix.isNontrivialIdempotent_zmod_triple_iff`, `Matrix.classification_of_isNontrivialIdempotent_zmod_triple` |
| Sec. 3 proof discrepancies (lines 130, 132, 255, 262, 287) | `Errata.lean` | `ZMod.errata_lemma3_1_*`, `Matrix.errata_thm3_1_case2_4_*`, `ZMod.errata_thm3_1_case3_1_counterexample`, `Matrix.errata_thm3_1_case3_1_repair`, `ZMod.errata_thm3_1_line287_counterexample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1910_06297/Preliminaries.lean` | 362 |
| `Papers/arxiv_1910_06297/Congruences.lean` | 732 |
| `Papers/arxiv_1910_06297/MatrixForms.lean` | 875 |
| `Papers/arxiv_1910_06297/PrimePowerDet.lean` | 1,174 |
| `Papers/arxiv_1910_06297/Classification.lean` | 446 |
| `Papers/arxiv_1910_06297/Errata.lean` | 397 |
| **Total (`Papers/arxiv_1910_06297/*.lean`)** | **3,986** |
