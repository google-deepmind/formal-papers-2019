# Commutators, Matrices and an Identity of Copeland

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Darij Grinberg**, *Commutators, matrices and an identity of Copeland*,
[`arXiv:1908.09179v1`](https://arxiv.org/abs/1908.09179v1) (submitted 2019-08-24).

## Formalization Notes

1. **Proposition 2.3 (Section 2.3, `main.tex:451-455`)**
   - **Compiled statement in `arXiv:1908.09179v1`**: *"Let $k \in \mathbb{N} \cup \{\infty\}$ and $\ell \in \mathbb{N}$. Then, any $k \times \ell$-matrix is quasi-lower-triangular. More concretely: Any $k \times \ell$-matrix is $(\ell - 1)$-lower-triangular."*
   - **Note**: Under Definition 2.1 (`main.tex:427-436`), a matrix $A$ is $d$-lower-triangular if $A_{i, j} = 0$ for all $(i, j)$ satisfying $i < j + d$. For $\ell \ge 2$, a $k \times \ell$ matrix (with $k \ge 1$) need not be $(\ell - 1)$-lower-triangular: at $(i, j) = (0, 0)$ we have $0 < 0 + (\ell - 1)$ whenever $\ell \ge 2$, yet $A_{0, 0}$ can be arbitrary (for instance $A_{0, 0} = 1$ in $\mathbb{Z}$). Rather, since every column index $j \in \{0, 1, \ldots, \ell - 1\}$ satisfies $j \le \ell - 1$, we have $j + (1 - \ell) \le 0 \le i$ for all $i$, so every $k \times \ell$ matrix is $(1 - \ell)$-lower-triangular (a minor sign slip $\ell - 1 \leftrightarrow 1 - \ell$ in the explicit shift parameter; the qualitative conclusion that every $k \times \ell$ matrix is quasi-lower-triangular is unaffected and no downstream proof in the paper uses the explicit value $\ell - 1$).
   - **Lean counterexample and sharp statement**:
     - Counterexample to $(\ell - 1)$-lower-triangularity for $k = 2, \ell = 2$ over $\mathbb{Z}$: `Papers.arxiv_1908_09179.not_isKLowerTriangular_ell_sub_one_counterexample` in `Papers/arxiv_1908_09179/GeneralFormula.lean`.
     - Sharp amended bound $(1 - \ell)$-lower-triangular (and quasi-lower-triangularity): `Papers.arxiv_1908_09179.isKLowerTriangular_of_finite_cols` and `Papers.arxiv_1908_09179.isQuasiLowerTriangular_of_finite_cols` in `Papers/arxiv_1908_09179/QuasiLowerTriangular.lean`.

## Source & Attribution

- **Title**: *Commutators, matrices and an identity of Copeland*
- **Author**: Darij Grinberg
- **Source**: [https://arxiv.org/abs/1908.09179v1](https://arxiv.org/abs/1908.09179v1) (`arXiv:1908.09179v1`, 2019-08-24, `math.RA`, `math.CO`)
- **Public-Domain Dedication / Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (`CC0 1.0`), [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, corollaries, theorems, and
examples in `arXiv:1908.09179v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Finite and countably infinite quasi-lower-triangular matrices**
   (`Papers.arxiv_1908_09179.QuasiLowerTriangular`):
   uniformly models $u \times v$ matrices for $u, v \in \mathbb{N} \cup \{\infty\}$ via
   `Papers.arxiv_1908_09179.MatrixDim` (`Fin n` for finite dimensions and `ℕ` for $\infty$),
   formalizing $k$-lower-triangularity (`Papers.arxiv_1908_09179.IsKLowerTriangular`,
   Definition 2.1), quasi-lower-triangularity (`Papers.arxiv_1908_09179.IsQuasiLowerTriangular`,
   Definition 2.2), finite-column and finite-support sufficient conditions (Propositions 2.3 and
   2.4), entrywise `finsum` multiplication (`Papers.arxiv_1908_09179.qltMul`), closure
   (Proposition 2.5), associativity (`Papers.arxiv_1908_09179.qltMul_assoc`, Proposition 2.6), the
   unital ring `Papers.arxiv_1908_09179.QuasiLowerTriangular m R`, and its canonical ring
   isomorphism `Papers.arxiv_1908_09179.QuasiLowerTriangular.ringEquivMatrixFin` with
   `Matrix (Fin n) (Fin n) R` when $m = n \in \mathbb{N}$.
2. **Commutators and the adjoint binomial identity** (`Papers.arxiv_1908_09179.Commutators`):
   formalizes the ring commutator $[a, b] = ab - ba$ (`Papers.arxiv_1908_09179.ringCommutator`),
   the $\mathbb{Z}$-linear adjoint operator $\mathrm{ad}_a$ (`Papers.arxiv_1908_09179.adOp`,
   `Papers.arxiv_1908_09179.adEnd`), the binomial expansion for commuting ring elements
   (`Papers.arxiv_1908_09179.commute_add_pow`, Proposition 3.4), and the iterated adjoint formula
   $a^i b = \sum_{j=0}^i \binom{i}{j} \mathrm{ad}_a^{i-j}(b) a^j$
   (`Papers.arxiv_1908_09179.pow_mul_eq_sum_choose_adOp_iterate`, Lemma 3.3).
3. **The general matrix formula** (`Papers.arxiv_1908_09179.GeneralFormula`):
   constructs the shift matrix $S$ (`Papers.arxiv_1908_09179.shiftMat`, corresponding to
   `TauCeti.superdiagonalShift` on `Fin m`), the commutator matrix $U_b$
   (`Papers.arxiv_1908_09179.commMat`), the power vector $H_c$ (`Papers.arxiv_1908_09179.powVec`),
   standard basis vectors $e_j$ and $e_j^T$ (`Papers.arxiv_1908_09179.stdVec`,
   `Papers.arxiv_1908_09179.stdRow`), and the top-rows relation $\equiv_k$
   (`Papers.arxiv_1908_09179.RowEquiv`, Definition 3.9), proving Theorem 2.7
   \[
     (ba)^n = e_0^T (U_b S)^n H_1 \qquad (n < m)
   \]
   both uniformly for $m \in \mathbb{N} \cup \{\infty\}$
   (`Papers.arxiv_1908_09179.pow_mul_eq_stdRow_qltMul_pow_powVec`) and directly in terms of
   standard finite matrix multiplication on `Matrix (Fin m) (Fin m) L`
   (`Papers.arxiv_1908_09179.pow_mul_eq_stdRow_mul_pow_powVec_fin`), together with Example 2.8
   ($m = 3$, $n = 2$).
4. **Weyl-algebraic application and Copeland's identity**
   (`Papers.arxiv_1908_09179.WeylApplication`):
   defines the polynomial derivative matrix $V_g$ (`Papers.arxiv_1908_09179.polyDerivMat`) for
   $a, h, x$ in a $K$-algebra $L$ satisfying $[a, x] = h$ and $[h, a] = [h, x] = 0$, proves
   $U_{g(x)} = V_g$ (`Papers.arxiv_1908_09179.commMat_aeval_eq_polyDerivMat`, Proposition 4.3) and
   Tom Copeland's identity
   \[
     (g(x) \cdot a)^n = e_0^T (V_g S)^n H_1 \qquad (n < m)
   \]
   (`Papers.arxiv_1908_09179.aeval_mul_pow_eq_stdRow_qltMul_pow_powVec` and
   `Papers.arxiv_1908_09179.aeval_mul_pow_eq_stdRow_mul_pow_powVec_fin`, Theorem 4.2), and
   instantiates the hypotheses on the differential operator algebra $\mathrm{End}_K(K[t])$
   (`Papers.arxiv_1908_09179.copeland_polyEnd_example`, Example 4.1).

## Section-to-Module Mapping

| Paper Section | Informal Contents | Lean Module |
|:--- |:--- |:--- |
| §2.1, §3.2 | Standing commutator notations $[a, b]$, $\mathrm{ad}_a$, Proposition 3.4, Lemma 3.3 | `Papers/arxiv_1908_09179/Commutators.lean` |
| §2.2–2.3 | Finite and infinite matrices, Definitions 2.1–2.2, Propositions 2.3–2.6, product closure and associativity | `Papers/arxiv_1908_09179/QuasiLowerTriangular.lean` |
| §2.4–2.5, §3.1, §3.3–3.7 | $S$, $U_b$, $H_c$, $e_j$, Lemmas 3.5–3.6, Propositions 3.1–3.2 & 3.7–3.8, $\equiv_k$ (Definition 3.9, Lemmas 3.10–3.13), Theorem 2.7, Example 2.8 | `Papers/arxiv_1908_09179/GeneralFormula.lean` |
| §4.1–4.3 | Polynomial derivative matrix $V_g$, Example 4.1, Propositions 4.3–4.5, Corollary 4.6, Theorem 4.2 | `Papers/arxiv_1908_09179/WeylApplication.lean` |
