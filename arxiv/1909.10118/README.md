# Turán-Type Reverse Markov Inequalities for Polynomials with Restricted Zeros

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Tamás Erdélyi's paper
*Turán-type reverse Markov inequalities for polynomials with restricted zeros*
(`arXiv:1909.10118v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero external megatheorem or open-conjecture assumptions. All paper declarations
reside in `namespace Papers.arxiv_1909_10118`.

## Formalization Notes

The notes below record boundary discrepancies and proof-step formalization notes identified while
formalizing Tamás Erdélyi, *Turán-type reverse Markov inequalities for polynomials with restricted
zeros* (`arXiv:1909.10118v1`, dated September 21, 2019). None of these items affect the main
mathematical conclusions of the paper for positive degree $n \ge 1$.

---

### 1. Abstract & Section 2, Theorem 2.1 (`n = 0, k = 0` Empty Admissible Class)

- **Source location**: `arXiv:1909.10118v1`, Abstract (lines 48–51 of `main.tex`) and Section 2,
  Theorem 2.1 (lines 171–177 of `main.tex`).
- **Note**: Theorem 2.1 states the two-sided bound
  $$c_1 \left(\frac{n}{k+1}\right)^{1/2} \le \inf_P \frac{\|P'\|_{[-1,1]}}{\|P\|_{[-1,1]}} \le c_2 \left(\frac{n}{k+1}\right)^{1/2}$$
  for all integers $0 \le k \le n$, where the infimum ranges over all $0 \not\equiv P \in \mathcal{F}_{n,k}^c$
  having at least one zero in $[-1, 1]$. At the boundary pair $n = 0, k = 0$ (which satisfies
  $0 \le k \le n$), every member of $\mathcal{F}_{0,0}^c \subseteq \mathcal{P}_0^c$ is a constant
  polynomial; if it vanishes at a point of $[-1, 1]$, it is identically zero. Thus the admissible
  set of polynomials is empty, so its extended-real infimum in $[0, \infty]$ equals $+\infty$ rather
  than satisfying $\le c_2 (0 / 1)^{1/2} = 0$. In Section 4, Proof of Theorem 2.1 (line 388 of
  `main.tex`), the author writes "for a fixed positive integer $n$", indicating that $1 \le n$ was
  intended.
- **Lean counterexample**: `Papers.arxiv_1909_10118.restrictedUpperHalfDiskRootIcc_zero_zero_eq_empty`
  and `Papers.arxiv_1909_10118.iInf_restrictedUpperHalfDiskRootIcc_zero_zero` in
  `Papers/arxiv_1909_10118/MainTheorems.lean`.
- **Formalized statement**: Adding `1 ≤ n` guarantees that the admissible class is nonempty for every
  $0 \le k \le n$ (`Papers.arxiv_1909_10118.nonempty_restrictedUpperHalfDiskRootIcc`), and both the
  real `sInf` and extended-real `⨅` forms of Theorem 2.1 hold across all $1 \le n$ and $0 \le k \le n$
  (`Papers.arxiv_1909_10118.restrictedUpperHalfDiskRootIcc_sInf_bounds`,
  `Papers.arxiv_1909_10118.restrictedUpperHalfDiskRootIcc_iInf_bounds`).

---

### 2. Section 3, Lemma 3.1 (`n = 0` Constant-Polynomial Boundary Case)

- **Source location**: `arXiv:1909.10118v1`, Section 3, Lemma 3.1 (lines 223–229 of `main.tex`),
  with $\mathcal{F}_{n,k}^c$ defined for $0 \le k \le n$ in Section 1 (line 158 of `main.tex`).
- **Note**: Lemma 3.1 states that if $Q \in \mathcal{F}_{n,0}^c$ and
  $E_\delta := \{x \in [-1, 1] : |Q'(x) / Q(x)| \le n \delta\}$ for $\delta > 0$, then
  $m(E_\delta) < 70 e \delta$. At $n = 0$, the constant polynomial $Q(z) = 1$ belongs to
  $\mathcal{F}_{0,0}^c$, is nonzero and nonvanishing throughout $[-1, 1]$, and satisfies
  $|Q'(x) / Q(x)| = 0 \le 0 \cdot \delta$ for every $x \in [-1, 1]$, so $E_\delta = [-1, 1]$ has
  Lebesgue measure $2$. For any $0 < \delta \le \frac{1}{35 e}$ (for instance $\delta = 1 / 200$),
  $70 e \delta < 1 < 2 = m(E_\delta)$. In Section 4 (Proof of Theorem 2.2, lines 294–301 of
  `main.tex`), Lemma 3.1 is applied only at degree parameter $n - k \ge 162999 \ge 1$.
- **Lean counterexample**: `Papers.arxiv_1909_10118.not_volumeReal_logDerivSublevelIcc_lt_zero` in
  `Papers/arxiv_1909_10118/LogDerivSublevel.lean` (at $n = 0$, $Q = 1$, $\delta = 1 / 200$).
- **Formalized statement**: With the hypothesis `1 ≤ n`, the strict bound $m(E_\delta) < 70 e \delta$
  (and the sharper bound $m(E_\delta) < 16 \pi \delta$) holds for all $Q \in \mathcal{F}_{n,0}^c$
  and all $\delta > 0$ (`Papers.arxiv_1909_10118.volumeReal_logDerivSublevelIcc_lt`,
  `Papers.arxiv_1909_10118.volume_logDerivSublevelIcc_lt`).

---

### 3. Section 3, Lemma 3.6 (`V = 0` in the Strict Weighted Tail Inequality)

- **Source location**: `arXiv:1909.10118v1`, Section 3, Lemma 3.6 (lines 271–275 of `main.tex`).
- **Note**: Lemma 3.6 states that for $1 \le k \le n / 2$ and $W(x) := (1 - x)^{n - k} V(x)$
  with $V \in \mathcal{P}_k$, the strict inequality
  $$|y^{1/2} W(y)| < \|u^{1/2} W(u)\|_{[0,1]}$$
  holds for every $y \in [10(2k + 1) / n, 1]$. Unlike Lemmas 3.4 and Theorems 2.1 and 2.4 (which
  explicitly write $0 \not\equiv P$), Lemma 3.6 allows $V = 0 \in \mathcal{P}_k$, for which
  $W = 0$ and both sides equal $0$ (for example at $n = 30, k = 1, y = 1$). In the proof of
  Theorem 2.4 (lines 360–370 of `main.tex`), Lemma 3.6 is applied to $R'(x) = (1 - x)^{n - k} V(x)$
  for a nonconstant polynomial $R$, where $V \ne 0$ holds automatically.
- **Lean counterexample**: `Papers.arxiv_1909_10118.not_abs_rpow_half_mul_eval_lt_zero` in
  `Papers/arxiv_1909_10118/IncompletePolys.lean` (at $n = 30, k = 1, V = 0, y = 1$).
- **Formalized statement**: Under `V ≠ 0`, the strict inequality holds on $[10(2k + 1) / n, 1]$
  (`Papers.arxiv_1909_10118.abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt`), while the non-strict
  inequality `≤` holds unconditionally for all $V \in \mathcal{P}_k$
  (`Papers.arxiv_1909_10118.abs_rpow_half_mul_eval_one_sub_X_pow_mul_le`).

---

### 4. Section 4, Proof of Theorem 2.1 (Monotonicity Direction Note)

- **Source location**: `arXiv:1909.10118v1`, Section 4, Proof of Theorem 2.1 (lines 386–392 of
  `main.tex`).
- **Formalization note**: In reducing the upper bound of Theorem 2.1 to Theorem 2.4, lines 389–390
  state that for a fixed nonnegative integer $k$, $f(n, k)$ is decreasing on the set of integers
  $n \ge k$. Fixing $k$ while increasing $n$ increases the number $n - k$ of zeros restricted to
  $D^+$, so $f(n, k)$ increases at order $\sqrt{n}$ rather than decreasing: at $k = 0$, the infimum
  is at most $1$ when $n = 1$ (witnessed by $P(z) = z$) and strictly exceeds $1$ when $n = 1500$ by
  Komarov's inequality (`Papers.arxiv_1909_10118.not_antitone_sInf_restrictedUpperHalfDisk_fixed_k`
  in `Papers/arxiv_1909_10118/MainTheorems.lean`). Instead, $\mathcal{F}_{n_1, k_1}^c \subseteq
  \mathcal{F}_{n_2, k_2}^c$ holds whenever $n_1 \le n_2$ and $n_2 - k_2 \le n_1 - k_1$
  (`Papers.arxiv_1909_10118.restrictedUpperHalfDiskRootIcc_subset_of_le_of_sub_le`), which combines
  with Theorem 2.4 and the $k \le 2$ / $n - k \le 1$ boundary witnesses to establish the full upper
  bound of Theorem 2.1 for every $1 \le n$ and $0 \le k \le n$
  (`Papers.arxiv_1909_10118.exists_mem_restrictedUpperHalfDiskComplex_root_Icc_supNorm_derivative_le`).

## Source & Attribution

- **Title**: *Turán-type reverse Markov inequalities for polynomials with restricted zeros*
- **Author**: Tamás Erdélyi (Department of Mathematics, Texas A&M University)
- **Source**: [https://arxiv.org/abs/1909.10118](https://arxiv.org/abs/1909.10118) (`arXiv:1909.10118v1`, dated September 21, 2019)
- **Source License**: Creative Commons CC0 1.0 Universal Public Domain Dedication — [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Public-Domain Dedication & Warranties**: The source preprint was dedicated to the public domain by the author under CC0 1.0 Universal, which provides the work "as-is" without warranties of any kind (see Section 4(b) of the CC0 1.0 legal code for the disclaimer of warranties).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1909_10118/` and this `README.md` are an AI-generated formalization adapted from `arXiv:1909.10118v1`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by Tamás Erdélyi or any affiliated institution.

## Mathematical Scope

Let $\mathcal{P}_n$ and $\mathcal{P}_n^c$ denote the spaces of real and complex algebraic polynomials
of degree at most $n$ (`Polynomial.degreeLE ℝ n` and `Polynomial.degreeLE ℂ n`), and let
$$D^+ := \{z \in \mathbb{C} : \|z\| \le 1,\ \mathrm{Im}(z) \ge 0\}$$
denote the closed upper unit half-disk (`Papers.arxiv_1909_10118.closedUpperHalfUnitDisk`). For
integers $0 \le k \le n$, let $\mathcal{F}_{n,k}^c$
(`Papers.arxiv_1909_10118.restrictedUpperHalfDiskComplex n k`, with real counterpart
`Papers.arxiv_1909_10118.restrictedUpperHalfDiskReal n k`) be the set of polynomials
$P \in \mathcal{P}_n^c$ having at least $n - k$ zeros (counted with multiplicity) in $D^+$. Writing
$\|f\|_A := \sup_{z \in A} \|f(z)\|$ (`Papers.arxiv_1909_10118.supNorm`), the paper proves that there
exist absolute constants $c_1 > 0$ and $c_2 > 0$ such that for all integers $1 \le n$ and
$0 \le k \le n$,
$$c_1 \left(\frac{n}{k + 1}\right)^{1/2} \le \inf_P \frac{\|P'\|_{[-1,1]}}{\|P\|_{[-1,1]}} \le c_2 \left(\frac{n}{k + 1}\right)^{1/2},$$
where the infimum ranges over all nonzero $P \in \mathcal{F}_{n,k}^c$ having at least one zero in
$[-1, 1]$ (`Papers.arxiv_1909_10118.restrictedUpperHalfDiskRootIcc n k`).

Every theorem, corollary, lemma, remark, and cited prerequisite in the compiled preprint
(`arXiv:1909.10118v1`, Sections 1–4) is proved directly under standard Lean axioms, including:
- **Section 1 classical preliminaries**: Turán's reverse Markov inequalities on $[-1, 1]$ and on the
  closed unit disk $D$, Malik's disk inequality, Turán's sharpness families $(x^2 - 1)^m$ and
  $(x^2 - 1)^m (x + 1)$, and Komarov's upper-half-disk inequality with explicit constant
  $A = \frac{2}{3\sqrt{210 e}}$.
- **Section 3 analytic and polynomial lemmas (Lemmas 3.1–3.6)**: the Govorov–Lapenko logarithmic
  derivative sublevel estimate ($m(E_\delta) < 70 e \delta$ for $1 \le n$) proved via a shifted
  Cayley transform and disk mean-value identity; the Borwein–Erdélyi / Boole weak-$L^1$ logarithmic
  derivative superlevel estimate ($m(F_\alpha) \le 8\sqrt{2}\,k / \alpha$, strengthened to
  $8 k / \alpha$) proved via Cauchy–Goursat contour integration on lower-half-plane rectangles;
  mean-value persistence near a supremum on $[-1, 1]$; Chebyshev–Remez exterior decay and
  square-root-weighted tail bounds for incomplete polynomials; and two-sided derivative-to-variation
  bounds on $\mathcal{P}_{n-k, k}$ with explicit Bernstein-tail witnesses ($c_3 = 1/12$, $c_4 = 1$).
- **Sections 2 & 4 main theorems (Theorems 2.1, 2.2, 2.4, Corollary 2.3, and the unit-circle
  remark)**: the small-defect bound for $1 \le k \le n / 163000$, the root-anchored bound for
  $1 \le k \le n$ with explicit constant $1 / 808$, the $(2n, 2k)$ extremal polynomial construction
  for $1 \le k \le n / 2$, the full two-sided $(n / (k + 1))^{1/2}$ infimum bounds with explicit
  constants $c_1 = \frac{1}{808\sqrt{2}}$ and $c_2 = 6\sqrt{30}$, and the unit-circle family
  $(z^m - 1)^n$ demonstrating that the $\sqrt{N}$ lower bound fails if $D^+$ is replaced by the
  closed unit disk $D$.

## Section-to-Module Mapping

All declarations below live in `namespace Papers.arxiv_1909_10118`.

| Paper Section / Item (`arXiv:1909.10118v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Section 1: Notation ($\|f\|_A$, $D^+$, $\mathcal{P}_n$, $\mathcal{P}_n^c$, $\mathcal{F}_{n,k}^c$, $\mathcal{P}_{m,k}$, $V_a^b(f)$) | `Papers.arxiv_1909_10118.Defs` | `esupNorm`, `supNorm`, `closedUpperHalfUnitDisk`, `restrictedUpperHalfDiskComplex`, `restrictedUpperHalfDiskReal`, `incompleteRealPolys`, `intervalDerivVariation` |
| Section 1: `(1.1)`, `(1.2)`, Malik's inequality | `Papers.arxiv_1909_10118.Defs` | `turan_Icc_supNorm_le`, `turan_closedBall_supNorm_le`, `malik_closedBall_supNorm_le` |
| Section 1: Komarov's inequality `[K-19]` | `Papers.arxiv_1909_10118.LogDerivSublevel` | `komarov_Icc_supNorm_le`, `komarov_Icc_supNorm_le_real` |
| Section 2 & 4: Theorem 2.1 | `Papers.arxiv_1909_10118.MainTheorems` | `restrictedUpperHalfDiskRootIcc`, `restrictedUpperHalfDiskRootIcc_sInf_bounds`, `restrictedUpperHalfDiskRootIcc_sInf_bounds_explicit`, `restrictedUpperHalfDiskRootIcc_iInf_bounds` |
| Section 2 & 4: Theorem 2.2 | `Papers.arxiv_1909_10118.MainTheorems` | `supNorm_Icc_le_supNorm_derivative_of_le_div`, `supNorm_Icc_le_supNorm_derivative_real_of_le_div` |
| Section 2 & 4: Corollary 2.3 & `(4.15)` | `Papers.arxiv_1909_10118.Defs`, `Papers.arxiv_1909_10118.MainTheorems` | `half_supNorm_Icc_le_supNorm_derivative_of_eval_eq_zero`, `max_half_supNorm_Icc_le_supNorm_derivative` |
| Section 2 & 4: Theorem 2.4 & `(4.16)`–`(4.21)` | `Papers.arxiv_1909_10118.UpperBounds` | `turanEvenWitness`, `supNorm_derivative_turanEvenWitness_div_le`, `exists_mem_restrictedUpperHalfDiskReal_supNorm_derivative_le` |
| Section 2: Unit-circle remark after Theorem 2.4 | `Papers.arxiv_1909_10118.UpperBounds` | `unitCirclePowerPoly`, `supNorm_derivative_unitCirclePowerPoly_le`, `exists_even_and_roots_sphere_supNorm_derivative_le`, `not_exists_pos_const_closedBall_lower_bound` |
| Section 3: Lemma 3.1 & `(4.2)`–`(4.3)` | `Papers.arxiv_1909_10118.LogDerivSublevel` | `logDerivSublevelIcc`, `volume_logDerivSublevelIcc_lt`, `volumeReal_logDerivSublevelIcc_lt` |
| Section 3: Lemma 3.2 & `(4.4)`–`(4.5)` | `Papers.arxiv_1909_10118.BooleLogDeriv` | `logDerivSuperlevelReal`, `volume_logDerivSuperlevelReal_le`, `volumeReal_logDerivSuperlevelReal_le`, `volume_logDerivSuperlevelIcc_div_le` |
| Section 3: Lemma 3.3 & `(3.1)` | `Papers.arxiv_1909_10118.Defs` | `half_supNorm_le_norm_of_derivWithin_le`, `half_supNorm_Icc_le_norm_eval` |
| Section 3: Lemma 3.4 | `Papers.arxiv_1909_10118.IncompletePolys` | `incompleteBernsteinWitness`, `mul_intervalDerivVariation_le_supNorm_derivative`, `incompleteRealPolys_deriv_variation_bounds`, `incompleteRealPolys_deriv_sInf_bounds` |
| Section 3: Lemma 3.5 | `Papers.arxiv_1909_10118.IncompletePolys` | `abs_eval_X_pow_mul_le_rpow_mul_supNorm` |
| Section 3: Lemma 3.6 & `(3.1)`–`(3.2)` | `Papers.arxiv_1909_10118.IncompletePolys` | `abs_rpow_half_mul_eval_one_sub_X_pow_mul_lt`, `abs_rpow_half_mul_eval_one_sub_X_pow_mul_le` |
