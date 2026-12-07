# Further Results for a Subclass of Univalent Functions Related with Differential Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hesam Mahzoon and Rahim Kargar**, *"Further results for a subclass of univalent functions related with differential equation"*, `arXiv:1901.02408v2` (2019).

## Formalization Notes

All citations below refer to the compiled LaTeX source `HM-RK.tex` of **Hesam Mahzoon and Rahim Kargar**, *"Further results for a subclass of univalent functions related with differential equation"*, `arXiv:1901.02408v2` (where `amsart` numbers `theorem`, `lemma`, `corollary`, and `example` independently within each section).

---

### 1. Inclusion Claim $\Omega \subset \mathcal{U}$ Before Example 2.2 (`HM-RK.tex`, Section 2, line 136, `arXiv:1901.02408v2`)

- **Source text**: Immediately before Example 2.2, line 136 states: *"This is an open question whether $\mathcal{U}\subset \Omega$ or $\Omega\subset\mathcal{U}$? We solve this question partially. The following Example 2.2 shows that $\Omega\subset\mathcal{U}$ and $\mathcal{U}\not\subset\Omega$."*
- **Mathematical note**: Inside Example 2.2 itself, the authors verify that $\widetilde{f}_2, \widetilde{f}_3 \in \Omega$ also belong to $\mathcal{U}$ (showing $\Omega \cap \mathcal{U} \ne \emptyset$) and construct $f_1 \in \mathcal{U} \setminus \Omega$ (showing $\mathcal{U} \not\subset \Omega$). The full inclusion $\Omega \subset \mathcal{U}$ written in line 136 does not hold: taking $a = 20/21 \in (0, 1)$, the function
  \[
    f(z) = z + \frac{1}{2} z \int_0^z \frac{\zeta - a}{1 - a \zeta}\, d\zeta
    = z \left(1 - \frac{21}{40} z - \frac{41}{800} \log\left(1 - \frac{20}{21} z\right)\right)
  \]
  belongs to $\Omega$ because $f \in \mathcal{A}$ and $|z f'(z) - f(z)| = \frac{1}{2} |z|^2 \left|\frac{z - a}{1 - a z}\right| < \frac{1}{2}$ for all $|z| < 1$, whereas at $z_0 = 63/64 \in \Delta$ ($1 - a z_0 = 1/16$) one has $\left|(z_0 / f(z_0))^2 f'(z_0) - 1\right| > 1$, so $f \notin \mathcal{U}$.
- **Formalized counterexample & verified statements** (`Papers/arxiv_1901_02408/Defs.lean` & `Papers/arxiv_1901_02408/InclusionAndRadius.lean`):
  - Counterexample in $\Omega \setminus \mathcal{U}$: `Papers.arxiv_1901_02408.isPengZhong_omegaNotClassUWitness`, `Papers.arxiv_1901_02408.not_isAksentievClassU_omegaNotClassUWitness`, and `Papers.arxiv_1901_02408.not_isPengZhong_subset_isAksentievClassU`.
  - Verified statements of Example 2.2: `Papers.arxiv_1901_02408.isAksentievClassU_pengZhongExtremal_two`, `Papers.arxiv_1901_02408.isAksentievClassU_pengZhongExtremal_three`, `Papers.arxiv_1901_02408.exists_isPengZhong_and_isAksentievClassU`, and `Papers.arxiv_1901_02408.not_isAksentievClassU_subset_isPengZhong`.

---

### 2. Quotient-Rule Denominator in $z f_1'(z) - f_1(z)$ (`HM-RK.tex`, Section 2, Example 2.2, lines 162 & 166, `arXiv:1901.02408v2`)

- **Source text**: For $f_1(z) = z / (1 + z/2 + z^3/2) = 2z / (2 + z + z^3)$, lines 162 and 166 write
  \[
    z f_1'(z) - f_1(z) = -\frac{z^2 + 3 z^4}{2 + z + z^3}, \qquad
    |z_0 f_1'(z_0) - f_1(z_0)| = 1 > 1/2 \quad (z_0 = -2/3).
  \]
- **Mathematical note**: Writing $g(z) = 1 + z/2 + z^3/2 = (2 + z + z^3)/2$, differentiating $f_1(z) = z / g(z)$ yields
  \[
    z f_1'(z) - f_1(z) = -\frac{z^2 g'(z)}{g(z)^2} = -\frac{2(z^2 + 3 z^4)}{(2 + z + z^3)^2},
  \]
  whereas lines 162 and 166 omit the square on $g(z)$ in the denominator. At $z_0 = -2/3 \in \Delta$, one has $z_0^2 + 3 z_0^4 = 28/27 = 2 + z_0 + z_0^3$, so the exact value is $z_0 f_1'(z_0) - f_1(z_0) = -2 / (28/27) = -27/14$, with modulus $|z_0 f_1'(z_0) - f_1(z_0)| = 27/14 > 1/2$. The conclusions $f_1 \notin \Omega$ and $\mathcal{U} \not\subset \Omega$ of Example 2.2 therefore remain completely valid.
- **Formalized counterexample & exact identity** (`Papers/arxiv_1901_02408/InclusionAndRadius.lean`):
  - Refutation of the un-squared formula on $\Delta$: `Papers.arxiv_1901_02408.not_forall_mul_deriv_sub_classUCounterexample_eq_unsq`.
  - Exact identity, value at $-2/3$, and non-membership in $\Omega$: `Papers.arxiv_1901_02408.mul_deriv_sub_classUCounterexample`, `Papers.arxiv_1901_02408.norm_mul_deriv_sub_classUCounterexample_neg_two_thirds`, `Papers.arxiv_1901_02408.not_isPengZhong_classUCounterexample`, and `Papers.arxiv_1901_02408.not_isAksentievClassU_subset_isPengZhong`.

---

### 3. Normalization of $\varphi$ in the Integral Representation (`HM-RK.tex`, Section 3, Proof of Lemma 3.1, lines 210–214, `arXiv:1901.02408v2`)

- **Source text**: In the proof of Lemma 3.1, Eq. (3.1) cites Peng and Zhong (2017, Eq. (3.4)) as stating that $f \in \Omega$ if and only if $f(z) = z + \frac{1}{2} z \int_0^z \varphi(\zeta)\, d\zeta$ *"where $\varphi \in \mathcal{A}$ and $|\varphi(z)| \le 1$ ($z \in \Delta$)"*.
- **Mathematical note**: Membership $\varphi \in \mathcal{A}$ imposes $\varphi(0) = 0$ and $\varphi'(0) = 1$, which together with $|\varphi(z)| \le 1$ on $\Delta$ forces $\varphi(z) = z$ by the Schwarz lemma and thus restricts the formula to $\widetilde{f}_3(z) = z + \frac{1}{4} z^3$, excluding e.g. $\widetilde{f}_2(z) = z + \frac{1}{2} z^2 \in \Omega$ (for which $\varphi(\zeta) = 1$). In Peng and Zhong (2017, Eq. (3.4)), $\varphi$ ranges over all functions **analytic on $\Delta$** satisfying $|\varphi(z)| \le 1$ on $\Delta$ without the normalization $\varphi \in \mathcal{A}$. With unnormalized analytic $\varphi$, the integral characterization holds and the remainder of the proof of Lemma 3.1 ($\Omega \subseteq \mathcal{S}^*$) remains valid as stated.
- **Formalized counterexample & sharp characterization** (`Papers/arxiv_1901_02408/Defs.lean` & `Papers/arxiv_1901_02408/InclusionAndRadius.lean`):
  - Counterexample to $\varphi \in \mathcal{A}$: `Papers.arxiv_1901_02408.not_exists_isNormalizedAnalytic_integral_repr_pengZhongExtremal_two` (on $\widetilde{f}_2 \in \Omega$).
  - Sharp integral representation and Lemma 3.1: `Papers.arxiv_1901_02408.isPengZhong_iff_exists_bounded_integral_repr` and `Papers.arxiv_1901_02408.IsPengZhong.isStarlikeUnivalent`.

---

### 4. Sharpness of $|b_4| \le 19/24$ for Inverse Coefficients (`HM-RK.tex`, Section 6, Corollary 6.1, lines 511–518, `arXiv:1901.02408v2`)

- **Source text**: Corollary 6.1 states for $f \in \Omega$ with inverse $f^{-1}(w) = w + \sum_{n=2}^\infty b_n w^n$: *"Then we have the following sharp inequalities $|b_i| \le \frac{1}{2}$ ($i = 2, 3$) and $|b_4| \le 19/24$."*
- **Mathematical note**: All three upper bounds $|b_2| \le 1/2$, $|b_3| \le 1/2$, and $|b_4| \le 19/24$ hold for every $f \in \Omega$, and $1/2$ is sharp for $b_2$ and $b_3$ (attained by $\widetilde{f}_2$). However, $19/24$ is not attained or approached on $\Omega$: applying the Schur–Carlson inequality to $\psi(z) = 2(f(z)/z)'$ shows that every $f \in \Omega$ satisfies $|b_4| \le 5/8 < 19/24$, and $5/8$ is the exact sharp upper bound on $\Omega$ (attained by $\widetilde{f}_2(z) = z + \frac{1}{2} z^2$).
- **Formalized counterexample & sharp bound** (`Papers/arxiv_1901_02408/FeketeSzegoAndToeplitz.lean`):
  - Non-attainability of $19/24$ on $\Omega$: `Papers.arxiv_1901_02408.not_exists_isPengZhong_norm_invFunOn_taylorCoeffZero_four_eq`.
  - Stated bound and exact sharp bound $5/8$: `Papers.arxiv_1901_02408.IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_nineteen_div_twenty_four`, `Papers.arxiv_1901_02408.IsPengZhong.norm_invFunOn_taylorCoeffZero_four_le_five_eighths`, and `Papers.arxiv_1901_02408.norm_invFunOn_taylorCoeffZero_pengZhongExtremal_two`.

---

### 5. Sharpness Claims for Symmetric Toeplitz Determinants (`HM-RK.tex`, Section 6, Theorem 6.3, lines 551–602, `arXiv:1901.02408v2`)

- **Source text**: Theorem 6.3 states for $f \in \Omega$: (1) $|T_2(n)| \le \frac{1}{4(n-1)^2} + \frac{1}{4n^2}$ ($n \ge 2$), (2) $|T_3(1)| \le \frac{13}{8}$, and (3) $|T_3(2)| \le \frac{329}{549}$, followed at line 559 by *"All the inequalities are sharp."* (In addition, the proof of (3) at lines 591, 595, and 599 writes $\frac{1}{3} p_1^3$ in place of $\frac{1}{4} p_1^3$ in $3 a_4$, $\frac{1}{8}(p_2 - \frac{1}{2} p_1^2)^2$ in place of $\frac{1}{32}(p_2 - \frac{1}{2} p_1^2)^2$ for $2 a_3^2$, and $\frac{329}{366}$ in place of $\frac{17}{18}$ for $\frac{4}{16} + \frac{4}{8} + \frac{4}{48} + \frac{16}{144}$.)
- **Mathematical note**: All three stated upper bounds (1), (2), and (3) hold as valid upper bounds on $\Omega$, because the exact sharp maxima on $\Omega$ are strictly smaller in each case:
  1. By Parseval's inequality on $z f'(z) - f(z)$, $(n - 1)^2 |a_n|^2 + n^2 |a_{n+1}|^2 \le 1/4$ for all $n \ge 2$, yielding $|T_2(n)| \le \frac{1}{4(n-1)^2} < \frac{1}{4(n-1)^2} + \frac{1}{4n^2}$, with equality $|T_2(n)| = \frac{1}{4(n-1)^2}$ attained by $\widetilde{f}_n \in \Omega$.
  2. Using $|a_3| \le (1 - 4|a_2|^2)/4$, every $f \in \Omega$ satisfies $|T_3(1)| \le \frac{3}{2} < \frac{13}{8}$, with equality $|T_3(1)| = \frac{3}{2}$ attained by $z \mapsto z + \frac{i}{2} z^2 \in \Omega$.
  3. Using $|a_3| \le (1 - 4|a_2|^2)/4$ and $|a_4| \le (1 - 4|a_2|^2)/6$, every $f \in \Omega$ satisfies $|T_3(2)| \le \frac{1}{8} < \frac{329}{549}$, with equality $|T_3(2)| = \frac{1}{8}$ attained by $\widetilde{f}_2 \in \Omega$.
- **Formalized disproofs of sharpness & sharp amended bounds** (`Papers/arxiv_1901_02408/FeketeSzegoAndToeplitz.lean`):
  - Non-attainability of the three stated constants: `Papers.arxiv_1901_02408.not_exists_isPengZhong_norm_taylorSymmToeplitzDet_two_eq_paper`, `Papers.arxiv_1901_02408.not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_one_eq_paper`, and `Papers.arxiv_1901_02408.not_exists_isPengZhong_norm_taylorSymmToeplitzDet_three_two_eq_paper`.
  - Stated bounds: `Papers.arxiv_1901_02408.IsPengZhong.norm_taylorSymmToeplitzDet_two_le_paper`, `Papers.arxiv_1901_02408.IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_paper`, and `Papers.arxiv_1901_02408.IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_paper`.
  - Exact sharp bounds and extremal witnesses: `Papers.arxiv_1901_02408.IsPengZhong.norm_taylorSymmToeplitzDet_two_le_sharp`, `Papers.arxiv_1901_02408.norm_taylorSymmToeplitzDet_two_pengZhongExtremal`, `Papers.arxiv_1901_02408.IsPengZhong.norm_taylorSymmToeplitzDet_three_one_le_sharp`, `Papers.arxiv_1901_02408.isPengZhong_and_norm_taylorSymmToeplitzDet_three_one_quadMonomial`, `Papers.arxiv_1901_02408.IsPengZhong.norm_taylorSymmToeplitzDet_three_two_le_sharp`, and `Papers.arxiv_1901_02408.norm_taylorSymmToeplitzDet_three_two_pengZhongExtremal_two`.

## Source & Attribution

- **Title**: *Further results for a subclass of univalent functions related with differential equation*
- **Authors**: Hesam Mahzoon and Rahim Kargar
- **Copyright**: Copyright © 2019 Hesam Mahzoon and Rahim Kargar (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1901.02408 (`arXiv:1901.02408v2`, `HM-RK.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1901_02408/` and `README.md` constitute an AI-generated formalization adapted from `arXiv:1901.02408v2`, translating the paper's definitions, examples, lemmas, theorems, corollaries, and proofs into Lean 4 and supplying verified refinements where sharpness or intermediate formulas differ (documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, example, lemma, theorem, and corollary in Sections 1–6 of `arXiv:1901.02408v2` (`HM-RK.tex`) is formalized on genuine complex-analytic functions `ℂ → ℂ` over the open unit disc `Metric.ball (0 : ℂ) 1` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or conditional hypotheses:

- **Geometric function theory prerequisites** (`PaperLib.Analysis.UnivalentFunctions` and `PaperLib.Analysis.SchlichtSubclasses`): normalized analytic class $\mathcal{A}$ (`Complex.IsNormalizedAnalytic`), schlicht class $\mathcal{S}$ (`Complex.IsSchlicht`), geometric and analytic starlike class $\mathcal{S}^*$ (`Complex.IsStarlikeUnivalent`, `Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos`), convex class $\mathcal{K}$ (`Complex.IsConvexAnalytic`, `Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball`), close-to-convex class (`Complex.IsCloseToConvexAnalytic`, `Complex.IsCloseToConvexAnalytic.isSchlicht`), Aksentiev–Ozaki–Nunokawa class $\mathcal{U}$ (`Complex.IsAksentievClassU`, `Complex.IsAksentievClassU.isSchlicht`), Lindelöf subordination (`Complex.IsSubordinate`), Rogosinski's convex subordination coefficient bound (`Complex.IsSubordinate.rogosinski_norm_taylorCoeffZero_le`), Keogh–Merkes Fekete–Szegő bound on $\mathcal{P}$ (`Complex.IsNormalizedCaratheodory.norm_feketeSzego_le`), holomorphic $k$-th root transforms (`Complex.rootTransformDisc`), inverse Taylor coefficients (`Complex.IsNormalizedAnalytic.localInverse_taylorCoeffZero_four`), and symmetric Toeplitz matrices and determinants (`Matrix.symmToeplitzSubmatrix`, `Complex.taylorSymmToeplitzDet`).
- **The Peng–Zhong class $\Omega$**: normalized analytic functions $f \in \mathcal{A}$ satisfying $|z f'(z) - f(z)| < 1/2$ for all $|z| < 1$ (`Papers.arxiv_1901_02408.IsPengZhong`), together with its extremal family $\widetilde{f}_n(z) = z + \frac{1}{2(n - 1)} z^n$ (`Papers.arxiv_1901_02408.pengZhongExtremal`), inclusion analysis relative to $\mathcal{U}$, convexity radius $1/2$, starlikeness, close-to-convexity, derivative and power-series membership criteria, sharp Taylor coefficient bounds, sharp $k$-th root and classical Fekete–Szegő bounds, inverse coefficient bounds, and symmetric Toeplitz determinant bounds.

Five mathematical discrepancies in `arXiv:1901.02408v2` (the prose claim $\Omega \subset \mathcal{U}$ before Example 2.2, the denominator exponent in $z f_1'(z) - f_1(z)$ in Example 2.2, the normalization of $\varphi$ in the integral representation inside the proof of Lemma 3.1, the sharpness of $19/24$ for $|b_4|$ in Corollary 6.1, and the sharpness claims for $|T_2(n)|$, $|T_3(1)|$, and $|T_3(2)|$ in Theorem 6.3) are documented in `## Formalization Notes` alongside compiling counterexamples and exact sharp formulas and bounds.

## Section-to-Module Mapping

| Source section (`HM-RK.tex`, `arXiv:1901.02408v2`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Introduction) & concrete test functions | `Papers.arxiv_1901_02408.Defs` | `Papers.arxiv_1901_02408.IsPengZhong` ($\Omega$), derivative/difference-quotient bounds, Noshiro–Warschawski and schlicht membership, bounded analytic integral representation (`Papers.arxiv_1901_02408.isPengZhong_iff_exists_bounded_integral_repr`), $\widetilde{f}_n$ (`Papers.arxiv_1901_02408.pengZhongExtremal`), $f_1$ (`Papers.arxiv_1901_02408.classUCounterexample`), $\widehat{f}_\lambda$ (`Papers.arxiv_1901_02408.quadMonomial`), $f_{\gamma,\beta}$ (`Papers.arxiv_1901_02408.quadCubicPoly`), $\ell$ (`Papers.arxiv_1901_02408.ellPoly`), and $\phi_1$ (`Papers.arxiv_1901_02408.phiOnePoly`). |
| Section 2 & Section 3 | `Papers.arxiv_1901_02408.InclusionAndRadius` | Example 2.1 ($\widetilde{f}_n \in \Omega \cap \mathcal{S}$), Example 2.2 ($\widetilde{f}_2, \widetilde{f}_3 \in \Omega \cap \mathcal{U}$, $f_1 \in \mathcal{U} \setminus \Omega$, $\mathcal{U} \not\subseteq \Omega$, plus $\Omega \not\subseteq \mathcal{U}$ via `Papers.arxiv_1901_02408.omegaNotClassUWitness`), Peng–Zhong convexity radius $1/2$ and Example 3.1 sharpness (`Papers.arxiv_1901_02408.extremalConvexityRadius`), Lemma 3.1 (`Papers.arxiv_1901_02408.IsPengZhong.isStarlikeUnivalent`), and Lemma 3.2 (`Papers.arxiv_1901_02408.IsPengZhong.isCloseToConvexAnalytic`). |
| Section 4 & Section 5 | `Papers.arxiv_1901_02408.ConditionsAndCoefficients` | Lemma 4.1 (`Papers.arxiv_1901_02408.isPengZhong_of_norm_deriv_div_lt_half` and sharpness of $1/2$), Example 4.1 (`Papers.arxiv_1901_02408.isPengZhong_quadCubicPoly`, `Papers.arxiv_1901_02408.isPengZhong_ellPoly`), Example 4.2 (`Papers.arxiv_1901_02408.isPengZhong_add_mul_pow_of_lt`), Lemma 4.2 (`Papers.arxiv_1901_02408.isPengZhong_iff_isSubordinate_moebiusDiscSubord`), Theorem 5.1 (`Papers.arxiv_1901_02408.isPengZhong_mul_of_tsum_mul_norm_lt_half`, `Papers.arxiv_1901_02408.isPengZhong_mul_phiOnePoly`), Lemma 5.1 (Rogosinski's bound), and Theorem 5.2 (`Papers.arxiv_1901_02408.IsPengZhong.norm_taylorCoeffZero_le` and sharpness). |
| Section 6 | `Papers.arxiv_1901_02408.FeketeSzegoAndToeplitz` | Lemma 6.1 (Keogh–Merkes bound), Theorem 6.1 (`Papers.arxiv_1901_02408.IsPengZhong.norm_rootTransformDisc_feketeSzego_le` and sharpness), Theorem 6.2 (`Papers.arxiv_1901_02408.IsPengZhong.norm_feketeSzego_le` and sharpness), Corollary 6.1 (inverse bounds $|b_2|, |b_3| \le 1/2$, $|b_4| \le 19/24$, and exact sharp bound $|b_4| \le 5/8$), and Theorem 6.3 (stated and exact sharp symmetric Toeplitz bounds for $|T_2(n)|$, $|T_3(1)|$, and $|T_3(2)|$). |
