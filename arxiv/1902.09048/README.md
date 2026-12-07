# Diophantine Tuples over $\mathbb{Z}_p$ (`arXiv:1902.09048`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
`main.tex` (*Diophantine Tuples over $\mathbb{Z}_p$* by Nitya Mani
and Simon Rubinstein-Salzedo, `arXiv:1902.09048` / `arXiv:1902.09048v1`), together with the
amended statements and machine-checked counterexamples proved in `namespace Papers.arxiv_1902_09048`
under standard Lean axioms.

---

### 1. §3 Lemma 3.5, §3 Lemma 3.7, §3 Theorem 3.1, and §7 Theorem 7.1 (`main.tex` lines 245–261, 319–396, 398–425, 737–754)

- **Source statements (`arXiv:1902.09048v1`)**:
  1. In Lemma 3.5 (`main.tex` lines 319–338), for an odd prime $p$,
     $v_p(r) = \alpha > 0$, and even $\beta > \alpha$, the measure of
     $B_\beta = \{(a, b) \in \mathrm{Dioph}_2^r(\mathbb{Z}_p) : v_p(ab + r) = \beta\}$ is stated as
     $$\mu(B_\beta) = \frac{(p - 1)(p^{\alpha + 1} - 1)}{2 p^{\beta + 2}}.$$
  2. In Lemma 3.7 (`main.tex` lines 364–365) and Theorem 3.1
     (`main.tex` lines 254–259), the expressions for $(s/p) = 1$ and
     $(s/p) = -1$ when $\alpha > 0$ is even are transposed relative to the proof of Lemma 3.7
     (`main.tex` lines 378–395) and Theorem 7.1 (`main.tex` lines 746–752).
  3. Theorems 3.1 (`main.tex` lines 252–259, 400–425) and 7.1 (`main.tex` lines 744–752) sum
     Lemma 3.5 over $\beta > \alpha$ (along with secondary partial-sum algebra steps in lines
     413–415).
- **Mathematical note**:
  In the proof of Lemma 3.5 (`main.tex` lines 328–330), writing $a = p^{e_a} a'$ and
  $b = p^{e_b} b'$ with $e_a + e_b = \alpha$, the congruence $ab \equiv p^\alpha(p^{\beta-\alpha}q^2 - s) \pmod{p^{\beta+1}}$
  constrains $b' \pmod{p^{\beta + 1 - \alpha}}$, which determines $b = p^{e_b} b'$ modulo
  $p^{\beta + 1 - \alpha + e_b} = p^{\beta + 1 - e_a}$. Lifting $b$ to $\mathbb{Z}/p^{\beta+1}\mathbb{Z}$
  therefore gives $p^{e_a}$ lifts rather than $p^\alpha$, so each of the $\alpha + 1$ summands
  $e_a \in \{0, \ldots, \alpha\}$ contributes $(p - 1)^2 / (2 p^{\beta + 2})$ and
  $$\mu(B_\beta) = \frac{(\alpha + 1)(p - 1)^2}{2 p^{\beta + 2}}.$$
  Summing the strata over all $k \ge 0$ ($\beta = 2k$) for $r = s \pi^\alpha$ ($s \in \mathcal{O}_K^\times$,
  $q = |\kappa_K|$ odd) yields clean closed forms:
  - $\alpha$ odd:
    $$\mathrm{dioph}_2^r(\mathcal{O}_K) = \frac{q^2 + 1}{2(q + 1)^2}\left(1 - \frac{1}{q^{\alpha + 1}}\right),$$
  - $\alpha$ even, $\chi(s) = 1$ (including $\alpha = 0$, where this simplifies to $\frac{1}{2} + \frac{1}{q(q+1)}$):
    $$\mathrm{dioph}_2^r(\mathcal{O}_K) = \frac{q^2 + 1}{2(q + 1)^2} + \frac{q^2 + q + 1}{(q + 1)^2 q^{\alpha + 1}},$$
  - $\alpha$ even, $\chi(s) = -1$ (including $\alpha = 0$, where this simplifies to $\frac{1}{2} - \frac{1}{q+1}$):
    $$\mathrm{dioph}_2^r(\mathcal{O}_K) = \frac{q^2 + 1}{2(q + 1)^2} - \frac{1}{(q + 1)^2 q^\alpha},$$
  - and at $r = 0$: $\mathrm{dioph}_2^0(\mathcal{O}_K) = \frac{q^2 + 1}{2(q + 1)^2}$.
- **Lean declarations (`PairsAndTriadic.lean`, `OddPairs.lean`)**:
  - Amended statements: `localRingProdMeasure_pairValStratum`, `localRingProdMeasure_pairValStratum_of_gt`,
    `localRingProdMeasure_pairValStratum_of_eq_one`, `localRingProdMeasure_pairValStratum_of_eq_neg_one`,
    `localRingProdMeasure_pairGenValStratum_of_odd`, `localRingProdMeasure_pairGenValStratum_eq`,
    `padicProdMeasure_pairValStratum_of_gt`, `padicProdMeasure_pairGenValStratum_of_odd`,
    `padicProdMeasure_pairGenValStratum_eq`, `diophLocalRing_two_eq`, `diophPadic_two_eq`,
    `diophLocalRing_two_zero`, `diophPadic_two_zero`.
  - Compiling counterexamples over $\mathbb{Z}_3$ and $\mathcal{O}_{\mathbb{Q}_3}$:
    - `padicProdMeasure_pairValStratum_three_three_one_ne_printed` ($p = 3, r = 3, \alpha = 1, \beta = 2$:
      $\mu(B_2) = 4/81 \ne 8/81$),
    - `padicProdMeasure_pairGenValStratum_three_alpha_ne_printed` ($p = 3, r = 9, \alpha = 2, s = 1$:
      $\mu(B_2) = 1/9 \ne 2/27$; and $p = 3, r = 18, \alpha = 2, s = 2$: $\mu(B_2) = 2/27 \ne 1/9$),
    - `diophPadic_two_three_three_ne_printed` ($p = 3, r = 3, \alpha = 1$:
      $\mathrm{dioph}_2^3(\mathbb{Z}_3) = 5/18 \ne 1/3$),
    - `diophPadic_two_three_nine_ne_printed` ($p = 3, r = 9, \alpha = 2, s = 1, (s/3) = 1$:
      $\mathrm{dioph}_2^9(\mathbb{Z}_3) = 37/108$, whereas the unamended Theorem 3.1 expression
      evaluates to $109/324$ and the unamended Theorem 7.1 expression evaluates to $121/324$),
    - `diophPadic_two_three_eighteen_ne_printed` ($p = 3, r = 18 = 2 \cdot 3^2, \alpha = 2, s = 2, (s/3) = -1$:
      $\mathrm{dioph}_2^{18}(\mathbb{Z}_3) = 11/36$, whereas the unamended Theorem 3.1 expression
      evaluates to $121/324$ and the unamended Theorem 7.1 expression evaluates to $109/324$),
    - `diophLocalRing_two_padicThree_ne_printed` ($\mathcal{O}_{\mathbb{Q}_3}$ at $r = 3, 9, 18$:
      $\mathrm{dioph}_2^3(\mathcal{O}_{\mathbb{Q}_3}) = 5/18 \ne 1/3$,
      $\mathrm{dioph}_2^9(\mathcal{O}_{\mathbb{Q}_3}) = 37/108 \ne 121/324$, and
      $\mathrm{dioph}_2^{18}(\mathcal{O}_{\mathbb{Q}_3}) = 11/36 \ne 109/324$).

---

### 2. §4 Theorem 4.1 and §7 Theorem 7.2 (`main.tex` lines 431–484, 762–765)

- **Source statements (`arXiv:1902.09048v1`)**:
  For $r \in \mathbb{Z}_3$ with $(r/3) = 1$ (Theorem 4.1) and for $r \in \mathcal{O}_K$
  with $\chi(r) = 1$ in a finite totally ramified extension $K/\mathbb{Q}_3$ (Theorem 7.2), the
  measure for $m \ge 2$ is stated as
  $$\mathrm{dioph}_m^r = \frac{m^2 + 71m + 36}{36 \cdot 3^m}.$$
- **Mathematical note**:
  In Case 3a (`main.tex` lines 464–475), for a fixed unordered pair $\{i, j\}$ of coordinates that
  are $\{1, 2\} \pmod 3$ (two ordered residue assignments $(1, 2)$ and $(2, 1)$), the probability in
  $\mathbb{Z}_3^2$ that $a_i a_j + r \in \square(\mathbb{Z}_3)$ with $v_3(a_i a_j + r) = 2k \ge 2$
  is indeed $\sum_{k=1}^\infty 2 / 3^{2k+2} = 1/36$ (which already accounts for both residue
  orderings $(a_i, a_j) \equiv (1, 2)$ and $(2, 1) \pmod 3$). Multiplying by $(1/3)^{m-2}$ for the
  remaining $m - 2$ coordinates divisible by $3$ and summing over the $\binom{m}{2} = m(m-1)/2$
  unordered index pairs $\{i, j\}$ gives
  $$\binom{m}{2} \cdot \frac{1}{36} \cdot \frac{1}{3^{m-2}} = \frac{m(m - 1)}{8 \cdot 3^m}$$
  (whereas line 475 wrote $\frac{m(m-1)}{36 \cdot 3^m}$, dropping a factor of $3^2 / 2 = 9/2$).
  Adding Case 1 ($1/3^m$) and Case 2 ($2m/3^m$) yields
  $$\mathrm{dioph}_m^r(\mathcal{O}_K) = \frac{1}{3^m} + \frac{2m}{3^m} + \frac{m(m - 1)}{8 \cdot 3^m}
    = \frac{m^2 + 15m + 8}{8 \cdot 3^m},$$
  which at $m = 2$ agrees with Lemma 3.4 ($\frac{4 + 30 + 8}{8 \cdot 9} = \frac{7}{12} = \frac{1}{2} + \frac{1}{3 \cdot 4}$).
- **Lean declarations (`Triadic.lean`)**:
  - Amended statements: `diophLocalRing_of_natCard_eq_three`,
    `diophPadic_three_of_quadraticChar_eq_one`, `diophLocalRing_totallyRamified_padicThree`,
    `diophLocalRing_triadicSqrtThree_one`.
  - Compiling counterexamples at $m = 2, r = 1$:
    `diophPadic_two_three_one_ne_printed` ($\mathrm{dioph}_2^1(\mathbb{Z}_3) = 7/12 \ne 91/162$)
    and `diophLocalRing_triadicSqrtThree_two_one_ne_printed`
    ($\mathrm{dioph}_2^1(\mathcal{O}_{\mathbb{Q}_3(\sqrt{3})}) = 7/12 \ne 91/162$).

---

### 3. §5 Lemma 5.7, §5 Lemma 5.8, and §5 Theorem 5.3 (`main.tex` lines 505–508, 545–653)

- **Source statements (`arXiv:1902.09048v1`)**:
  For an odd prime $p$ and $p \nmid r$:
  1. Lemma 5.7 (`main.tex` lines 548–549) states
     $$\#\{(a, b, c) \in \mathrm{Dioph}_3^r(\mathbb{F}_p) : (ab+r)(bc+r)(ac+r) = 0,\, abc \ne 0\}
       = \frac{3p^2 + 3p + 4}{4} - \frac{3p + 3}{4}\left(\frac{r}{p}\right) + \frac{13}{4}\left(\frac{-r}{p}\right).$$
  2. Lemma 5.8 (`main.tex` line 612) states
     $$\widetilde{\mathrm{dioph}}_3^r(\mathbb{F}_p)
       = \frac{1}{8} - \frac{6 + 3(r/p)}{8p} + \frac{15 + 12(r/p)}{8p^2}
         - \frac{16 + 13(r/p) + 2(-r/p)}{8p^3}.$$
  3. Theorem 5.3 (`main.tex` line 507) combines Lemmas 5.5–5.8 into
     $$\mathrm{dioph}_3^r(\mathbb{F}_p)
       = \frac{1}{8} + \frac{6 + 3(r/p)}{8p} + \frac{21 + 6(r/p)}{8p^2}
         + \frac{24(-r/p) - 10 - 21(r/p)}{8p^3}.$$
- **Mathematical note**:
  Three lower-order boundary terms in the finite-field character-sum subcounts alter the $p^1$ and
  $p^0$ terms of Lemma 5.7, the $p^{-3}$ numerator of Lemma 5.8, and consequently the $p^{-2}$ and
  $p^{-3}$ coefficients of Theorem 5.3 (while leaving the leading $1/8$ and subleading
  $(6 + 3(r/p))/(8p)$ terms unchanged):
  - In Lemma 5.7 Case (2) (`main.tex` line 565), $f(X) = X^2 + r$ vanishes at two roots $X \in \mathbb{F}_p^\times$
    when $(-r/p) = 1$, so subtracting the zero-value contributions subtracts $\frac{1}{2}(1 + (-r/p))$
    rather than adding it; and in Case (3) (`main.tex` lines 579–590), when $(r/p) = 1$ the square
    value $t^2 = r$ (corresponding to $c = 0$) must be excluded from the sum over
    $t^2 \in \square(\mathbb{F}_p^\times)$, and $b^2(1 - r^{-1} t^2) + r = 0$ has $1 + (-(1 - r^{-1}t^2)r / p)$
    solutions in $b$ rather than $1 - (-r/p)$. The exact count for Lemma 5.7 is
    $$\frac{3p^2 - 6p + 7}{4} - \frac{3p - 3}{2}\left(\frac{r}{p}\right) + \left(\frac{-r}{p}\right).$$
  - In Lemma 5.8 (`main.tex` line 630), the equation $(\alpha - r)(\beta - r)\gamma^2 + r = 0$ has
    $1 + (-r(\alpha - r)(\beta - r)/p)$ roots $\gamma \in \mathbb{F}_p^\times$ rather than $1$
    (changing only the $p^{-3}$ numerator while preserving the $p^{-2}$ numerator $15 + 12(r/p)$),
    giving
    $$\widetilde{\mathrm{dioph}}_3^r(\mathbb{F}_p)
      = \frac{1}{8} - \frac{6 + 3(r/p)}{8p} + \frac{15 + 12(r/p)}{8p^2}
        - \frac{18 + 13(r/p) + 4(-r/p)}{8p^3}.$$
  - Combining Lemmas 5.5–5.8 gives the exact Theorem 5.3 identity over any odd-characteristic
    finite field $F$ ($q = |F|$, $r \ne 0$):
    $$\mathrm{dioph}_3^r(F)
      = \frac{1}{8} + \frac{6 + 3\chi(r)}{8q} + \frac{3}{8q^2} + \frac{4\chi(-r) - 6 - 3\chi(r)}{8q^3}.$$
- **Lean declarations (`Triples.lean`)**:
  - Amended statements: `four_mul_natCard_drTriple_pairZero_eq`, `real_natCard_drTriple_zmod_pairZero_eq`,
    `eight_mul_natCard_primDiophTupleSet_three_eq`, `primDiophFin_three_eq`, `primDiophFin_zmod_three_eq`,
    `eight_mul_natCard_diophTupleSet_three_eq`, `diophFin_three_eq`, `diophFin_zmod_three_eq`.
  - Compiling counterexamples on $\mathbb{Z}/3\mathbb{Z}$:
    - `real_natCard_drTriple_zmod_three_one_pairZero_ne_printed` ($p = 3, r = 1$: true count $0$ vs. $15/4$),
    - `diophFin_zmod_three_one_ne_printed` ($p = 3, r = 1$: $\mathrm{dioph}_3^1(\mathbb{Z}/3\mathbb{Z}) = 13/27 \ne 67/108$),
    - `primDiophFin_zmod_three_two_ne_printed` ($p = 3, r = 2$: $\widetilde{\mathrm{dioph}}_3^2(\mathbb{Z}/3\mathbb{Z}) = 0 \ne 1/54$),
    - `real_natCard_drTriple_zmod_three_two_pairZero_ne_printed` ($p = 3, r = 2$: true count $8$ vs. $65/4$),
    - `diophFin_zmod_three_two_ne_printed` ($p = 3, r = 2$: $\mathrm{dioph}_3^2(\mathbb{Z}/3\mathbb{Z}) = 8/27 \ne 67/108$).

---

### 4. Nonzero-$r$ Requirement in Asymptotic Theorems (§5 Theorem 5.2, §6 Theorem 6.1, §6 Propositions 6.2–6.3, and §7 Theorems 7.3–7.4; `main.tex` lines 497–500, 673–689, 769–778)

- **Source statements (`arXiv:1902.09048v1`)**:
  Theorem 5.2, Theorem 6.1, line 675, Propositions 6.2–6.3,
  and Theorems 7.3–7.4 quantify over arbitrary fixed
  $r \in \mathbb{Z}$ without excluding $r = 0$, while their proofs invoke Theorem 5.3 /
  Dujella–Kazalicki / elliptic-curve $2$-descent under $p \nmid r$ (which holds for all
  sufficiently large primes $p$ if and only if $r \ne 0$).
- **Mathematical note**:
  When $r = 0$ and $m \ge 3$, every $m$-tuple whose entries all lie in $\square(\mathbb{F}_q^\times)$
  or all lie in $\mathbb{F}_q^\times \setminus \square(\mathbb{F}_q^\times)$ belongs to
  $\widetilde{\mathrm{Dioph}}_m^0(\mathbb{F}_q)$, giving
  $$\mathrm{dioph}_m^0 \ge 2\left(\frac{q - 1}{2q}\right)^m \xrightarrow{q \to \infty} 2^{1 - m} > 2^{-\binom{m}{2}}$$
  (for instance $1/4 \ne 1/8$ at $m = 3$, and $1/8 \ne 1/64$ at $m = 4$). Adding the hypothesis
  $r \ne 0$ makes $p \nmid r$ hold for all $p > |r|$, and every asymptotic statement holds as
  claimed.
- **Lean declarations (`Reduction.lean`, `Triples.lean`, `HigherTuples.lean`, `EllipticFour.lean`)**:
  - Amended statements ($r \ne 0$): `isBigO_diophPadic_three_sub_one_div_eight`,
    `isBigO_diophLocalRing_three_sub_one_div_eight`, `isBigO_diophFin_zmod_sub_inv_two_pow_choose`,
    `isBigO_diophPadic_sub_inv_two_pow_choose`, `isBigO_diophLocalRing_sub_inv_two_pow_choose`,
    `isBigO_diophFin_zmod_four_sub_inv_sixty_four`, `isBigO_diophPadic_four_sub_inv_sixty_four`.
  - Compiling counterexamples at $r = 0$:
    `not_isBigO_diophPadic_three_zero_sub_one_div_eight`,
    `not_isBigO_diophLocalRing_three_zero_sub_one_div_eight`,
    `not_isBigO_diophLocalRing_nthPrime_three_zero`,
    `not_isBigO_diophFin_zmod_zero_sub_inv_two_pow_choose`,
    `not_isBigO_diophPadic_zero_sub_inv_two_pow_choose`,
    `not_isBigO_diophPadic_four_zero_sub_inv_sixty_four`,
    `not_isBigO_diophLocalRing_zero_sub_inv_two_pow_choose`,
    `not_isBigO_diophLocalRing_nthPrime_zero`.

---

### 5. §6 Elliptic-Curve $2$-Descent Coset and Fiber Upper Bound (`main.tex` lines 696–706, Equations (6.1)–(6.2))

- **Source statements (`arXiv:1902.09048v1`)**:
  In the proof of Proposition 6.3 (`main.tex` lines 702–706), for a fixed triple
  $(a_0, b_0, c_0) \in S_0$ of distinct elements in $\mathrm{Dioph}_3^r(\mathbb{F}_p)$:
  1. Line 702 states that $d \in \mathbb{F}_p$ satisfies $(a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(\mathbb{F}_p)$
     (printed with a minor typo $\mathrm{Dioph}_3^r(\mathbb{F}_p)$) iff $d$ is the $X$-coordinate
     of an affine point $(X, Y) \in 2E(\mathbb{F}_p)$ on $E : Y^2 = (a_0 X + r)(b_0 X + r)(c_0 X + r)$
     (Equation (6.1), citing Knapp, Theorem 4.2).
  2. Equation (6.2) (`main.tex` line 705) states the fiber bounds
     $$\frac{1}{8}p - \frac{\sqrt{p}}{4} - 1 \le \#\{d \in \mathbb{F}_p : (a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(\mathbb{F}_p)\}
       \le \frac{1}{8}p + \frac{\sqrt{p}}{4}.$$
- **Mathematical note**:
  1. Scaling $X' = a_0 b_0 c_0 X$ and $Y' = a_0 b_0 c_0 Y$ puts $E$ into monic Weierstrass form
     $E' : (Y')^2 = (X' + r b_0 c_0)(X' + r a_0 c_0)(X' + r a_0 b_0)$ (`diophEllipticCurve` when
     $a_0 b_0 c_0 r \ne 0$). By Knapp's $2$-descent theorem (`WeierstrassCurve.Affine.ker_μ_eq`),
     $(X', Y') \in 2E'(\mathbb{F}_p)$ iff $X' + r b_0 c_0 = b_0 c_0 (a_0 d + r)$,
     $X' + r a_0 c_0 = a_0 c_0 (b_0 d + r)$, and $X' + r a_0 b_0 = a_0 b_0 (c_0 d + r)$ are
     squares, whereas $(a_0, b_0, c_0, d) \in \mathrm{Dioph}_4^r(\mathbb{F}_p)$ requires
     $a_0 d + r, b_0 d + r, c_0 d + r$ themselves to be squares. Thus $(X', Y')$ lies not in the
     kernel $2E'(\mathbb{F}_p) = \ker \mu$ (unless $a_0, b_0, c_0$ lie in the same square class),
     but in the shifted coset $\mu^{-1}(\mathrm{diophTargetClass})$ corresponding to
     $([b_0 c_0], [a_0 c_0], [a_0 b_0])$. Because $(b_0 c_0)(a_0 c_0)(a_0 b_0) = (a_0 b_0 c_0)^2$
     has trivial norm class and $[E'(\mathbb{F}_p) : 2E'(\mathbb{F}_p)] = |E'(\mathbb{F}_p)[2]| = 4 = |\ker(\mathrm{normM})|$,
     $\mu$ surjects onto $\ker(\mathrm{normM})$ (`diophEllipticCurve_range_μ_eq_ker_normM`), so
     this coset is always nonempty of exact cardinality $|2E'(\mathbb{F}_p)| = |E'(\mathbb{F}_p)|/4$.
  2. Including the $+1$ in Hasse's bound $|E'(\mathbb{F}_p)| \le p + 1 + 2\sqrt{p}$ and at most
     three roots $d \in \{-r/a_0, -r/b_0, -r/c_0\}$ where $(a_0 d + r)(b_0 d + r)(c_0 d + r) = 0$
     adds an $O(1)$ constant (`+ 25/8`) to the upper bound of Equation (6.2), leaving the resulting
     $1/64 + O(p^{-1/2})$ asymptotics of Propositions 6.2 and 6.3 completely intact.
- **Lean declarations (`EllipticFour.lean`)**:
  - Amended statements: `diophEllipticCurve_range_μ_eq_ker_normM`,
    `isDrTuple_four_of_fin_snoc_and_μ_eq`, `exists_some_μ_eq_diophTargetClass_of_isDrTuple`,
    `card_drTuple_four_fiber_bounds`, `abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic`,
    `isBigO_diophFin_zmod_four_sub_inv_sixty_four`, `isBigO_diophPadic_four_sub_inv_sixty_four`.
  - Compiling counterexamples:
    - `zmod_eleven_one_two_four_zero_mem_drTuple_and_not_two_smul` (over $\mathbb{Z}/11\mathbb{Z}$
      at $(a_0, b_0, c_0) = (1, 2, 4), r = 1, d = 0$: $(1, 2, 4, 0) \in \mathrm{Dioph}_4^1(\mathbb{Z}/11\mathbb{Z})$,
      yet $(0, \pm 8) \notin 2E(\mathbb{Z}/11\mathbb{Z})$ since $b_0 c_0 = 8 \notin \square(\mathbb{Z}/11\mathbb{Z})$),
    - `zmod_thirteen_one_three_eight_card_gt_printed_upper` (over $\mathbb{Z}/13\mathbb{Z}$ at
      $(a_0, b_0, c_0) = (1, 3, 8), r = 1$: $\#\{d : (1, 3, 8, d) \in \mathrm{Dioph}_4^1(\mathbb{Z}/13\mathbb{Z})\} \ge 3 > \frac{13}{8} + \frac{\sqrt{13}}{4}$).

## Source & Attribution

- **Title**: *Diophantine Tuples over $\mathbb{Z}_p$*
- **Author(s)**: Nitya Mani, Simon Rubinstein-Salzedo
- **Copyright**: Copyright © 2019 Nitya Mani, Simon Rubinstein-Salzedo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.09048 (`arXiv:1902.09048`, `arXiv:1902.09048v1`, submitted 2019-02-24); arXiv math.NT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the definitions, lemmas,
propositions, theorems, classical examples, and proof arguments in `main.tex`
(`arXiv:1902.09048`, version `arXiv:1902.09048v1`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero external megatheorems,
and zero unproved conjecture hypotheses.

All declarations live in `namespace Papers.arxiv_1902_09048` and are stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

- $p$-adic integers `ℤ_[p]`, $p$-adic fields `ℚ_[p]`, and finite prime fields `ZMod p`.
- Nonarchimedean local fields `[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]`,
  their valuation rings `𝒪[K]`, maximal ideals `𝓂[K]`, residue fields `𝓀[K]`, totally ramified
  extensions `TauCeti.IsTotallyRamified`, and the concrete ramified quadratic extension
  `TauCeti.TriadicSqrtThree` ($\mathbb{Q}_3(\sqrt{3})$).
- Product Borel Haar probability measures (`MeasureTheory.Measure.addHaarMeasure` and
  `MeasureTheory.Measure.pi`), quadratic characters (`quadraticChar`, `legendreSym`), Stepanov's
  square-root character-sum bound (`PaperLib.NumberTheory.LegendreSymbol.Stepanov`), and
  Weierstrass elliptic-curve $2$-descent and Hasse bounds
  (`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.{XSubT,TwoTorsion}` and
  `TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound`).

Where algebraic or coefficient discrepancies occur in the compiled preprint formulas (see
`## Formalization Notes`), both the repaired exact statement and explicit counterexamples refuting
the unamended expression on concrete carriers are proved in Lean.

## Module Structure & Source Correspondence

| Module | Compiled Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_1902_09048`) |
|:--- |:--- |:--- |
| `Defs.lean` | §1 Defs 1.1–1.3, classical examples & triple extension, §2 Defs 2.1–2.2 & $2$-adic squares, §3 Rem 3.2 | `IsDrTuple`, `IsDiophTuple`, `diophTupleSet`, `diophantusQuadruple`, `fermatQuadruple`, `eulerQuintuple`, `gibbsSextuple`, `diophTripleExt`, `exists_isDiophTuple_four_extending_three`, `diophMeasure`, `diophFin`, `diophLocalRing`, `diophPadic`, `isSquare_localRing_of_isUnit_iff`, `ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_two_iff` |
| `Reduction.lean` | §5 Def 5.1, §5 Thm 5.2 reduction step, §6 line 675, §7 reduction & $r = 0$ unit-coset lower bounds | `finQuadChar`, `residueQuadChar`, `IsPrimDrTuple`, `primDiophTupleSet`, `primDiophFin`, `primDiophLocalRing`, `primDiophPadic`, `primDiophLocalRing_eq_primDiophFin`, `primDiophPadic_eq_primDiophFin`, `abs_diophLocalRing_sub_diophFin_le`, `abs_diophPadic_sub_diophFin_le`, `diophLocalRing_zero_ge`, `diophPadic_zero_ge` |
| `PairsAndTriadic.lean` | §2 Prop 2.3 ($\mathrm{dioph}_2^1(\mathbb{Z}_2) = 1/3$) & unified odd-characteristic pair valuation strata | `diophPadic_two_two_one`, `localRingProdMeasure_real_mul_add_eq_zero`, `pairValStratumLocalRing`, `pairValStratumPadic`, `localRingProdMeasure_pairValStratum` |
| `OddPairs.lean` | §3 Thm 3.1, §3 Lemmas 3.3–3.7, §7 Thm 7.1, plus $r = 0$ pair densities & $\mathbb{Z}_3$ / $\mathcal{O}_{\mathbb{Q}_3}$ formalization notes witnesses | `pairGenValStratumLocalRing`, `pairGenValStratumPadic`, `localRingProdMeasure_pairValStratum_of_lt`, `localRingProdMeasure_pairValStratum_of_gt`, `localRingProdMeasure_pairGenValStratum_of_odd`, `localRingProdMeasure_pairGenValStratum_eq`, `padicProdMeasure_pairValStratum_of_lt`, `padicProdMeasure_pairValStratum_of_gt`, `padicProdMeasure_pairGenValStratum_of_odd`, `padicProdMeasure_pairGenValStratum_eq`, `diophLocalRing_two_eq`, `diophLocalRing_two_one`, `diophLocalRing_two_zero`, `diophPadic_two_eq`, `diophPadic_two_one`, `diophPadic_two_zero` |
| `Triadic.lean` | §4 Thm 4.1, §4 Lemma 4.2, §7 Thm 7.2, $\mathbb{Q}_3(\sqrt{3})$ specialization & $(m,r)=(2,1)$ formalization notes witnesses | `exists_residue_eq_zero_of_isDrTuple_three_of_natCard_eq_three`, `exists_toZMod_eq_zero_of_isDrTuple_three`, `diophLocalRing_of_natCard_eq_three`, `diophPadic_three_of_quadraticChar_eq_one`, `diophLocalRing_totallyRamified_padicThree`, `diophLocalRing_triadicSqrtThree_one` |
| `Triples.lean` | §5 Thms 5.2–5.3, §5 Lemmas 5.4–5.8, §7 Thm 7.3, plus $\mathbb{Z}/3\mathbb{Z}$ and $r = 0$ formalization notes witnesses | `finsum_finQuadChar_quadratic`, `sum_legendreSym_quadratic`, `natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_one`, `natCard_drTriple_mul_eq_zero_of_finQuadChar_eq_neg_one`, `four_mul_natCard_drTriple_pairZero_eq`, `primDiophFin_three_eq`, `diophFin_three_eq`, `diophFin_zmod_three_eq`, `isBigO_diophPadic_three_sub_one_div_eight`, `isBigO_diophLocalRing_three_sub_one_div_eight` |
| `CharacterBounds.lean` | Stepanov–Weil character sums over products of distinct linear polynomials (used in §6 Thm 6.1 & §7 Thm 7.4) | `ringChar_ge_three_and_le_natCard`, `abs_sum_quadraticChar_eval_le`, `abs_sum_prod_quadraticChar_linear_le` |
| `HigherTuples.lean` | §6 Thm 6.1, §6 line 675 $\mathbb{Z}_p$ asymptotic, §7 Thm 7.4, plus $r = 0$ counterexamples | `diophErrorConst`, `abs_diophFin_sub_inv_two_pow_choose_le`, `abs_diophLocalRing_sub_inv_two_pow_choose_le`, `isBigO_diophFin_zmod_sub_inv_two_pow_choose`, `isBigO_diophPadic_sub_inv_two_pow_choose`, `isBigO_diophLocalRing_sub_inv_two_pow_choose` |
| `EllipticFour.lean` | §6 Props 6.2–6.3 via elliptic-curve $2$-descent (Equations (6.1)–(6.2)) & $\mathbb{Z}/11\mathbb{Z}$, $\mathbb{Z}/13\mathbb{Z}$ formalization notes witnesses | `diophEllipticCurve`, `diophEllipticCurve_card_twoTorsion`, `diophEllipticCurve_range_μ_eq_ker_normM`, `diophTargetClass`, `isDrTuple_four_of_fin_snoc_and_μ_eq`, `card_drTuple_four_fiber_bounds`, `abs_diophFin_four_sub_inv_sixty_four_le_via_elliptic`, `isBigO_diophFin_zmod_four_sub_inv_sixty_four`, `isBigO_diophPadic_four_sub_inv_sixty_four` |

## Verification

Build and check this formalization from the work package directory with:

```bash
lake build --no-ansi -q
```
