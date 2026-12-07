# Formalization of `arXiv:1904.00496v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All locations below refer to the compiled LaTeX source `main.tex`
(Francesco Calogero and Farrin Payandeh, *Polynomials with Multiple Zeros and Solvable Dynamical
Systems including Models in the Plane with Polynomial Interactions*, `arXiv:1904.00496v1` /
`arXiv:1904.00496v1`, DOI `10.1063/1.5082249`). Each entry records a statement discrepancy in the
compiled source, the repaired Lean theorem, and a compiling Lean counterexample constructed on
genuine trajectories or mathematical objects satisfying the paper's standing assumptions.

### Section 3 and Appendix B (`QuarticTripleRoot.lean`, `QuarticDoubleRoots.lean`, `QuarticPolynomiality.lean`)

1. **Remark 3.1-2, sign of $y_2$ coefficient (`main.tex`, line 669)**
   - **Printed statement**: $\dot{y}_1 = \frac{4}{3}\beta_0 - \frac{32\beta_1}{9} y_2$.
   - **Discrepancy and repair**: Together with Eqs. (20a)–(20b) (`M4N2f12a`, `M4N2falphabeta`,
     `main.tex:621–629`; $\alpha_1 = \frac{32\beta_1}{9}$) and Eqs. (21a)–(21b) (`311x1x2dot`,
     `main.tex:640–648`), differentiating $y_1 = -(3 x_1 + x_2)$ gives
     $\dot{y}_1 = \frac{4}{3}\beta_0 + \frac{32\beta_1}{9} y_2$ with a plus sign.
   - **Formalization**: Repaired equivalence in
     `Papers.arxiv_1904_00496.case1_example_ode_iff` (`QuarticPolynomiality.lean`);
     counterexample on a smooth solution with distinct nonzero zeros on $\mathbb{R} \setminus \{1\}$
     in `Papers.arxiv_1904_00496.case1_remark312_minus_sign_counterexample`
     (`QuarticPolynomiality.lean`).

2. **Subsection 3.2, pair `(1, 3)` inversion for $\dot{x}_2$ (`main.tex`, line 719)**
   - **Printed statement**:
     $\dot{x}_2 = \frac{x_2 (x_2 + 2 x_1) \dot{y}_1 + \dot{y}_3}{2(x_1^2 - x_2^2)}$.
   - **Discrepancy and repair**: Inverting the linear system for $(\dot{y}_1, \dot{y}_3)$ in
     Case (ii) ($\mu_1 = \mu_2 = 2$) yields $-\dot{y}_3$ in the numerator:
     $\dot{x}_2 = \frac{x_2 (x_2 + 2 x_1) \dot{y}_1 - \dot{y}_3}{2(x_1^2 - x_2^2)}$.
   - **Formalization**: Repaired inversion in
     `Papers.arxiv_1904_00496.case2_dx1_dx2_of_dy1_dy3` (`QuarticDoubleRoots.lean`);
     counterexample on a smooth trajectory with distinct nonzero zeros in
     `Papers.arxiv_1904_00496.case2_dx2_of_dy1_dy3_printed_counterexample`
     (`QuarticDoubleRoots.lean`).

3. **Appendix B, Case (i), expression for $\dot{y}_1$ in terms of $(\dot{y}_2, \dot{y}_3)$ (`main.tex`, line 2508)**
   - **Printed statement**: $\dot{y}_1 = -\frac{2 x_1 \dot{y}_2 + \dot{y}_3}{3 x_1^3}$.
   - **Discrepancy and repair**: Solving $3 \dot{y}_1 x_1^2 + 2 \dot{y}_2 x_1 + \dot{y}_3 = 0$ gives denominator $3 x_1^2$, i.e.
     $\dot{y}_1 = -\frac{2 x_1 \dot{y}_2 + \dot{y}_3}{3 x_1^2}$.
   - **Formalization**: Amended identity in
     `Papers.arxiv_1904_00496.case1_dy1_of_dy2_dy3` (`QuarticTripleRoot.lean`); counterexample in
     `Papers.arxiv_1904_00496.case1_dy1_of_dy2_dy3_printed_counterexample`
     (`QuarticTripleRoot.lean`).

### Section 4 (`Models12.lean`, `Models13.lean`, `Models14.lean`, `Models23.lean`, `Models24.lean`, `Models34.lean`)

4. **Remark 4-1, total number of polynomial coefficients (`main.tex`, line 804)**
   - **Printed statement**: For $n \in \{1, 2\}$, $k = 0, 1, \dots, K$, and $\ell = 0, 1, \dots, k$,
     the prose states there are $(K + 1)^2$ parameters $a_\ell^{(n,k)}$.
   - **Discrepancy and repair**: Each equation has $\sum_{k=0}^{K} (k + 1) = (K + 1)(K + 2) / 2$
     coefficients, so across $n \in \{1, 2\}$ the total count is $(K + 1)(K + 2)$.
   - **Formalization**: Amended formula in `Papers.arxiv_1904_00496.remark41_param_count`
     (`Models34.lean`); witness for $K = 1$ ($6 \neq 4$) in
     `Papers.arxiv_1904_00496.remark41_printed_param_count_counterexample` (`Models34.lean`).

5. **Remark 4-1, Case (ii) coefficient symmetry relation (`main.tex`, lines 806–811)**
   - **Printed statement**: With $p_k^{(n)}(x_1, x_2) = \sum_{\ell=0}^{k} a_\ell^{(n,k)}
     x_1^{k-\ell} x_2^\ell$ (`main.tex`, lines 799–801), the prose asserts that in all Case (ii)
     models the parameters satisfy $a_\ell^{(1,k)} = a_\ell^{(2,k)}$.
   - **Discrepancy and repair**: Because the equivalence of $x_1(t)$ and $x_2(t)$ in Case (ii)
     exchanges the variables ($p_k^{(2)}(x_1, x_2) = p_k^{(1)}(x_2, x_1)$), reversing the monomial
     indices yields $a_\ell^{(2,k)} = a_{k-\ell}^{(1,k)}$ rather than
     $a_\ell^{(1,k)} = a_\ell^{(2,k)}$. For instance, in Model `4.(ii)1.2a` (`main.tex`, line
     878), the degree-$1$ and degree-$3$ terms satisfy $a_0^{(1,1)} = a \neq 0 = a_0^{(2,1)}$ when
     $a \neq 0$ and $a_0^{(1,3)} = 4 b \neq -b = a_0^{(2,3)}$ when $b \neq 0$.
   - **Formalization**: Index-reversal law in `Papers.arxiv_1904_00496.homogPoly2_swap`
     (`Models34.lean`); counterexample on a trajectory of Model `4.(ii)1.2a` in
     `Papers.arxiv_1904_00496.remark41_printed_case2_coeff_eq_counterexample` (`Models34.lean`).

6. **Subsection 4.1, Model `4.(i)1.2a`, parameters $\alpha_1, \beta_1$ (`main.tex`, line 870)**
   - **Printed statement**: $\alpha_0 = a$, $\alpha_1 = 3 b$, $\beta_0 = 2 a$, $\beta_1 = 16 b$.
   - **Discrepancy and repair**: Differentiating $y_1 = -(3 x_1 + x_2)$ and
     $y_2 = 3 x_1 (x_1 + x_2)$ along the printed ODE gives $\alpha_1 = b$ and
     $\beta_1 = \frac{16}{3} b$ (the printed $b$-coefficients are scaled by a factor of $3$).
   - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4i12a_ode_iff`
     (`Models12.lean`); counterexample in
     `Papers.arxiv_1904_00496.model4i12a_printed_params_counterexample` (`Models12.lean`).

7. **Subsection 4.11, Model `4.(i)1.3b`, alternating sign on $b_\ell$ in $\alpha_\ell$ (`main.tex`, lines 1112–1113)**
   - **Printed statement**: $\alpha_\ell = (-1)^{\ell - 1} (a_{\ell - 1} / 6) + (16 / 3) b_\ell$
     for $\ell = 1, 2, 3$.
   - **Discrepancy and repair**: The factor $(-1)^{\ell - 1}$ applies to the entire sum:
     $\alpha_\ell = (-1)^{\ell - 1} (a_{\ell - 1} / 6 + (16 / 3) b_\ell)$, changing the sign of the
     $b_2$ term in $\alpha_2$.
   - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4i13b_ode_iff`
     (`Models13.lean`); counterexample for $b_2 = 1$ in
     `Papers.arxiv_1904_00496.model4i13b_printed_alpha2_counterexample` (`Models13.lean`).

8. **Subsection 4.12, Model `4.(ii)1.3b`, Case A.2 parameter formulas (`main.tex`, lines 1138–1141)**
   - **Printed statement**: $\alpha_0 = -(16/3) b_0$,
     $\alpha_\ell = -(-2)^{-\ell}(a_\ell + 2^{5-\ell} b_\ell)/3$,
     $\beta_\ell = -(-2)^{-\ell - 1} a_\ell$, $\gamma_0 = -b_0$,
     $\gamma_\ell = -(-2)^{-\ell} b_\ell$ ($\ell = 1, 2, 3$).
   - **Discrepancy and repair**: Matching the printed right-hand sides with
     $y_1 = -2(x_1 + x_2)$ and $y_3 = -2 x_1 x_2 (x_1 + x_2)$ yields $\alpha_0 = -(4/3) b_0$,
     $\alpha_\ell = -(-2)^{-\ell}(a_\ell + 4 b_\ell)/3$,
     $\beta_\ell = -(-2)^{-\ell} a_\ell$ ($\ell = 1, 2, 3$), and
     $\gamma_m = -(-2)^{-m - 2} b_m$ ($m = 0, 1, 2, 3$).
   - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4ii13b_ode_iff`
     (`Models13.lean`); counterexample in
     `Papers.arxiv_1904_00496.model4ii13b_printed_params_counterexample` (`Models13.lean`).

9. **Subsection 4.23, Model `4.(i)1.4d`, decimal expansion of $2^{14} b$ (`main.tex`, line 1404)**
   - **Printed statement**: $\alpha_1 = 2^{14} b = 1638 b$.
   - **Discrepancy and repair**: $2^{14} = 16384$ (the final digit `4` is omitted in `1638 b`).
   - **Formalization**: Repaired equivalence with $\alpha_1 = 16384 b$ in
     `Papers.arxiv_1904_00496.model4i14d_ode_iff` (`Models14.lean`); counterexample to $1638 b$ in
     `Papers.arxiv_1904_00496.model4i14d_printed_1638_counterexample` (`Models14.lean`).

10. **Subsection 4.29, Model `4.(i)2.3c`, parameter $\beta_3$ (`main.tex`, line 1536)**
    - **Printed statement**: $\beta_1 = 2 a$, $\beta_2 = -2 b$, $\beta_3 = 3 c$.
    - **Discrepancy and repair**: Differentiating $y_2 = 3 x_1(x_1 + x_2)$ along Eq. (56)
      (`4i23cc`, `main.tex:1525–1536`) gives $\beta_3 = 2 c$ rather than $3 c$.
    - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4i23c_ode_iff`
      (`Models23.lean`); counterexample in
      `Papers.arxiv_1904_00496.model4i23c_printed_beta3_counterexample` (`Models23.lean`).

11. **Subsection 4.31, Model `4.(i)2.4a`, reduced Case A.1 exponents for $(\tilde{m}_1, \tilde{m}_2) = (2, 4)$ (`main.tex`, lines 1582–1586)**
    - **Printed statement**: The text refers to Case A.1 Eq. (82) (`A1SolvSyst`,
      `main.tex:2152–2156`) with $\tilde{m}_1 = 2$,
      $\tilde{m}_2 = 4$, $L = 2$, whose literal exponent formulas yield
      $\dot{y}_2 = \sum_{\ell=0}^{2} \alpha_\ell y_2^{4\ell + 1}$ and
      $\dot{y}_4 = \sum_{\ell=0}^{2} \beta_\ell y_4^{2\ell + 1}$.
    - **Discrepancy and repair**: Because $\gcd(2, 4) = 2$, the model instead satisfies the
      reduced-exponent decoupled system
      $\dot{y}_2 = 2 a y_2 + \frac{2}{9} b y_2^3 + \frac{2}{81} c y_2^5$,
      $\dot{y}_4 = 4 a y_4 + 16 b y_4^2 + 64 c y_4^3$ (exponents $2\ell + 1$ and $\ell + 1$).
    - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4i24a_ode_iff`
      (`Models24.lean`); counterexample to the literal unreduced exponents in
      `Papers.arxiv_1904_00496.model4i24a_literal_A1_exponents_counterexample` (`Models24.lean`).

12. **Subsection 4.32, Model `4.(ii)2.4a`, signs of $\alpha_2, \beta_2$ and reduced exponents (`main.tex`, lines 1612–1617)**
    - **Printed statement**: Refers to Case A.1 Eq. (82) (`A1SolvSyst`, `main.tex:2152–2156`)
      (unreduced exponents) with $\alpha_2 = -2 c$ and $\beta_2 = -2^6 3^4 c = -5184 c$.
    - **Discrepancy and repair**: Differentiating $y_2$ and $y_4$ along Eq. (59) (`4ii24a`,
      `main.tex:1593–1609`) gives the
      reduced-exponent system with positive signs $\alpha_2 = +2 c$ and $\beta_2 = +5184 c$:
      $\dot{y}_2 = 2 a y_2 + 2 b y_2^3 + 2 c y_2^5$,
      $\dot{y}_4 = 4 a y_4 + 144 b y_4^2 + 5184 c y_4^3$.
    - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4ii24a_ode_iff`
      (`Models24.lean`); counterexample to $(-2 c, -5184 c)$ in
      `Papers.arxiv_1904_00496.model4ii24a_printed_sign_counterexample` (`Models24.lean`).

13. **Subsection 4.34, Model `4.(ii)2.4b`, extraneous outer factor $x_n$ on the $b$-term (`main.tex`, lines 1658–1661)**
    - **Printed statement**:
      $\dot{x}_n = x_n \{ a_0 + a_1 X + a_2 X^2 + \frac{-2 x_n^2 + 7 x_n x_{n+1} + x_{n+1}^2}{x_1 x_2 (x_1 + x_2)} (b_0 + b_1 X + b_2 X^2 + b_3 X^3) \}$.
    - **Discrepancy and repair**: The outer factor $x_n$ multiplies only the $a$-polynomial; the
      repaired ODE
      $\dot{x}_n = x_n (a_0 + a_1 X + a_2 X^2) + \frac{-2 x_n^2 + 7 x_n x_{n+1} + x_{n+1}^2}{x_1 x_2 (x_1 + x_2)} (b_0 + b_1 X + b_2 X^2 + b_3 X^3)$
      matches the printed Case A.2 system ($\alpha_0 = 36 b_0$, $\alpha_\ell = 2 a_{\ell-1} + 36 b_\ell$,
      $\beta_\ell = 4 a_{\ell-1}$, $\gamma_\ell = 2 b_\ell$) identically.
    - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4ii24b_ode_iff`
      (`Models24.lean`); counterexample to the printed outer factor $x_n$ in
      `Papers.arxiv_1904_00496.model4ii24b_printed_outer_xn_counterexample` (`Models24.lean`).

14. **Subsection 4.38, Model `4.(ii)2.4d`, parameter $\beta_1$ (`main.tex`, line 1762)**
    - **Printed statement**: $\alpha_0 = -36 a$, $\alpha_1 = -1296 b$, $\beta_0 = -2 a$,
      $\beta_1 = -9 b$.
    - **Discrepancy and repair**: Differentiating $y_4 = (x_1 x_2)^2$ along Eq. (65) (`4ii24d`,
      `main.tex:1744–1758`)
      yields $\dot{y}_4 = -2 a y_2 - 2 b y_2^3$, so $\beta_1 = -2 b$ rather than $-9 b$.
    - **Formalization**: Repaired equivalence in `Papers.arxiv_1904_00496.model4ii24d_ode_iff`
      (`Models24.lean`); counterexample in
      `Papers.arxiv_1904_00496.model4ii24d_printed_beta1_counterexample` (`Models24.lean`).

### Section 5 (`QuadraticReshuffle.lean`)

15. **Remarks 5-2 and 5-4, exponential time-change scaling (`main.tex`, lines 1942 and 2047)**
    - **Printed statement**: $\tau = \exp(a t)$ and $X_n(t) = \exp(a t) x_n(\tau)$ (respectively
      $Z_n(t) = \exp(a t) z_n(\tau)$) is stated to transform $\dot{x}_n = Q_n(x_1, x_2)$ into
      $\dot{X}_n = a X_n + Q_n(X_1, X_2)$.
    - **Discrepancy and repair**: Because $\dot{\tau} = a \exp(a t)$, the chain rule yields
      $\dot{X}_n = a X_n + a Q_n(X_1, X_2)$, introducing an extra factor $a$ on the quadratic terms
      whenever $a \neq 1$. Setting $\tau(t) = (\exp(a t) - 1) / a$ (or $\exp(a t) / a$) for
      $a \neq 0$ removes this factor and yields the stated autonomous system.
    - **Formalization**: Amended theorems in
      `Papers.arxiv_1904_00496.hasDerivAt_expTimeChange_sub` and
      `Papers.arxiv_1904_00496.hasDerivAt_expTimeChange` (`QuadraticReshuffle.lean`);
      non-coalescent counterexample ($x_1(\tau) \neq x_2(\tau)$ on $\mathbb{C} \setminus \{0\}$,
      `quadCoeffBase (-2) 1`, $a = 2$) in
      `Papers.arxiv_1904_00496.printed_expTimeChange_counterexample` (`QuadraticReshuffle.lean`).

### Appendix A (`SeparableQuadrature.lean`, `RiccatiLinearSystem.lean`, `EllipticQuadrature.lean`)

16. **Case A.1, implicit integral right-hand side (`main.tex`, Eq. (85), line 2182)**
    - **Printed statement**:
      $\prod_{n=1}^{L \tilde{m}_2 + 1} \left[\frac{y_{\tilde{m}_1}(t) - \bar{y}_n}{y_{\tilde{m}_1}(0) - \bar{y}_n}\right]^{r_n} = \exp(t / \alpha_L)$.
    - **Discrepancy and repair**: Integrating $\dot{y} / \prod_n (y - \bar{y}_n) = \alpha_L$ gives
      $\exp(\alpha_L t)$ rather than $\exp(t / \alpha_L)$.
    - **Formalization**: Amended identities in
      `Papers.arxiv_1904_00496.caseA1_implicit_integral` ($\mathbb{R}$),
      `Papers.arxiv_1904_00496.caseA1_implicit_integral_complex` ($\mathbb{C}$, branch-free
      exponential form), and `Papers.arxiv_1904_00496.caseA1_implicit_integral_cpow` ($\mathbb{C}$,
      principal-branch complex power form) (`SeparableQuadrature.lean`);
      multi-factor ($K = 2$, $r = (0, 1)$) counterexample in
      `Papers.arxiv_1904_00496.caseA1_printed_implicit_counterexample`
      (`SeparableQuadrature.lean`).

17. **Case A.1, $L = 1$ Bernoulli explicit solution exponent (`main.tex`, Eqs. (86a)–(86b), lines 2194–2201)**
    - **Printed statement**:
      $y(t) = y(0) \exp(A t) \{1 + (B / A) y(0)^M [1 - \exp(M A t)]\}^{-1}$.
    - **Discrepancy and repair**: Solving $\dot{y} = A y + B y^{M+1}$ for $M \ge 1$ gives outer
      exponent $-1 / M$ on the bracket:
      $y(t) = y(0) \exp(A t) \{1 + (B / A) y(0)^M [1 - \exp(M A t)]\}^{-1/M}$.
    - **Formalization**: Repaired solutions in
      `Papers.arxiv_1904_00496.hasDerivAt_bernoulliSol` ($\mathbb{R}$),
      `Papers.arxiv_1904_00496.hasDerivAt_bernoulliSolC` ($\mathbb{C}$), and
      `Papers.arxiv_1904_00496.hasDerivAt_bernoulliPowSol` (arbitrary exponent over $\mathbb{C}$)
      (`SeparableQuadrature.lean`);
      counterexample at $M = 2$ in
      `Papers.arxiv_1904_00496.caseA1_printed_bernoulli_counterexample`
      (`SeparableQuadrature.lean`).

18. **Case A.2, $L = 2$ Riccati explicit `tanh` formula (`main.tex`, Eq. (90d), lines 2280–2288)**
    - **Printed statement**:
      $y(t) = \frac{y(0)[1 + (\Delta/\alpha_1)\tanh(\Delta t)] - 2(\alpha_0/\alpha_1)\tanh(\Delta t)}{1 - [(2\alpha_2 y(0) + \Delta)/\alpha_1]\tanh(\Delta t)}$
      with $\Delta^2 = \alpha_1^2 - 4 \alpha_0 \alpha_2$.
    - **Discrepancy and repair**: The formula swaps $\alpha_1$ and $\Delta$, flips the sign on the
      $2 \alpha_0$ term, and omits the factor $1/2$ in the argument of $\tanh$. The exact solution
      of $\dot{y} = \alpha_0 + \alpha_1 y + \alpha_2 y^2$ is
      $y(t) = \frac{y(0)(\Delta + \alpha_1 \tanh(\Delta t / 2)) + 2 \alpha_0 \tanh(\Delta t / 2)}{\Delta - (2 \alpha_2 y(0) + \alpha_1)\tanh(\Delta t / 2)}$.
    - **Formalization**: Repaired solutions in
      `Papers.arxiv_1904_00496.hasDerivAt_riccatiTanhSol` ($\mathbb{R}$) and
      `Papers.arxiv_1904_00496.hasDerivAt_riccatiTanhSolC` ($\mathbb{C}$)
      (`RiccatiLinearSystem.lean`);
      counterexample in `Papers.arxiv_1904_00496.caseA2_printed_riccati_counterexample`
      (`RiccatiLinearSystem.lean`).

19. **Remark A.2-1, sign of $\gamma_2$ linking Section 5 to Appendix A (`main.tex`, Eqs. (92b) and (93a)–(93b), lines 2317–2335)**
    - **Printed statement**: $\gamma_2 = 3 b_2$ (yielding coefficients $+3/8$ and $-3/8$ in
      Eq. (93b) (`A2Remark1`, `main.tex:2329–2335`) for the Section 5 quadratic system Eq. (72)
      (`5xndotRev`, `main.tex:1897–1915`)).
    - **Discrepancy and repair**: In Subsection 4.3 (`main.tex`, line 910), $\gamma_2 = -3 b_2$
      (giving $-3/8$ and $+3/8$ in the solution of $y_2(t)$), which matches differentiating
      $y_2 = 3 x_1 (x_1 + x_2)$ along Eq. (72) (`5xndotRev`, `main.tex:1897–1915`).
    - **Formalization**: Repaired general solutions in
      `Papers.arxiv_1904_00496.hasDerivAt_remarkA21Y1` (polymorphic over normed
      $\mathbb{R}$-algebra fields including $\mathbb{R}$ and $\mathbb{C}$),
      `Papers.arxiv_1904_00496.hasDerivAt_remarkA21Y2` ($\mathbb{R}$), and
      `Papers.arxiv_1904_00496.hasDerivAt_remarkA21Y2C` ($\mathbb{C}$), polymorphic Section 5
      derivation in `Papers.arxiv_1904_00496.section5_to_remarkA21_ode`, and non-coalescent
      counterexample ($x_1(s) \neq x_2(s)$, $x_1(s) \neq 0$, $x_2(s) \neq 0$) to $\gamma_2 = 3 b_2$
      in `Papers.arxiv_1904_00496.remarkA21_printed_gamma2_counterexample`
      (`RiccatiLinearSystem.lean`).

20. **Case A.3, extraneous overdot on $y_{\tilde{m}_2}$ in algebraic recovery (`main.tex`, lines 2383–2385)**
    - **Printed statement**: $\dot{y}_{\tilde{m}_2} = [\dot{y}_{\tilde{m}_1}(t) - \alpha_0] / \alpha_1$.
    - **Discrepancy and repair**: From the first ODE $\dot{y}_{\tilde{m}_1} = \alpha_0 + \alpha_1 y_{\tilde{m}_2}$
      of Eq. (95a) (`A3SolvSysta`, `main.tex:2358–2364`), solving for $y_{\tilde{m}_2}$ gives the
      algebraic relation
      $y_{\tilde{m}_2}(t) = [\dot{y}_{\tilde{m}_1}(t) - \alpha_0] / \alpha_1$ without a time
      derivative on the left-hand side.
    - **Formalization**: Repaired recovery in `Papers.arxiv_1904_00496.caseA3_recover_y₂`
      (polymorphic over normed $\mathbb{R}$-algebra fields including $\mathbb{R}$ and $\mathbb{C}$);
      counterexample on the global Case A.3.1 Jacobi elliptic solution in
      `Papers.arxiv_1904_00496.caseA3_printed_recover_y₂_counterexample`
      (`EllipticQuadrature.lean`).

21. **Case A.3.1, Jacobi elliptic parameter $\lambda^2$, constant $c_2$, and $u(t)$ formulas (`main.tex`, Eqs. (97a)–(98), lines 2406–2435)**
    - **Printed statement**: $\lambda^2 = -\alpha_1 \beta_0 \beta_1 / (1 + k^2)$,
      $c_2 = \alpha_1^2 [\beta_0 + \beta_1 u(0)]^2 - \alpha_1 \beta_0 \beta_1 w(0)^2 - \frac{\alpha_1 \beta_1^2}{2} w(0)^4$,
      and $u(t) = (\alpha_1 \beta_1)^{-1} [\lambda \mu\,\mathrm{cn}(\lambda t + \rho, k)\,\mathrm{dn}(\lambda t + \rho, k) - \alpha_1 \beta_0]$.
    - **Discrepancy and repair**: For $\dot{w} = \alpha_0 + \alpha_1 u$ and
      $\dot{u} = \beta_0 w + \beta_1 w^3$ ($\ddot{w} = \alpha_1(\beta_0 w + \beta_1 w^3)$),
      the exact relations are $\lambda^2 = -\alpha_1 \beta_0 / (1 + k^2)$ (without the extra
      factor $\beta_1$), $u(t) = \alpha_1^{-1}[\lambda \mu\,\mathrm{cn}(\lambda t + \rho, k)\,\mathrm{dn}(\lambda t + \rho, k) - \alpha_0]$,
      and $c_2 = \beta_1 [(\alpha_0 + \alpha_1 u(0))^2 - \alpha_1 \beta_0 w(0)^2 - \frac{\alpha_1 \beta_1}{2} w(0)^4]$.
    - **Formalization**: Amended theorems in `Papers.arxiv_1904_00496.hasDerivAt_caseA31W`,
      `Papers.arxiv_1904_00496.hasDerivAt_deriv_caseA31W`,
      `Papers.arxiv_1904_00496.hasDerivAt_caseA31U`, and
      `Papers.arxiv_1904_00496.caseA31_modulus_quadratic` ($\mathbb{R}$), plus complex-coefficient
      companions `Papers.arxiv_1904_00496.hasDerivAt_caseA31WC`,
      `Papers.arxiv_1904_00496.hasDerivAt_deriv_caseA31WC`,
      `Papers.arxiv_1904_00496.hasDerivAt_caseA31UC`, and
      `Papers.arxiv_1904_00496.caseA31_modulus_quadraticC` ($\alpha_0, \alpha_1, \beta_0, \beta_1, \mu : \mathbb{C}$
      over real phase $\lambda t + \rho$ and modulus $k$ with $k^2 < 1$, matching
      `TauCeti.Real.jacobiSn`/`Cn`/`Dn`); counterexamples in
      `Papers.arxiv_1904_00496.caseA31_printed_lambda_counterexample`,
      `Papers.arxiv_1904_00496.caseA31_printed_u_counterexample`, and
      `Papers.arxiv_1904_00496.caseA31_printed_c2_counterexample` (`EllipticQuadrature.lean`).

22. **Cases A.3.2 and A.3.3, energy integration constant $C$ (`main.tex`, Eqs. (99b) and (100b), lines 2454–2461 and 2479–2486)**
    - **Printed statement**: $C = [y_1(0)]^2 - (\alpha_1 / r) [y_1(0)]^r \{2 \beta_0 + \beta_1 [y_1(0)]^r\}$
      for $r = 3$ (Case A.3.2) and $r = 4$ (Case A.3.3).
    - **Discrepancy and repair**: The kinetic-energy term in the first integral is
      $[\dot{y}_1(0)]^2$ rather than $[y_1(0)]^2$.
    - **Formalization**: Repaired first integrals (`Papers.arxiv_1904_00496.caseA3_first_integral`,
      `Papers.arxiv_1904_00496.caseA32_first_integral`,
      `Papers.arxiv_1904_00496.caseA33_first_integral`, polymorphic over normed
      $\mathbb{R}$-algebra fields including $\mathbb{R}$ and $\mathbb{C}$) and hyperelliptic
      quadratures in `Papers.arxiv_1904_00496.caseA32_hyperelliptic_integral`,
      `Papers.arxiv_1904_00496.caseA33_hyperelliptic_integral` ($\mathbb{R}$), and
      `Papers.arxiv_1904_00496.caseA32_hyperelliptic_integral_complex`,
      `Papers.arxiv_1904_00496.caseA33_hyperelliptic_integral_complex` ($\mathbb{C}$);
      non-degenerate ($\beta_1 \neq 0$) counterexamples in
      `Papers.arxiv_1904_00496.caseA32_printed_const_counterexample` and
      `Papers.arxiv_1904_00496.caseA33_printed_const_counterexample` (`EllipticQuadrature.lean`).

## Source & Attribution

- **Title**: *Polynomials with Multiple Zeros and Solvable Dynamical Systems including Models in the
  Plane with Polynomial Interactions*
- **Author(s)**: Francesco Calogero and Farrin Payandeh
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication; no copyright notice is claimed in the compiled LaTeX source.
- **Source**: https://arxiv.org/abs/1904.00496 (`arXiv:1904.00496v1`); DOI:
  https://doi.org/10.1063/1.5082249 (`10.1063/1.5082249`, 2019-03-31).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint,
  translating its definitions, identities, and proofs into Lean 4 and documenting statement
  discrepancies with compiling counterexamples and repairs. No endorsement by or affiliation with
  the original authors is implied.

## Overview & Scope

This formalization covers all mathematical sections and appendices of `arXiv:1904.00496v1`
(Sections 1–5, Appendix A, and Appendix B; Section 6 is a non-technical outlook and Section 7 is
acknowledgements). Note that `main.tex` presents its results in prose, boldface Remarks, and
labeled equations without formal `theorem`/`lemma`/`definition` environments; every module header
anchors declarations to exact compiled equation numbers, TeX labels, and `main.tex` line spans.
All declarations live in `namespace Papers.arxiv_1904_00496` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Sections 1–2 & opening of Section 3** (`MultipleZeros.lean`, `RootVelocities.lean`):
  time-dependent monic complex polynomials
  $P_M(z; t) = \prod_{n=1}^{N} (z - x_n(t))^{\mu_n} = z^M + \sum_{m=1}^{M} y_m(t) z^{M-m}$,
  simple-zero Vieta coefficients, time differentiation $P_{M,t}(z; t)$, the $M - N$ linear
  constraints on $\dot{y}_m(t)$, explicit root-velocity formulas for general $(N, \mu)$ and for
  $N = 2$, and a concrete non-degenerate intended-domain witness
  (`Papers.arxiv_1904_00496.multipleZeros_witness_three_one`).
- **Section 3 & Appendix B** (`QuarticTripleRoot.lean`, `QuarticDoubleRoots.lean`,
  `QuarticPolynomiality.lean`): both quartic multiplicity partitions Case (i) ($\mu_1 = 3$,
  $\mu_2 = 1$) and Case (ii) ($\mu_1 = \mu_2 = 2$) bridged directly to `monicPolyWithZeros` and
  `polyCoeff`, all 24 Appendix B coefficient-derivative elimination identities, all 12
  derivative-inversion pairs, all 12 algebraic recovery equations, the multivariate polynomiality
  criteria in $\mathbb{C}[X_0, X_1]$, and the representative solvable quadratic systems of
  Subsections 3.1 and 3.2.
- **Section 4** (`Models12.lean`, `Models13.lean`, `Models14.lean`, `Models23.lean`,
  `Models24.lean`, `Models34.lean`): Remark 4-1 (`homogPoly2`, parameter count, index-reversal swap
  symmetry), Remark 4-2 (`remark42_distinct_model_count`, 34 distinct ODE systems among the 44
  listed subsections), and forward reduction, converse recovery, and pointwise ODE equivalence for
  all 44 planar models across the 6 coefficient pairs $(1, 2)$, $(1, 3)$, $(1, 4)$, $(2, 3)$,
  $(2, 4)$, $(3, 4)$, including the arbitrary-$L$ families of Subsections 4.3 and 4.4.
- **Section 5** (`Defs.lean`, `QuadraticReshuffle.lean`, `Isochrony.lean`): the homogeneous
  quadratic carrier `QuadSystemCoeffs`, the 2-parameter base specialization bridged to
  `(y1Case1, y2Case1)`, invertible linear reshuffles and Cramer inversion, the Sylvester resultant
  common-zero criterion over $\mathbb{C}$ (`QuadSystemCoeffs.resultant_eq_zero_iff`) proving that
  reshuffles preserve `resultant = 0` whereas concrete non-degenerate systems such as
  `diagonalQuadCoeffs` have `resultant = 1`, the exponential time-change transformation, and
  Remark 5-2/5-4 rational isochrony via continuous-branch monodromy
  (`isochronous_remarkA21_periodic`, `isochronous_remark54_periodic`, and
  `isochronous_rational_ode_witness`).
- **Appendix A** (`SeparableQuadrature.lean`, `RiccatiLinearSystem.lean`,
  `EllipticQuadrature.lean`): Case A.1 partial-fraction implicit quadrature and $L = 1$ Bernoulli
  solutions over both $\mathbb{R}$ and $\mathbb{C}$ (`Notation 1.1`, `main.tex:108–115`), Case A.2
  integrating factor, variation of parameters, $L = 2$ Riccati `tanh` solutions (real and complex),
  and Remark A.2-1 explicit initial-value solutions (polymorphic $y_1$ and real/complex $y_2$), and
  Case A.3 autonomous Newtonian reduction and first integrals (polymorphic over normed
  $\mathbb{R}$-algebra fields), Case A.3.1 Jacobi elliptic `sn` / `cn` / `dn` solutions (using
  `TauCeti.Real.jacobiSn`/`Cn`/`Dn` for real phase/modulus $k^2 < 1$, with both real and complex
  parameter/field variants), and Cases A.3.2–A.3.3 hyperelliptic quadratures (over both
  $\mathbb{R}$ and $\mathbb{C}$).

## Module Structure

| Module | Source sections | Main content |
|:--- |:--- |:--- |
| `Papers/arxiv_1904_00496/Defs.lean` | Section 5 | `QuadSystemCoeffs`, `quadCoeffBase`, `reshuffleCoeffs`, `diagonalQuadCoeffs` |
| `Papers/arxiv_1904_00496/MultipleZeros.lean` | Sections 1–2 | Monic polynomials with multiple zeros, descending coefficients, Vieta, `timeDerivPoly` |
| `Papers/arxiv_1904_00496/RootVelocities.lean` | Section 2, §3 intro | Higher $z$-derivatives, $M - N$ constraints, root velocities ($N$ general & $N = 2$), `(3, 1)` witness |
| `Papers/arxiv_1904_00496/QuarticTripleRoot.lean` | Subsection 3.1, Appendix B | Case (i) `(3, 1)` quartic bridge, 12 Appendix B identities, 6 inversions, 6 recoveries |
| `Papers/arxiv_1904_00496/QuarticDoubleRoots.lean` | Subsection 3.2, Appendix B | Case (ii) `(2, 2)` quartic bridge, 12 Appendix B identities, 6 inversions, 6 recoveries |
| `Papers/arxiv_1904_00496/QuarticPolynomiality.lean` | Subsections 3.1–3.2 | `MvPolynomial` polynomiality criteria & representative quadratic systems |
| `Papers/arxiv_1904_00496/Models12.lean` | Subsections 4.1–4.8 | Pair `(1, 2)` models (including arbitrary-$L$ families 4.3 and 4.4) |
| `Papers/arxiv_1904_00496/Models13.lean` | Subsections 4.9–4.16 | Pair `(1, 3)` models |
| `Papers/arxiv_1904_00496/Models14.lean` | Subsections 4.17–4.24 | Pair `(1, 4)` models |
| `Papers/arxiv_1904_00496/Models23.lean` | Subsections 4.25–4.30 | Pair `(2, 3)` models |
| `Papers/arxiv_1904_00496/Models24.lean` | Subsections 4.31–4.38 | Pair `(2, 4)` models |
| `Papers/arxiv_1904_00496/Models34.lean` | Remark 4-1, Subsections 4.39–4.44, Remark 4-2 | Remark 4-1, Pair `(3, 4)` models, and 34-model distinctness count |
| `Papers/arxiv_1904_00496/QuadraticReshuffle.lean` | Section 5 | `(y1Case1, y2Case1)` bridge, Cramer reshuffle, Sylvester resultant, exponential time-change |
| `Papers/arxiv_1904_00496/Isochrony.lean` | Section 5 (Remarks 5-2, 5-4) | Continuous $q$-th-root monodromy periodicity and rational isochrony |
| `Papers/arxiv_1904_00496/SeparableQuadrature.lean` | Appendix A (Case A.1) | Partial-fraction quadrature and Bernoulli $L = 1$ solutions ($\mathbb{R}$ and $\mathbb{C}$) |
| `Papers/arxiv_1904_00496/RiccatiLinearSystem.lean` | Appendix A (Case A.2) | Integrating factor, variation of parameters, Riccati `tanh`, Remark A.2-1 ($\mathbb{R}$ and $\mathbb{C}$) |
| `Papers/arxiv_1904_00496/EllipticQuadrature.lean` | Appendix A (Case A.3) | Newtonian reduction, Jacobi elliptic `sn`/`cn`/`dn`, hyperelliptic quadratures ($\mathbb{R}$ and $\mathbb{C}$) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1904_00496
lake exe axioms --root Papers
```
