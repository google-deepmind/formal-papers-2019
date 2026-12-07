# Formalization of arXiv:1908.09545 — *On the Nonlinear Impulsive Volterra-Fredholm Integrodifferential Equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C.
Sousa, *On the Nonlinear Impulsive Volterra-Fredholm Integrodifferential Equations*
(`arXiv:1908.09545`, staged `2019-08-26` preprint source).

## Formalization Notes

Source: `main.tex` — Pallavi U. Shikhare, Kishor D. Kucche, and
J. Vanterler da C. Sousa, *"On the Nonlinear Impulsive Volterra-Fredholm Integrodifferential
Equations"*, `arXiv:1908.09545` (staged `2019-08-26` preprint source).

Each numbered discrepancy below identifies an exact compiled `.tex` location in `arXiv:1908.09545`
where a stated inequality or uniqueness conclusion fails without an omitted mathematical hypothesis,
provides a compiled Lean 4 counterexample satisfying the remaining hypotheses of the paper on
genuine function-space and semigroup carriers, and records the sharp amended theorem proved in the
formalization. Routine formalization conventions and minor typographical slips that do not require
additional theorem hypotheses are summarized separately under
[Minor Typographical & Exposition Notes](#minor-typographical--exposition-notes).

---

### Discrepancy 1 — Omitted Nonnegativity of Impulse Weights in Impulsive Grönwall Inequalities

1. **Source location**: `main.tex` (`arXiv:1908.09545`),
   Section 2:
   - Lemma 2.2 (, lines 149–162) and Theorem 2.3 (, lines 163–175), citing
     Bainov and Hristova (1997): the statements assume that $\tilde{\beta}_k(\tau)$ (respectively
     $\beta_k(\tau)$) are nondecreasing for $\tau \ge \tau_0$, while explicitly stating
     nonnegativity for $u$, $\tilde{a}$/$a$, $g$, $b$, and $k$, but omitting
     $\tilde{\beta}_k(\tau) \ge 0$ (and strict ordering / local finiteness of the impulse sequence
     $(\tau_k)$).
2. **Mathematical analysis**:
   - In the inductive step across an impulse time $\tau_k$, multiplying an upper bound on $u(\tau_k)$
     by $\tilde{\beta}_k(\tau)$ preserves the inequality direction only when
     $\tilde{\beta}_k(\tau) \ge 0$. Even if $1 + \tilde{\beta}_k(\tau) > 0$ so that every factor in
     $\prod_{\tau_0 < \tau_k < \tau} (1 + \tilde{\beta}_k(\tau))$ remains positive, a negative
     constant weight $\tilde{\beta}_0 \in (-1, 0)$ reverses the inequality:
     for $b = 1$, $n = 1$, $\tau_0 = 1/2$, $u(t) = 1$, $\tilde{a}(t) = 3/2$, $g \equiv 0$, and
     $\tilde{\beta}_0(t) = -1/2$, every hypothesis of Lemma 2.2 holds on $[0, 1]$ (including
     $u(t) = 1 \le 3/2 - 1/2 = 1$ for $t > 1/2$), yet at $t = 1$ the claimed right-hand side equals
     $(3/2)(1 - 1/2)\exp(0) = 3/4 < 1 = u(1)$.
   - *(Note: in the cited paper of Bainov and Hristova, *J. Appl. Math. Stoch. Anal.* 10(1) (1997),
     89–94, Lemma 2.2 corresponds to Lemma 1 rather than "Theorem 16.4", and nonnegativity of the
     jump weights is part of the standing setup.)*
3. **Compiled Lean counterexample** (`Papers/arxiv_1908_09545/ImpulsiveGronwall.lean`):
   - `Papers.arxiv_1908_09545.not_impulsive_gronwall_of_neg_beta`
4. **Amended Lean theorems** (`ImpulsiveGronwall.lean` and `VolterraGronwall.lean`):
   - `Papers.arxiv_1908_09545.impulsive_gronwall_Icc`,
     `Papers.arxiv_1908_09545.impulsive_gronwall_Ici`
   - `Papers.arxiv_1908_09545.impulsive_volterra_gronwall_Icc`,
     `Papers.arxiv_1908_09545.impulsive_volterra_gronwall_Ici`
   (including explicit nonnegativity `0 ≤ β k t` and strict monotonicity / local finiteness of `τ`,
   while dropping unnecessary piecewise continuity of `a` since monotonicity suffices).

---

### Discrepancy 2 — Invalid Monotonicity Step in the Mixed Volterra–Fredholm Impulsive Inequality

1. **Source location**: `main.tex` (`arXiv:1908.09545`),
   Section 5, Theorem 5.1 (, lines 402–456):
   - Claimed inequality `\eqref{v2}` (lines 412–415):
     $$u(\tau) \le a(\tau)\prod_{0 < \tau_k < \tau} (1 + \beta_k(\tau))
       \exp\!\left(\int_0^\tau b(\tau,\sigma)\,d\sigma
         + \int_0^\tau \int_0^\sigma k_1(\tau,\sigma,\varsigma)\,d\varsigma\,d\sigma
         + \int_0^\tau \int_0^b k_2(\tau,\sigma,\varsigma)\,d\varsigma\,d\sigma\right).$$
   - Proof line 434 (`\eqref{v3}`): bounds the Fredholm double integral
     $\int_0^\tau \left(\int_0^b k_2(\tau,\sigma,\varsigma)\,\mathscr{V}(\varsigma)\,d\varsigma\right)d\sigma$
     above by
     $\int_0^\tau \left(\int_0^b k_2(\tau,\sigma,\varsigma)\,\mathscr{V}(\sigma)\,d\varsigma\right)d\sigma$.
2. **Mathematical analysis**:
   - The auxiliary function $\mathscr{V}$ is nondecreasing on $[0, b]$, whereas the inner Fredholm
     integration variable $\varsigma$ ranges over the full interval $[0, b]$, including
     $\varsigma \in (\sigma, b]$ where $\mathscr{V}(\varsigma) \ge \mathscr{V}(\sigma)$. Thus
     replacing $\mathscr{V}(\varsigma)$ by $\mathscr{V}(\sigma)$ reverses the inequality whenever
     $k_2 > 0$ and $\mathscr{V}$ is not constant.
   - Because the Fredholm operator integrates globally over $[0, b]$, two distinct phenomena refute
     `\eqref{v2}`:
     1. **Large Fredholm kernel (eigenvalue / blow-up regime)**: for $b = 1$, $n = 1$,
        $\tau_0 = 1/2$, $a \equiv 1$, $b_{\mathrm{ker}} \equiv 0$, $k_1 \equiv 0$, $k_2 \equiv 2$,
        $\beta_0 \equiv 0$, and $u(t) = 1 + 10 t$, we have
        $1 + \int_0^t \int_0^1 2(1 + 10\varsigma)\,d\varsigma\,d\sigma = 1 + 12 t \ge 1 + 10 t = u(t)$
        on $[0, 1]$, yet at $t = 1$ we have $u(1) = 11 > \exp(2) \approx 7.389$.
     2. **Small Fredholm kernel ($\int_0^1 \int_0^1 k_2 = 1/2 < 1$)**: even in the contractive
        Fredholm regime, the exponential formula `\eqref{v2}` underestimates the true resolvent
        $(1 - \theta)^{-1}$. Taking $b = 1$, $n = 1$, $\tau_0 = 1/2$, $a \equiv 1$,
        $b_{\mathrm{ker}} \equiv 0$, $k_1 \equiv 0$, $k_2 \equiv 1/2$, $\beta_0 \equiv 0$, and
        $u(t) = 1 + \frac{2}{3} t$ gives **exact equality** in `\eqref{v1}` for every $t \in [0, 1]$
        ($1 + t \cdot \frac{1}{2}(1 + \frac{1}{3}) = 1 + \frac{2}{3}t$), yet at $t = 1$ we have
        $u(1) = \frac{5}{3} \approx 1.667 > \exp(1/2) \approx 1.6487$ (since $\exp(1/2) < 33/20 < 5/3$).
3. **Compiled Lean counterexamples** (`Papers/arxiv_1908_09545/MixedInequality.lean`):
   - `Papers.arxiv_1908_09545.not_mixed_impulsive_gronwall_large_kernel`
   - `Papers.arxiv_1908_09545.not_mixed_impulsive_gronwall_small_kernel`
4. **Amended Lean theorems** (`Papers/arxiv_1908_09545/MixedInequalityBounds.lean`):
   - `Papers.arxiv_1908_09545.mixed_impulsive_gronwall_Icc_of_bound` and
     `Papers.arxiv_1908_09545.mixed_impulsive_gronwall_Icc`: assuming the sharp Fredholm smallness
     condition
     $$\theta := \int_0^b \Phi(t)\,E_1(t)\,dt < 1, \qquad
       \Phi(t) = \int_0^t K_2(\sigma)\,d\sigma,$$
     where $E_1$ is `volterraImpulseFactor` and $K_2$ bounds $k_2$ (for instance
     `fredholmKernelSup k₂ b`), any solution of `\eqref{v1}` satisfies
     $$u(t) \le \left(a(t) + \Phi(t)\,\frac{\int_0^b a(\varsigma)\,E_1(\varsigma)\,d\varsigma}{1 - \theta}\right) E_1(t)$$
     for all $t \in [0, b]$ (attained with equality by the small-kernel witness above:
     $(1 + \frac{1}{2}\cdot\frac{1}{1 - 1/4})\cdot 1 = \frac{5}{3}$).
   - `Papers.arxiv_1908_09545.impulsive_volterra_gronwall_Icc_of_mixed` (recovering `\eqref{v2}`
     when $k_2 = 0$) and `Papers.arxiv_1908_09545.eq_zero_of_mixed_impulsive_gronwall_zero`
     (zero-forcing uniqueness when $a = 0$ and $\theta < 1$).

---

### Discrepancy 3 — Unguarded $\epsilon$-Approximate Data Dependence Bound and Uniqueness Claim

1. **Source location**: `main.tex` (`arXiv:1908.09545`),
   Section 6:
   - Definition 6.1 (lines 528–535), Theorem 6.2 (, lines 536–605), Remark 6.3(i)–(ii)
     (lines 606–611), and Section 7 (lines 613–621): Theorem 6.2 claims that under `(H1)–(H3)` alone
     (with **no** contraction or Fredholm-smallness condition), any two $\epsilon_j$-approximate
     solutions $w_1, w_2$ satisfy
     $$\lVert w_1 - w_2 \rVert_{\mathcal{PB}} \le
       \bigl((\epsilon_1 + \epsilon_2)\mathscr{M}(b + n) + \mathscr{M}\lVert w_0^1 - w_0^2\rVert\bigr)
       \prod_{k=1}^n (1 + \mathscr{M} L_{I_k})
       \exp\!\left(\mathscr{M} L_G b + \mathscr{M} L_G L_{F_1}\frac{b^2}{2}
         + \mathscr{M} L_G L_{F_2} b^2\right),$$
     and Remark 6.3(ii) deduces unconditional uniqueness of solutions to `\eqref{F1}`–`\eqref{F2}`
     by setting $\epsilon_1 = \epsilon_2 = 0$ and $w_0^1 = w_0^2$.
   - In addition, Definition 6.1 (line 531) writes the differential inequality for $w'(\tau)$ at all
     $\tau \in J = [0, b]$ even though $w$ has jump discontinuities $\Delta w(\tau_k) = I_k(w(\tau_k))$
     at $\tau_k$, and proof line 568 (`\eqref{F13}`) sums impulse defects $(P_{w_j})_k$ over
     $\sum_{k=1}^n$ instead of $\sum_{0 < \tau_k < \tau}$ (introducing a spurious $+ n$ term even
     though $\Delta w_j(\tau_k) = I_k(w_j(\tau_k))$ holds exactly by hypothesis, so $(P_{w_j})_k = 0$).
2. **Mathematical analysis**:
   - Because Theorem 6.2 invokes the unguarded mixed inequality Theorem 5.1, both
     `\eqref{F12}` and Remark 6.3(ii) fail when the Fredholm Lipschitz constant is not small.
   - Concrete counterexample on $X = \mathbb{R}$ satisfying all standing assumptions and `(H1)–(H3)`
     with strictly positive constants: take $\mathscr{A} = 0$ so $\mathscr{T}(t) = \mathrm{id}_{\mathbb{R}}$
     ($\mathscr{M} = 1$), $b = 1$, $n = 1$, $\tau_0 = 1/2$, $\gamma = 1$, $G(\tau, u, v, w) = w$
     ($L_G = 1$), $F_1 \equiv 0$ ($L_{F_1} = 1$), $F_2(\tau, \sigma, x) = 2x$ ($L_{F_2} = 2$),
     $I_0 \equiv 0$ ($L_{I_0} = 1$), and $w_0^1 = w_0^2 = 0$. Both $w_1(t) = 0$ and $w_2(t) = t$ are
     smooth on $[0, 1]$, satisfy $w_j(0) = 0$, $\Delta w_j(1/2) = 0$, and solve the VFIIDE
     $$w'(t) = \int_0^1 2 w(\sigma)\,d\sigma$$
     identically on $[0, 1]$ ($0 = 0$ for $w_1$, and $1 = \int_0^1 2\sigma\,d\sigma = 1$ for $w_2$).
     Hence $w_1$ and $w_2$ are both exact mild solutions and $0$-approximate solutions sharing
     $w_0 = 0$, yet $w_1(1) = 0 \ne 1 = w_2(1)$ and $\lVert w_1 - w_2 \rVert_{\mathcal{PB}} > 0$,
     whereas the right-hand side of `\eqref{F12}` with $\epsilon_1 = \epsilon_2 = 0$ and
     $w_0^1 = w_0^2 = 0$ equals $0$.
3. **Compiled Lean counterexample** (`Papers/arxiv_1908_09545/ApproxSolutions.lean`):
   - `Papers.arxiv_1908_09545.not_vfiide_approx_bound_and_not_unique`
4. **Amended Lean definitions & theorems** (`ApproxSolutions.lean`, `SmallFredholmDependence.lean`,
   and `SmallFredholmWitness.lean`):
   - `Papers.arxiv_1908_09545.IsVFIIDEApproxSolution`: formulates $\epsilon$-approximate
     solutions on arbitrary Banach spaces with generator domain membership $w(\sigma) \in D(\mathscr{A})$
     and classical derivative $w'(\sigma)$ on $(0, b) \setminus \{\tau_1, \dots, \tau_n\}$ and exact
     jump conditions $\Delta w(\tau_k) = I_k(w(\tau_k))$, backed by the impulsive
     variation-of-constants theorem `impulsive_variation_of_constants` and sharp mild-residual
     estimate `norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution`
     ($\lVert w(t) - \mathcal{R}(w)(t) \rVert \le \epsilon \mathscr{M} t$, eliminating the
     spurious $+ n$ term).
   - `Papers.arxiv_1908_09545.vfiide_approx_sub_le_of_small_fredholm`,
     `Papers.arxiv_1908_09545.vfiide_mildSolution_continuous_dependence_of_small_fredholm`, and
     `Papers.arxiv_1908_09545.vfiide_mildSolution_unique_of_small_fredholm`: prove
     $\epsilon$-approximate data dependence, mild-solution continuous initial-value dependence, and
     mild-solution uniqueness under the Fredholm smallness condition
     `vfiideFredholmSmallness M L_G L_F₁ L_F₂ b L_I τ < 1`.
   - `Papers.arxiv_1908_09545.vfiide_volterra_approx_bieleckiNorm_sub_le`: proves the paper's
     bound unconditionally (with zero smallness or Picard-contraction assumption) in the
     pure-Volterra regime ($F_2$ state-independent, i.e. $L_{F_2} = 0$).
   - `Papers.arxiv_1908_09545.exists_nondegenerate_vfiide_beyond_picard_contraction`: exhibits a
     nontrivial nonlinear impulsive Volterra–Fredholm system with $L_{F_2} > 0$ for which the Picard
     contraction constant satisfies $L_{\mathcal{R}} > 2 > 1$ for **every** Bielecki weight
     $\gamma > 0$, while `vfiideFredholmSmallness < 1` holds — substantiating the paper's qualitative
     conclusion in Section 7 that the integral-inequality method yields uniqueness and data
     dependence strictly outside the Picard contraction regime (specifically, without smallness on
     $L_G$, $L_{F_1}$, or $L_{I_k}$).

---

### Minor Typographical & Exposition Notes

These items do not invalidate the corresponding theorem conclusions once standard formalization
choices or proof repairs are applied:

- **Proof of Theorem 6.1 (, lines 464–526)**: the paper's proof applies the broken
  Theorem 5.1 after splitting $G - \widehat{G}$ at
  $(v(\sigma), \int_0^\sigma F_1(v), \int_0^b F_2(v))$. However, hypothesis `(A4)` bounds
  $\lVert G(\sigma, u, v, w) - \widehat{G}(\sigma, u, \tilde{v}, \tilde{w}) \rVert \le \mu$ for
  **independent** integral arguments $v, \tilde{v}, w, \tilde{w} \in X$. Splitting instead at
  $(v(\sigma), \int_0^\sigma F_1(w), \int_0^b F_2(w))$ cancels both inner integrals in the
  $G$-Lipschitz step, reducing the estimate directly to the valid Volterra impulsive Grönwall
  inequality Lemma 2.2 with kernel $\mathscr{M} L_G$ and **no** Lipschitz assumption
  `(H2)` on $F_1, F_2, \widehat{F}_1, \widehat{F}_2$. Consequently, Theorem 6.1's stated bound
  `\eqref{0004}` holds unconditionally (`vfiide_chebyshevNorm_sub_le_of_isMildSolution` in
  `GronwallDataDependence.lean` gives the tighter $\exp(\mathscr{M} L_G b)$ bound in Chebyshev norm,
  and `vfiide_bieleckiNorm_sub_le_of_gronwall` deduces `\eqref{0004}` in Bielecki norm for
  $\gamma \ge 0$). Lines 509, 511, and 519 also contain minor typos ($\prod_{0 < \tau_k < 0}$,
  missing opening parenthesis in $\prod_{k=1}^n 1 + \mathscr{M} L_{I_k})$, and writing
  $\lVert w - v \rVert_{\mathcal{PC}}$ on the left of the Bielecki supremum; similarly line 601).
- **Statement vs. proof of Theorem 4.1 (, lines 319–394)**: `(A2)` line 331 writes
  $L_{\widehat{F}_j}(\tau,\sigma,\cdot)$ and $L_{L_{\widehat{F}_j}}$ for $\widehat{F}_j$ and
  $L_{\widehat{F}_j}$; `(A3)` omits $L_{\hat{I}_k} \ge 0$; and proof line 364 invokes
  $L_{\mathcal{T}} < 1$ to obtain a unique fixed point of $\mathcal{T}$ although $L_{\mathcal{T}} < 1$
  is omitted from `(A1)–(A4)`. Because Theorem 2.1 only needs $\mathcal{R}$ to be a
  contraction and $v^*$ to be *any* fixed point of $\mathcal{T}$, `PicardDataDependence.lean` proves
  both `vfiide_bieleckiNorm_sub_le_of_isMildSolution` (assuming neither `(A2)–(A3)` nor
  $L_{\mathcal{T}} < 1$ for a given mild solution $v^*$) and
  `existsUnique_perturbed_and_bieleckiNorm_sub_le` (including $L_{\mathcal{T}} < 1$ to guarantee
  existence and uniqueness of $v^*$).
- **Semigroup bound on $[0, b]$ vs. $[0, \infty)$ in Theorem 3.1 (, line 252)**:
  `\eqref{F4}` cites Theorem 2.4 (, $\lVert \mathscr{T}(\tau) \rVert \le \mathfrak{M} e^{\omega\tau}$)
  to write $\lVert \mathscr{T}(\tau) \rVert \le \mathscr{M}$ for all $\tau \ge 0$, which fails when
  $\omega > 0$; however, every semigroup evaluation in `\eqref{F0}` on $J = [0, b]$ uses arguments in
  $[0, b]$, where $\mathscr{M} := \mathfrak{M} e^{\omega b}$ bounds $\lVert \mathscr{T}(\tau) \rVert$
  uniformly (`stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc`). Line 261 also prints
  a duplicate $L_{I_k}$ factor that is dropped on line 263.
- **Affine initial-value slice $\Theta$ (lines 183–192)**: the set $\Theta$ incorporates $w(0) = w_0$,
  which is a closed nonempty affine subspace (`impulsiveInitialSlice`) of the Banach space
  `ImpulsivePB b τ γ X` rather than a vector subspace when $w_0 \ne 0$.
- **Relaxed positivity of constants**: Theorem 2.1 states $\rho > 0$ and `(H1)–(H3)`,
  `(A2)`, `(A4)` state $> 0$ for Lipschitz/proximity constants; all Lean theorems allow $\ge 0$.
  Theorem 5.1 line 410 also writes $[0, \tau]$ for $[0, b]$ and line 436 writes $s, t_k, t$ for
  $\sigma, \tau_k, \tau$.

## Source & Attribution

- **Title**: *On the Nonlinear Impulsive Volterra-Fredholm Integrodifferential Equations*
- **Authors**: Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa
- **Copyright**: Copyright © 2019 Pallavi U. Shikhare, Kishor D. Kucche, and J. Vanterler da C. Sousa (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/1908.09545 (`arXiv:1908.09545v1`, staged `2019-08-26` preprint source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1908_09545.lean` and `Papers/arxiv_1908_09545/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the source preprint: mathematical definitions, lemmas, theorems, and proofs were translated into Lean 4, with statement discrepancies documented, illustrated by compiled counterexamples, and repaired as detailed in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

- **Umbrella module**: `Papers.arxiv_1908_09545` ([`Papers/arxiv_1908_09545.lean`](Papers/arxiv_1908_09545/))
- **Namespace**: All declarations in `Papers/arxiv_1908_09545/*.lean` reside inside `namespace Papers.arxiv_1908_09545`.
- **Axioms**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s, zero custom axioms, zero imported megatheorems, and zero open-conjecture hypotheses.
- **Mathematical scope**: Covers all definitions, lemmas, theorems, and remarks across Sections 2–6 of `main.tex` for abstract Banach spaces $X$ over $\mathbb{R}$ and genuine $C_0$-semigroups (`TauCeti.Semigroups.StronglyContinuousSemigroup X`) with unbounded infinitesimal generators (`S.generator`), Bochner interval integrals (`intervalIntegral`), and complete Chebyshev and Bielecki-weighted impulsive piecewise continuous Banach spaces (`ImpulsivePC`, `ImpulsivePB`). Where the compiled preprint omits hypotheses needed for validity (nonnegativity of impulse weights in Lemma 2.2 / Theorem 2.3, and Fredholm smallness in Theorem 5.1, Theorem 6.2, and Remark 6.3(ii)), this development supplies both compiled counterexamples to the unguarded statements and sharp amended theorems (as well as unconditional pure-Volterra specializations).

## Module Inventory

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv_1908_09545.lean`](Papers/arxiv_1908_09545/) | Top-level paper umbrella re-exporting all 14 submodules |
| [`PicardAndImpulsiveCont.lean`](Papers/arxiv_1908_09545/PicardAndImpulsiveCont.lean) | Section 2: Picard operators (`IsPicardOperator`), contraction data dependence (`contractingWith_dist_fixedPoint_le`), impulsive piecewise continuity (`IsImpulsiveContOn`), and $C_0$-semigroup exponential growth bounds (`stronglyContinuousSemigroup_existsGrowthBound_nonneg`) |
| [`ImpulsiveGronwall.lean`](Papers/arxiv_1908_09545/ImpulsiveGronwall.lean) | Section 2, Lemma 2.2: Bainov–Hristova impulsive Grönwall inequalities (`impulsive_gronwall_Icc`, `impulsive_gronwall_Ici`) and negative-weight counterexample (`not_impulsive_gronwall_of_neg_beta`) |
| [`VolterraGronwall.lean`](Papers/arxiv_1908_09545/VolterraGronwall.lean) | Section 2, Theorem 2.3: Double-integral Volterra impulsive Grönwall inequalities (`impulsive_volterra_gronwall_Icc`, `impulsive_volterra_gronwall_Ici`) |
| [`ImpulsiveSpaces.lean`](Papers/arxiv_1908_09545/ImpulsiveSpaces.lean) | Section 3 function spaces: Chebyshev and Bielecki impulsive Banach spaces (`ImpulsivePC`, `ImpulsivePB`) and closed affine initial-value slice (`impulsiveInitialSlice`, `isComplete_impulsiveInitialSlice`) |
| [`DuhamelContinuity.lean`](Papers/arxiv_1908_09545/DuhamelContinuity.lean) | Section 3 integral continuity: precompactness of impulsive images, Volterra and Fredholm inner-integral continuity, Duhamel integral continuity, and impulsive semigroup jump sums |
| [`MildSolutions.lean`](Papers/arxiv_1908_09545/MildSolutions.lean) | Section 3, Definition 3.1: Volterra–Fredholm forcing (`vfiideForcing`), mild solution evaluation (`vfiideEval`), `IsVFIIDEMildSolution`, and Banach-space Picard operator (`vfiideOp`) |
| [`PicardExistence.lean`](Papers/arxiv_1908_09545/PicardExistence.lean) | Section 3, Theorem 3.1: Bielecki contraction constant (`vfiideContractionConst`), contraction Lipschitz bound (`vfiideOp_dist_le`, `contractingWith_vfiideOp`), and existence/uniqueness (`existsUnique_isVFIIDEMildSolution`) |
| [`PicardDataDependence.lean`](Papers/arxiv_1908_09545/PicardDataDependence.lean) | Section 4, Theorem 4.1: Continuous data dependence via Picard operator theory (`vfiide_bieleckiNorm_sub_le_of_isMildSolution`, `existsUnique_perturbed_and_bieleckiNorm_sub_le`) and intended-domain non-vacuity witness |
| [`MixedInequality.lean`](Papers/arxiv_1908_09545/MixedInequality.lean) | Section 5, Theorem 5.1: Volterra–impulsive growth factor (`volterraImpulseFactor`), Fredholm kernel supremum (`fredholmKernelSup`), and large- and small-kernel counterexamples (`not_mixed_impulsive_gronwall_large_kernel`, `not_mixed_impulsive_gronwall_small_kernel`) |
| [`MixedInequalityBounds.lean`](Papers/arxiv_1908_09545/MixedInequalityBounds.lean) | Section 5, Theorem 5.1 (, repaired): Repaired mixed Volterra–Fredholm impulsive Grönwall inequalities (`mixed_impulsive_gronwall_Icc_of_bound`, `mixed_impulsive_gronwall_Icc`) and specializations |
| [`GronwallDataDependence.lean`](Papers/arxiv_1908_09545/GronwallDataDependence.lean) | Section 6, Theorem 6.1: Unconditional impulsive-Grönwall mild-solution data dependence (`vfiide_chebyshevNorm_sub_le_of_isMildSolution`, `vfiide_bieleckiNorm_sub_le_of_gronwall`) |
| [`ApproxSolutions.lean`](Papers/arxiv_1908_09545/ApproxSolutions.lean) | Section 6, Definition 6.1: $\epsilon$-approximate solutions (`IsVFIIDEApproxSolution`), impulsive variation-of-constants (`impulsive_variation_of_constants`), mild residual bound (`norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution`), and counterexample to unguarded `\eqref{F12}` and uniqueness (`not_vfiide_approx_bound_and_not_unique`) |
| [`SmallFredholmDependence.lean`](Papers/arxiv_1908_09545/SmallFredholmDependence.lean) | Section 6, Theorem 6.2 (, repaired) & Remark 6.3: Fredholm smallness parameter (`vfiideFredholmSmallness`), repaired $\epsilon$-approximate data dependence (`vfiide_approx_sub_le_of_small_fredholm`), unconditional pure-Volterra bound (`vfiide_volterra_approx_bieleckiNorm_sub_le`), and Remark 6.3(i)–(ii) continuous dependence and uniqueness |
| [`SmallFredholmWitness.lean`](Papers/arxiv_1908_09545/SmallFredholmWitness.lean) | Sections 6–7: Intended-domain non-vacuity witness strictly outside the Picard contraction regime (`exists_nondegenerate_vfiide_beyond_picard_contraction`) |

## Source-to-Lean Correspondence

All declarations below are qualified under `Papers.arxiv_1908_09545`:

| Source Location (`main.tex`) | Mathematical Content | Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 (lines 129–137) | Picard operators on metric spaces | `PicardAndImpulsiveCont.lean`: `IsPicardOperator`, `IsPicardOperator.of_contractingWith` |
| Sec. 2, Thm. 2.1 (, lines 138–148) | Fixed-point distance bound for a contraction and a perturbed operator | `PicardAndImpulsiveCont.lean`: `contractingWith_dist_fixedPoint_le`, `contractingWith_existsUnique_fixedPt_and_dist_le` |
| Sec. 2, `PC` space & Lemma 2.2 (, lines 149–162) | Impulsive piecewise continuity and Bainov–Hristova impulsive Grönwall inequality | `PicardAndImpulsiveCont.lean`: `IsImpulsiveContOn`; `ImpulsiveGronwall.lean`: `impulsive_gronwall_Icc`, `impulsive_gronwall_Ici`, `not_impulsive_gronwall_of_neg_beta` |
| Sec. 2, Thm. 2.3 (, lines 163–175) | Double-integral Volterra impulsive Grönwall inequality | `VolterraGronwall.lean`: `impulsive_volterra_gronwall_Icc`, `impulsive_volterra_gronwall_Ici` |
| Sec. 2, Thm. 2.4 (, lines 177–179) | Exponential growth bound $\lVert \mathscr{T}(\tau)\rVert \le \mathfrak{M} e^{\omega\tau}$ for $C_0$-semigroups | `PicardAndImpulsiveCont.lean`: `stronglyContinuousSemigroup_existsGrowthBound_nonneg`, `stronglyContinuousSemigroup_exists_norm_realOperator_le_on_Icc` |
| Sec. 3, $\Theta, \Theta_{\mathcal{PC}}, \Theta_{\mathcal{PB}}$ (lines 182–193) | Piecewise Chebyshev and Bielecki Banach spaces and initial-value slice | `ImpulsiveSpaces.lean`: `ImpulsivePC`, `ImpulsivePB`, `impulsiveInitialSlice`, `isComplete_impulsiveInitialSlice` |
| Sec. 3, Def. 3.1 (, lines 194–202) | Mild solutions of VFIIDEs and Picard operator $\mathcal{R}$ | `DuhamelContinuity.lean`, `MildSolutions.lean`: `vfiideForcing`, `vfiideEval`, `IsVFIIDEMildSolution`, `vfiideOp` |
| Sec. 3, Thm. 3.1 (, lines 221–293) | Existence and uniqueness of mild solutions via Bielecki contraction ($L_{\mathcal{R}} < 1$) | `PicardExistence.lean`: `vfiideContractionConst`, `contractingWith_vfiideOp`, `existsUnique_isVFIIDEMildSolution`, `exists_bound_and_existsUnique_isVFIIDEMildSolution` |
| Sec. 4, Thm. 4.1 (, lines 319–394) | Continuous data dependence via Picard operator theory | `PicardDataDependence.lean`: `vfiide_bieleckiNorm_sub_le_of_isMildSolution`, `existsUnique_perturbed_and_bieleckiNorm_sub_le`, `exists_nondegenerate_vfiide_mildSolution_and_dataDependence` |
| Sec. 5, Thm. 5.1 (, lines 402–456) | Mixed Volterra–Fredholm impulsive Grönwall inequality (refuted unguarded; repaired under Fredholm smallness) | `MixedInequality.lean`: `not_mixed_impulsive_gronwall_large_kernel`, `not_mixed_impulsive_gronwall_small_kernel`; `MixedInequalityBounds.lean`: `mixed_impulsive_gronwall_Icc_of_bound`, `mixed_impulsive_gronwall_Icc`, `impulsive_volterra_gronwall_Icc_of_mixed` |
| Sec. 6, Thm. 6.1 (, lines 464–526) | Continuous mild-solution data dependence under `(A4)` (proved unconditionally via Lemma 2.2) | `GronwallDataDependence.lean`: `vfiide_chebyshevNorm_sub_le_of_isMildSolution`, `vfiide_bieleckiNorm_sub_le_of_gronwall` |
| Sec. 6, Def. 6.1 (lines 528–535) | $\epsilon$-approximate solutions and impulsive variation-of-constants | `ApproxSolutions.lean`: `IsVFIIDEApproxSolution`, `impulsive_variation_of_constants`, `norm_sub_vfiideEval_le_of_isVFIIDEApproxSolution` |
| Sec. 6, Thm. 6.2 (, lines 536–605) & Rem. 6.3 (lines 606–611) | $\epsilon$-approximate data dependence and uniqueness (refuted unguarded; repaired under Fredholm smallness and unconditionally for $L_{F_2} = 0$) | `ApproxSolutions.lean`: `not_vfiide_approx_bound_and_not_unique`; `SmallFredholmDependence.lean`: `vfiideFredholmSmallness`, `vfiide_approx_sub_le_of_small_fredholm`, `vfiide_volterra_approx_bieleckiNorm_sub_le`, `vfiide_mildSolution_continuous_dependence_of_small_fredholm`, `vfiide_mildSolution_unique_of_small_fredholm`; `SmallFredholmWitness.lean`: `exists_nondegenerate_vfiide_beyond_picard_contraction` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1908_09545'
lake exe axioms --module 'Papers.arxiv_1908_09545'
```
