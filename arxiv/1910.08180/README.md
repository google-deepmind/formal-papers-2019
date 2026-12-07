# Quantum Statistical Properties of Multiphoton Hypergeometric Coherent States and the Discrete Circle Representation (`arXiv:1910.08180v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX preprint (`GCS190910.tex`, `arXiv:1910.08180v1`, corresponding to J. Math. Phys. 60, 103506 (2019), DOI `10.1063/1.5099683`) and the exact statements proved in Lean 4 under standard Lean axioms. Every item below includes a compiling Lean 4 counterexample satisfying all standing assumptions of the relevant section alongside the amended theorem.

---

### 1. Unit-circle convergence of $\mathcal{N}_f(|z|)$ for $p = q + 1$

- **Compiled location**: Section II.A, paragraph following Eq. (6) (`GCS190910.tex:250–251`).
- **Printed statement**: States that for $p = q + 1$, the normalization series $\mathcal{N}_f(|z|) = {}_p F_q(\alpha, \beta; |z|^2)$ converges at $|z| = 1$ when $\eta = \operatorname{Re}(\sum_{i=1}^p \alpha_i - \sum_{j=1}^q \beta_j) < 0$, or when $0 \le \eta < 1$ provided $z \ne 1$.
- **Note**: The argument of ${}_p F_q$ in $\mathcal{N}_f(|z|)$ is the real squared modulus $|z|^2 = 1$ for every $z$ on the unit circle $|z| = 1$, regardless of whether $z \ne 1$. Thus the conditional-convergence criterion at $|w| = 1, w \ne 1$ does not apply to $\mathcal{N}_f(|z|)$. When $p = 1, q = 0, \alpha = (1/2)$, one has $\eta = 1/2 \in [0, 1)$ and $z = -1 \ne 1$, yet the series $\sum_{n=0}^\infty \frac{(1/2)_n}{n!} 1^n$ diverges (being bounded below by $\sum_{n=0}^\infty \frac{1}{2(n + 1)}$).
- **Lean counterexample & repair** (`Papers/arxiv_1910_08180/NonlinearOscillator.lean`):
  - Counterexample: `Papers.arxiv_1910_08180.not_summable_hypergeomNorm_half_at_neg_one`.
  - Repaired boundary convergence for $\eta < 0$: `Papers.arxiv_1910_08180.summable_div_hypergeomRho_at_one_of_sum_lt`.

---

### 2. Canonical creation series vs. dual creation series

- **Compiled location**: Section II.A, Eq. (7) (`GCS190910.tex:253–257`).
- **Printed statement**: Writes $|z; \alpha, \beta\rangle = {}_p F_q(\alpha, \beta; |z|^2)^{-1/2} {}_p F_q(\alpha, \beta; z \hat{a}^\dagger) |0\rangle$.
- **Note**: Because $(\hat{a}^\dagger)^n |0\rangle = \sqrt{n!}\,|n\rangle$, the $n$-th Fock coordinate of ${}_p F_q(\alpha, \beta; z \hat{a}^\dagger)|0\rangle$ is $\frac{(\alpha)_n}{(\beta)_n \sqrt{n!}} z^n$, whereas $|z; \alpha, \beta\rangle$ has unnormalized $n$-th coordinate $\frac{z^n}{\sqrt{{}_p\rho_q(n)}} = \sqrt{\frac{(\alpha)_n}{(\beta)_n n!}}\,z^n$. For $z \ne 0$ on the convergence domain, the canonical creation series agrees with $|z; \alpha, \beta\rangle$ if and only if $\prod_{i=1}^p (\alpha_i)_n = \prod_{j=1}^q (\beta_j)_n$ for every $n \in \mathbb{N}$ (whereas the dual exponential representation using $\hat{a}_{1/f}^\dagger = f(\hat{n})^{-1} \hat{a}^\dagger$ in Eq. (12) holds generally).
- **Lean counterexample & repairs** (`Papers/arxiv_1910_08180/HypergeomSpecializations.lean`, `Papers/arxiv_1910_08180/NonlinearOscillator.lean`):
  - Counterexample ($p = 1, q = 0, \alpha = (2), z = 1/2, n = 1$, giving $1 \ne \sqrt{2}/2$): `Papers.arxiv_1910_08180.hypergeomCanonicalCreationTerm_perelomov_two_ne`.
  - Exact equivalence: `Papers.arxiv_1910_08180.hasSum_hypergeomCoherentState_canonicalCreation_iff`.
  - General dual exponential representation (Eq. 12): `Papers.arxiv_1910_08180.hasSum_nonlinearCoherentState_dualCreation`.

---

### 3. Existence and nonnegativity of Lebesgue moment weights ${}_p\omega_q$

- **Compiled location**: Section II.A, Eqs. (9)–(10) (`GCS190910.tex:264–282`).
- **Printed statement**: Gives the planar resolution of the identity Eq. (9) via an integral weight ${}_p\omega_q(x)$ solving the Stieltjes/Hausdorff moment problem Eq. (10), $\int_0^R {}_p\omega_q(x) x^n\,dx = {}_p\rho_q(n)$, for positive parameters $\alpha_i, \beta_j > 0$.
- **Note**: Positivity of $(\alpha, \beta)$ alone does not ensure a nonnegative Lebesgue-integrable moment density ${}_p\omega_q$ on $(0, R)$:
  1. For Susskind–Glogower parameters ($p = 1, q = 0, \alpha = (1), R = 1$), the moment sequence is ${}_1\rho_0(1; \cdot; n) = 1$, whose unique representing measure on $[0, 1]$ is the boundary Dirac mass $\delta_1$; no function $w \in L^1(0, 1)$ can match all moments.
  2. For confluent parameters $p = 1, q = 1, \alpha = (1/4), \beta = (2)$ ($R = \infty$), the Hankel form $\int_0^\infty w(x)(x - 8)^2\,dx = \mu_2 - 16\mu_1 + 64\mu_0$ evaluates to $-128/5 < 0$, ruling out any nonnegative density matching even the first three moments $n = 0, 1, 2$ (confluent nonnegative Beta–Gamma densities require $0 < b < a$).
- **Lean counterexamples & unconditional resolutions** (`Papers/arxiv_1910_08180/MomentWeightExamples.lean`):
  - Counterexamples: `Papers.arxiv_1910_08180.not_exists_integrable_moment_weight_susskindGlogower`, `Papers.arxiv_1910_08180.not_exists_nonneg_moment_weight_confluent_quarter_two`.
  - Unconditional positive-density resolutions: `inner_resolutionOfIdentity_canonical` ($p = q = 0$), `inner_resolutionOfIdentity_perelomovSU11` ($s > 1/2$), `inner_resolutionOfIdentity_bgSU11` ($s > 0$), and `inner_resolutionOfIdentity_confluent` ($0 < b < a$).

---

### 4. Hydrogen-like spectrum subsection heading and Table I row 7

- **Compiled location**: Section II.A.3 subsection title (`GCS190910.tex:363–364`) and Table I row 7 (`GCS190910.tex:1056`).
- **Printed statements**:
  1. The Section II.A.3 title lists $(p = 3, q = 0, \alpha = (1, 2, 2))$ for the hydrogen-like spectrum, whereas the body text (`GCS190910.tex:373–374`) uses $(p = 2, q = 1, \alpha = (2, 2), \beta = (3))$.
  2. Table I row 7 for the dual inverse bosonic coherent state prints an extra $z^n$ factor in $\sum_{n=0}^\infty \frac{z^n}{(n!)^{3/2}} z^n |n\rangle$.
- **Discrepancies**:
  1. The heading tuple $(1, 2, 2)$ produces $n|f(n)|^2 = 1/(n+1)^2$ ($1/4 \ne 3/4$ at $n = 1$), whereas $(2, 2; 3)$ produces $n|f(n)|^2 = 1 - 1/(n+1)^2$.
  2. In Table I row 7, the extra $z^n$ replaces $z^n/(n!)^{3/2}$ by $z^{2n}/(n!)^{3/2}$.
- **Lean counterexamples & repairs** (`Papers/arxiv_1910_08180/HypergeomSpecializations.lean`):
  - Counterexamples: `hydrogenLike_header_params_eigenvalue_ne`, `dualInverseBosonic_tableI_extra_zn_ne`.
  - Amended identities: `fHamiltonian_hydrogenLike_eigenvalue`, `dualInverseBosonic_coherentState_apply`.

---

### 5. Negative-argument Pochhammer identity and Proposition 1

- **Compiled location**: Section II.B, Eq. (19) and Proposition 1 (`GCS190910.tex:387–405`).
- **Printed statements**:
  1. Writes $(-|\alpha_j|)_n = (-1)^n (|\alpha_j|)_n$ for $n \le |\alpha_j|$ in the paragraph following Eq. (19).
  2. Proposition 1 bounds the quasi-eigenstate defect generally by $\|\hat{a}_f |z; f\rangle - z|z; f\rangle\|^2 < \frac{|z|^{2(N+1)}}{(N!)^{q - p + 1}}$.
- **Discrepancies**:
  1. Conflating falling and rising Pochhammer symbols fails because $(-M)_n = (-M)(-M+1)\cdots(-M+n-1) = (-1)^n |(-M)_n| = (-1)^n \frac{M!}{(M-n)!}$ for $n \le M$, whereas $(-2)_2 = 2 \ne 6 = (-1)^2 (2)_2$.
  2. While asymptotic vanishing as $N \to \infty$ (for $q > p - 1$, or $q = p - 1$ with $|z| < 1$) and the exact upper bound $\frac{|z|^{2(N+1)}}{N!\,|f(N)!|^2}$ hold in full truncated generality, and the pure-factorial bound $\frac{|z|^{2(N+1)}}{(N!)^{q - p + 1}}$ holds when all parameters are non-positive, mixed positive/negative tuples can violate the finite-$N$ pure-factorial inequality for all $N \ge 2$: for $p = 1, q = 1, \alpha = (4), \beta = (-N), z = 1/2$, $|{}_1\rho_1(4; -N; N)| = \frac{6\,N!}{(N+1)(N+2)(N+3)}$ makes the defect strictly larger than $(1/2)^{2(N+1)} / N!$.
- **Lean counterexamples & repairs** (`Papers/arxiv_1910_08180/TruncatedCoherentStates.lean`):
  - Counterexamples: `ascPochhammer_two_eval_neg_two_ne_sign_mul_eval_two`; `not_quasiBarut_pure_factorial_bound_shifted` (all $N \ge 2$).
  - Repairs: `ascPochhammer_eval_neg_eq_sign_mul_abs`, `normSq_truncFAnnihilationOp_sub_smul_lt`, `normSq_truncFAnnihilationOp_sub_smul_pure_neg_lt_zpow_factorial`, `tendsto_normSq_truncFAnnihilationOp_sub_smul_zero`.

---

### 6. $SU(2)$ Barut–Girardello phase, Perelomov tuple, and Table II

- **Compiled location**: Section II.B, Eq. (20) (`GCS190910.tex:411–424`) and Table II (`GCS190910.tex:1070–1075`).
- **Printed statements**: Eq. (20) writes $(iz)^n$ inside $|z; \cdot, -2s\rangle$; the Perelomov paragraph writes $p = 0, q = 1, \alpha_1 = -2s$ and $\sum_{n=0}^{2s}$ for $\hat{a}_f$; Table II lists `BG SU(1,1) CS` as the dual of GP $SU(2)$ CS and prints $\sqrt{n - 2s - 1}$ in $f(n)$.
- **Note**: In the Barut–Girardello spin-$s$ state $|z; \cdot, -2s\rangle$, $1/i^n = (-i)^n$ gives $(-iz)^n$ rather than $(+iz)^n$; replacing $(-iz)^n$ by $(+iz)^n$ at $s = 1/2, z = 1$ yields quasi-eigenstate defect $5/2 > 1 = |z|^{2(N+1)}/(N!)^2$. The Perelomov $SU(2)$ parameters are $(p = 1, q = 0, \alpha_1 = -2s)$ (with dual BG $SU(2)$ CS, and summation upper limit $2s - 1$ for the ladder operator on $\mathcal{H}_{2s}$).
- **Lean counterexample & repairs** (`Papers/arxiv_1910_08180/TruncatedCoherentStates.lean`):
  - Counterexample: `normSq_su2BGPlusSignState_spin_half_eq_five_halves`.
  - Corrected realizations: `su2BGCoherentState_apply`, `su2PerelomovCoherentState_apply`.

---

### 7. Normalization prefactors in Section III.A (Eq. 30, $k = 2$ Perelomov, and Eq. 32)

- **Compiled location**: Section III.A, Eq. (30) (`GCS190910.tex:508–510`), unnumbered $k = 2$ Perelomov display (`GCS190910.tex:521–529`), and Eq. (32) (`GCS190910.tex:531–533`).
- **Discrepancies & repairs** (`Papers/arxiv_1910_08180/KHypercatAppendixB.lean`):
  1. **Eq. (30)**: omits the $1/k$ prefactor in front of the DFT sum over $k$-th roots of unity (giving $k = 2 \ne 1$ at $k = 2, j = 0, x = 0$). Counterexample: `not_canonical_kHypercatNorm_eq_sum_without_inv_k`; amended identity: `canonical_kHypercatNorm_eq_re_sum`.
  2. **$k = 2, j = 1$ Perelomov $SU(1,1)$**: omits the factor $2s|z|^2$ in front of ${}_2 F_1(s + 1/2, s + 1; 3/2; |z|^4)$ (giving $16/15 \ne 4/15$ at $s = 1/2, |z|^2 = 1/4$). Counterexample: `perelomov_k2_j1_unscaled_ne`; amended identity: `perelomov_k2_j1_kHypercatNorm`.
  3. **Eq. (32)**: ${}_1^k F_0^j(1, \cdot; |z|^2) = \frac{|z|^{2j}}{1 - |z|^{2k}}$ requires $0 \le j < k$ and $|z| < 1$ (`susskindGlogower_kHypercatNorm_eq_div`).

---

### 8. Susskind–Glogower $k$-cat photon distribution

- **Compiled location**: Section III.B (`GCS190910.tex:555`).
- **Printed statement**: Writes ${}_1^k P_0^j(1, \cdot, m, |z|^2) = (1 - |z|^{2k}) \delta_{j, m \bmod k}$, asserting $j$-independence.
- **Note**: For $m \equiv j \pmod k$ with $m \ge j$, dividing $|z|^{2m} / {}_1\rho_0(1; \cdot; m) = |z|^{2m}$ by ${}_1^k F_0^j(1, \cdot; |z|^2) = |z|^{2j} / (1 - |z|^{2k})$ leaves a residual factor $|z|^{2(m - j)}$, giving $(1 - |z|^{2k}) |z|^{2(m - j)} \delta_{j, m \bmod k}$. Omitting $|z|^{2(m - j)}$ holds at $m = j$ (`susskindGlogower_kHypercatPhotonDist_self`), fails for every $m > j$ (e.g. $3/16 \ne 3/4$ at $k = 2, j = 0, m = 2, |z|^2 = 1/2$), and produces a non-summable sequence over $m \in \mathbb{N}$.
- **Lean counterexamples & repair** (`Papers/arxiv_1910_08180/StatisticalProperties.lean`):
  - Counterexamples: `susskindGlogower_kHypercatPhotonDist_ne_literal`, `not_summable_susskindGlogower_literal`.
  - Repair: `susskindGlogower_kHypercatPhotonDist`.

---

### 9. Canonical low-photon projector inflection point $z_c^2 = k - 1$

- **Compiled location**: Section III.B, Figure 1 caption (`GCS190910.tex:566`) and body text (`GCS190910.tex:578`).
- **Printed statement**: States $z_c^2 = k$ as the solution of $d^2 \Pi_k(\cdot, \cdot; x)/dx^2 = 0$ for canonical coherent states.
- **Note**: Since $\Pi_k(\cdot, \cdot; x) = e^{-x}\sum_{n=0}^{k-1} \frac{x^n}{n!}$, its second derivative for $k \ge 2$ is $e^{-x}\frac{x^{k-2}}{(k-1)!}(x - (k - 1))$, which vanishes on $(0, \infty)$ uniquely at $z_c^2 = k - 1$ (while at $x = k$ the second derivative is strictly positive; for $k = 1$, $\Pi_1''(x) = e^{-x} > 0$ has no zero).
- **Lean counterexamples & repair** (`Papers/arxiv_1910_08180/StatisticalProperties.lean`):
  - Counterexamples: `canonical_projectorSymbol_secondDeriv_at_k_pos`, `canonical_projectorSymbol_one_secondDeriv_pos`.
  - Exact inflection characterization: `canonical_projectorSymbol_secondDeriv_eq_zero_iff`.

---

### 10. Photon-moment formulas (Eqs. 34, 36–37, 39) and swapped captions in Figures 2–3

- **Compiled location**: Section III.B, Eqs. (34), (36)–(37), and (39) (`GCS190910.tex:586–589, 595–602, 662–665`), Figure 2 caption (`GCS190910.tex:610–611`), and Figure 3 caption (`GCS190910.tex:630–631`).
- **Discrepancies & repairs** (`Papers/arxiv_1910_08180/PhotonMomentsMandel.lean`, `Papers/arxiv_1910_08180/MandelParameter.lean`):
  1. **Unreduced index shift**: Eqs. (34), (36)–(37), and (39) write ${}_p^k F_q^{j+k-1}$ and ${}_p^k F_q^{j+2k-2}$ without modulo-$k$ reduction on $j$; omitting modulo-$k$ drops the leading $n = 0$ terms whenever $j \ge 1$ (counterexample at $k = 2, j = 1, x = 1$: `canonical_meanPhoton_ne_unreduced_shift`).
  2. **Non-canonical `(p, q)`**: Even with modulo-$k$ reduction, the shifted-normalization ratio formulas hold for canonical ($p = q = 0$) $k$-cats (`canonical_kHypercatMeanPhoton`, `canonical_kHypercatMandel`) and fail for general $(p, q)$ where differentiation multiplies Taylor coefficients by parameter ratios (counterexamples at Perelomov $SU(1,1)$, $s = 1, k = 1, j = 0, x = 1/2$: `perelomov_s1_meanPhoton_ne_shifted_ratio`, `perelomov_k1_mandel_ne_shifted_ratio`; general derivative identities: `kHypercatMeanPhoton_eq_mul_deriv_div`, `kHypercatMandel_eq_deriv_ratio`).
  3. **Swapped Figure 2 & Figure 3 captions**: The $k = 1$ Perelomov $SU(1,1)$ closed forms are swapped between the captions of Figs. 2 and 3; the true mean is $\frac{2s x}{1 - x}$ (`perelomov_k1_meanPhoton`) and standard deviation is $\sqrt{\frac{2s x}{(x - 1)^2}} = \frac{\sqrt{2s x}}{1 - x}$ (`perelomov_k1_photonStd`). Counterexamples: `perelomov_k1_meanPhoton_ne_fig2_caption` ($2s = 2, x = 1/3$ gives $1 \ne \sqrt{3/2}$) and `perelomov_k1_photonStd_ne_fig3_caption` ($2s = 6, x = 1/2$ gives $2\sqrt{3} \ne 6$).

---

### 11. Fano factor definition (Eq. 38)

- **Compiled location**: Section III.B, Eq. (38) (`GCS190910.tex:639–643`).
- **Printed statement**: Defines $\mathcal{Q} = \frac{\sigma_{\hat{n}}^2 - \langle \hat{n}\rangle}{\langle \hat{n}\rangle} = \mathcal{F} - 1$ alongside $\mathcal{F} = \langle \hat{n}^2\rangle / \langle \hat{n}\rangle$.
- **Note**: $\mathcal{Q} = \mathcal{F} - 1$ holds for the variance-to-mean Fano factor $\mathcal{F} = \sigma_{\hat{n}}^2 / \langle \hat{n}\rangle$; using $\langle \hat{n}^2\rangle / \langle \hat{n}\rangle$ yields $x + 1$ for canonical coherent states ($2 \ne 1$ at $x = 1$).
- **Lean counterexample & repair** (`Papers/arxiv_1910_08180/MandelParameter.lean`):
  - Counterexample: `canonical_k1_secondMoment_div_mean_ne_one`.
  - Repair: `kHypercatMandel_eq_fanoFactor_sub_one`, `canonical_k1_fanoFactor_mandel`.

---

### 12. Monotonicity criterion for Mandel parameter sign when $k \ge 2$

- **Compiled location**: Section III.B, items (1)–(2) following Eq. (39) (`GCS190910.tex:666–671`).
- **Printed statement**: States for $k$-hypercats generally that $f(nk + j) < f(nk + j - 1)$ yields $\mathcal{Q} > 0$ (super-Poissonian) and $f(nk + j - 1) < f(nk + j)$ yields $\mathcal{Q} < 0$ (sub-Poissonian), and writes $\mathcal{Q}(\alpha, \beta; k, 0; 0) = k - 1$.
- **Discrepancies & repairs**:
  1. For $k = 1$, monotonicity of $|f|$ globally determines the sign of $\mathcal{Q}$ (`nonlinearCoherent_mandel_pos_of_strictAnti`, `nonlinearCoherent_mandel_neg_of_strictMono`, `kHypercatMandel_one_zero_pos_of_strictAnti`, `kHypercatMandel_one_zero_neg_of_strictMono`, and the full confluent classification `confluent_k1_mandel_pos`, `confluent_k1_mandel_zero`, `confluent_k1_mandel_neg` in `Papers/arxiv_1910_08180/MonotoneMandel.lean`).
  2. For every $k \ge 2$, $\lim_{x \to 0^+} \mathcal{Q}(\alpha, \beta; k, 0; x) = k - 1 > 0$ (where at $x = 0$, $\langle \hat{n}\rangle = 0$ so $k - 1$ is the right limit rather than literal division at $x = 0$, while $\mathcal{Q}(\alpha, \beta; k, j; 0) = -1$ for $1 \le j < k$), independently of $f$'s monotonicity. Consequently, Susskind–Glogower ($f(m) = 1/\sqrt{m}$ strictly decreasing) has $\mathcal{Q} = -191/255 < 0$ at $k = 2, j = 1, x = 1/4$; Dual Susskind–Glogower ($f(m) = \sqrt{m}$ strictly increasing) has $\mathcal{Q} > 0$ at $k = 2, j = 0, x = 1/2$; and for every $k \ge 2$ the confluent sub-Poissonian family ($0 < b < a$) has $\mathcal{Q} > 0$ on $(0, \delta)$ when $j = 0$, while for $j \ge 1$ every confluent family has $\mathcal{Q} < 0$ on $(0, \delta)$.
- **Lean counterexamples** (`Papers/arxiv_1910_08180/MandelParameter.lean`, `Papers/arxiv_1910_08180/MonotoneMandel.lean`):
  - `susskindGlogower_k2_j1_strictAnti_and_mandel_neg`, `dualSG_k2_j0_strictMono_and_mandel_pos`, `exists_pos_confluent_sub_mandel_pos_of_k_ge_two`, `exists_pos_confluent_super_mandel_neg_of_k_ge_two`.
  - Small-$x$ limits: `tendsto_kHypercatMandel_zero_nhdsGT_zero`, `kHypercatMandel_at_zero_of_pos`, `tendsto_kHypercatMandel_pos_nhdsGT_zero`.

---

### 13. Relative phase in Corollary 5 (Eq. 46)

- **Compiled location**: Section III.D, Corollary 5, Eq. (46) (`GCS190910.tex:763–769`).
- **Printed statement**: Expresses $|n\rangle$ directly as the discrete circle superposition of truncated HCS at $k = N + 1$ without a phase factor.
- **Note**: Because $|z;\alpha,\beta\rangle_N$ carries $z^n / f(n)!$ while ${}_p^{N+1} F_q^n(\alpha, \beta; |z|^2)_N$ uses $|z|^n / |f(n)!|$, the discrete circle sum at $k = N + 1$ evaluates to $(z / |z|)^n (|f(n)!| / f(n)!) |n\rangle$. It agrees literally with $|n\rangle$ when $z > 0$ and all deformation ratios are positive, whereas for $SU(2)$ Barut–Girardello at spin $s = 1/2$ ($N = 1, \beta = (-1), z = 1, n = 1$) it equals $-i|1\rangle \ne |1\rangle$.
- **Lean counterexample & repairs** (`Papers/arxiv_1910_08180/TruncatedHypercats.lean`):
  - Counterexample: `discrete_circle_su2_spin_half_eq_neg_I_smul`.
  - Repairs: `discreteCircleSuperposition_eq_phase_smul_truncFockKet`, `truncFockKet_eq_discrete_circle`, `discrete_circle_eq_truncFockKet_of_pos_real`.

---

### 14. Appendix C normal-ordered variance vs. true $\hat{n}_f$ variance

- **Compiled location**: Appendix C, Eqs. (C1)–(C3) (`GCS190910.tex:1004–1019`).
- **Printed statement**: States Eq. (C1) without excluding $x = 0$ for $j \ge 1$, and computes $\sigma_{\hat{n}_f}$ (Eq. C2) and $\mathcal{Q}_f$ (Eq. C3) from $\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle + \langle \hat{n}_f\rangle - \langle \hat{n}_f\rangle^2$ (as in the canonical identity $\hat{n}^2 = \hat{a}^{\dagger 2}\hat{a}^2 + \hat{n}$).
- **Note**: Because $\hat{a}_f$ and $\hat{a}_f^\dagger$ generally do not satisfy $[\hat{a}_f, \hat{a}_f^\dagger] = 1$, $\langle \hat{n}_f^2\rangle$ differs from $\langle \hat{a}_f^{\dagger 2}\hat{a}_f^2\rangle + \langle \hat{n}_f\rangle$. For Susskind–Glogower ($p = 1, q = 0, \alpha = (1)$) at $k = 3, j = 2, x = 1/2$ ($z = 1/\sqrt{2}$), $\hat{n}_f|n\rangle = |n\rangle$ for all $n \ge 1$, so the true variance on the $(k=3, j=2)$ state is $0$ (and Mandel parameter $-1$), whereas Appendix C's normal-ordered formula gives variance $1$ (and Mandel parameter $0$). Additionally, Eq. (C1) requires $x \ne 0$ when $j \ge 1$ (at $x = 0$, $\langle j|\hat{n}_f|j\rangle = j|f(j)|^2$ rather than $0$).
- **Lean counterexamples & repairs** (`Papers/arxiv_1910_08180/NonlinearNumberStatistics.lean`):
  - Counterexamples: `susskindGlogower_k3_j2_nlVar_ne_normOrdered`, `susskindGlogower_k3_j2_fNumberOp_var_ne_normOrdered`.
  - Exact Hilbert-space operator expectations and normal-ordered formulas: `inner_fNumberOp_kHypercat`, `norm_sq_fNumberOp_kHypercat`, `norm_sq_pMapPow_two_fAnnihilationOp_kHypercat`, `kHypercatNLMean_at_zero`, `kHypercatNLMean_eq_shifted_ratio`, `kHypercatNLNormOrderedVar_eq_literal`.

## Source & Attribution

- **Title**: *Quantum statistical properties of multiphoton hypergeometric coherent states and the discrete circle representation*
- **Author(s)**: Sama Arjika, Manuel Calixto, Julio Guerrero
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1910.08180v1 (`arXiv:1910.08180v1`); DOI: https://doi.org/10.1063/1.5099683; J. Math. Phys. 60, 103506 (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all mathematical definitions, constructions, propositions, corollaries, tables (Tables I–II), and analytical arguments in Sections I–IV and Appendices A–C of `GCS190910.tex` (`arXiv:1910.08180v1`), together with the exact analytical characterizations, limits, inflection points, and variance orderings underlying Figures 1–6, under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Decimal numerical plot approximations and rendered contour-plot visuals (such as $\sigma_{1,3} \simeq 1.32$, $\sigma_{3,1} \simeq 0.75$, $|z_{\mathrm{max}}|^2 \approx \nu k$, and $3\sigma$ component-count estimates) are outside scope. All declarations live strictly in `namespace Papers.arxiv_1910_08180` across the 16 modules under `Papers/arxiv_1910_08180/`.

Several compiled displays in `arXiv:1910.08180v1` omit domain restrictions, index reductions, prefactors, or $k = 1$ hypotheses; each discrepancy is documented with a compiling Lean 4 counterexample and its amended theorem in `## Formalization Notes`.

---

## Module Map

| Module | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv_1910_08180/FockSpace.lean` | `BosonicFockSpace := lp (fun _ : ℕ ↦ ℂ) 2`, number kets `fockKet`, `deformedFactorial`, `LinearPMap` composition/powers (`pMapMul`, `pMapPow`), maximal-domain unbounded $f$-oscillator operators `fAnnihilationOp`, `fCreationOp` (with exact Hilbert-space adjoint identity `(fAnnihilationOp f).adjoint = fCreationOp f`), `fNumberOp`, `fHamiltonian` (Eq. 1). |
| `Papers/arxiv_1910_08180/NonlinearOscillator.lean` | Nonlinear $f$-coherent states `nonlinearCoherentState` (Eq. 2), Barut–Girardello eigenstate properties for $\hat{a}_f^k$, dual exponential creation series (Eq. 12), hypergeometric deformations `hypergeomDeformation` and `genHypergeomSeries` / `genHypergeomReal` (Eqs. 4–6), bridge to `Complex.regularizedHGFun`, interior and boundary convergence theorems, overlap identity (Eq. 8), norm continuity, and unit-circle boundary divergence counterexample. |
| `Papers/arxiv_1910_08180/MomentProblemExamples.lean` | Polar-coordinate planar Lebesgue framework and forward/converse Klauder–Penson resolution-of-the-identity theorems on `BosonicFockSpace` from nonnegative radial moment weights (Section II.A, Eqs. 9–10). |
| `Papers/arxiv_1910_08180/MomentWeightExamples.lean` | Explicit moment densities and unconditional planar resolutions of the identity for Canonical (Gaussian), Perelomov $SU(1,1)$ (Beta, $s > 1/2$), Barut–Girardello $SU(1,1)$ (Macdonald $K_{2s-1}$, $s > 0$), and Confluent (${}_1 F_1$, Beta–Gamma Mellin convolution, $0 < b < a$) coherent states (Section II.A, Eqs. 9–11 & Table I), plus impossibility counterexamples for Susskind–Glogower and negative-Hankel confluent parameters. |
| `Papers/arxiv_1910_08180/TruncatedCoherentStates.lean` | Finite-dimensional `TruncatedFockSpace N`, sign-compensated truncated hypergeometric polynomials (Eq. 19), Pochhammer sign identities and counterexample, Proposition 1 exact residual, upper bounds, $N \to \infty$ convergence, mixed-parameter sharpness counterexample, and Eqs. (20)–(21) & Table II $SU(2)$ Barut–Girardello & Perelomov spin-$s$ coherent states. |
| `Papers/arxiv_1910_08180/TruncatedHypercats.lean` | Section III.D truncated $k$-hypercats `truncHypergeomKHypercat` (Eqs. 41–42), mutual orthonormality, Proposition 4 discrete superposition identity (Eqs. 43–45), and Corollary 5 exact discrete circle representation (Eq. 46) with phase analysis and spin-$1/2$ counterexample. |
| `Papers/arxiv_1910_08180/HypergeomSpecializations.lean` | Section II.A Eq. (7) canonical creation-series criterion, Subsections II.A.1–II.A.3 (Eqs. 13–18) & Table I realizations ($SU(1,1)$ BG & Perelomov, Susskind–Glogower partial isometry & dual $I_0$ states, canonical & dual inverse bosonic states, inverse bosonic divergence, hydrogen-like spectrum), and Appendix A (Eqs. A1–A2) `CircleHilbertSpace`, unitary Louisell–Newton $E(2)$ operators, and Pegg–Barnett phase states. |
| `Papers/arxiv_1910_08180/KHypercatStates.lean` | Section III.A circulant Gram matrix & DFT diagonalization (Eqs. 22, 25–27), Proposition 2 $k$-hypercat states (Eqs. 23–24), mutual orthonormality, overlap formula (Eq. 28), and complete $z^k$-eigenspace basis characterization for $\hat{a}_f^k$. |
| `Papers/arxiv_1910_08180/KHypercatCircle.lean` | Pointwise Parseval kernel identity, planar $k$-hypercat resolution of the identity (Eq. 29), and Section III.C Proposition 3 continuous circle representation of number kets $|n\rangle$ via Bochner integrals on `BosonicFockSpace` (Eqs. 3 and 40). |
| `Papers/arxiv_1910_08180/KHypercatAppendixB.lean` | Appendix B Gauss multiplication reductions (Eqs. B1–B6) and exact Section III.A specializations for Canonical (Eq. 30 & $k=2$ $\cosh$/$\sinh$), Perelomov $SU(1,1)$ (Eq. 31 & $k=2, j=1$), and Susskind–Glogower (Eq. 32) normalizations with missing-prefactor counterexamples. |
| `Papers/arxiv_1910_08180/StatisticalProperties.lean` | Section III.B photon-number distributions (Eq. 33), Susskind–Glogower repair & counterexamples, small-amplitude number-state convergence, low-photon projector $\Pi_k$ and exact inflection points $z_c^2$ (Figure 1; Canonical $k-1$ and Perelomov $(k-1)/(k+2s-2)$). |
| `Papers/arxiv_1910_08180/PhotonMomentsMandel.lean` | Linear photon moments $\langle \hat{n}\rangle$, $\langle \hat{n}^2\rangle$, second factorial moment, variance $\sigma_{\hat{n}}^2$, standard deviation $\sigma_{\hat{n}}$, Fock-space `numberOp` bridges, log-derivative identities, canonical shifted-index formulas (Eqs. 34–37), and Figure 2–3 caption repairs. |
| `Papers/arxiv_1910_08180/MandelParameter.lean` | Section III.B Fano factor (Eq. 38 repair), Mandel parameter $\mathcal{Q}$ (Eq. 39), small-$x$ limits ($k-1$ at $j=0$, $-1$ at $j \ge 1$), large-$x$ Poissonian asymptotics, and $k \ge 2$ monotonicity counterexamples. |
| `Papers/arxiv_1910_08180/MonotoneMandel.lean` | Folded binomial Cauchy-product kernel proving the global $k = 1$ monotonicity criteria (Section III.B items (1)–(2) following Eq. 39) for general nonlinear $f$-coherent states and $1$-hypercats, full confluent ${}_1 F_1$ classification ($\alpha < \beta$, $\alpha = \beta$, $\alpha > \beta$, Figure 4), small-amplitude $k \ge 2$ sign reversals (Figure 5), and explicit `BosonicFockSpace` domain witness. |
| `Papers/arxiv_1910_08180/NonlinearNumberStatistics.lean` | Appendix C deformed number-operator $\hat{n}_f$ moments on `BosonicFockSpace`, shifted-index identities (Eq. C1), normal-ordered variance/Mandel formulas (Eqs. C2–C3), and Susskind–Glogower $k=3, j=2$ counterexample separating true `fNumberOp` variance from normal-ordered formulas. |
| `Papers/arxiv_1910_08180/KerrDispersion.lean` | Section IV Kerr Hamiltonian and unitary evolution (Eq. 47), fractional revivals at $t_k = \tau/k$ (Eqs. 48–49), generalized Husimi $Q$-function (Eq. 50), quadratic Gauss sum decomposition (Eq. 51) across odd $k$, $4 \mid k$, and $2 \mid k \land 4 \nmid k$ via `PaperLib.NumberTheory.GaussSum.ModulusNorm`, $k = 1, 2, 6$ cases, and confluent radial variance ordering $\sigma_{3,1}^2 < \sigma_{1,1}^2 = 1 < \sigma_{1,3}^2$. |
