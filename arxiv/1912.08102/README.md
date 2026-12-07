# Turing Patterns in a Diffusive Holling–Tanner Predator-Prey Model with an Alternative Food Source for the Predator (`arXiv:1912.08102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory of the temporal and spatio-temporal modified
Holling–Tanner predator-prey model with an alternative food source (`arXiv:1912.08102v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX
source `DMHT_preprint.tex` of `arXiv:1912.08102v1` (Claudio Arancibia-Ibarra, Michael Bode,
José Flores, Graeme Pettet, and Peter van Heijster, *"Turing patterns in a diffusive
Holling–Tanner predator-prey model with an alternative food source for the predator"*, 2019). Each
item is accompanied by a compiling Lean 4 counterexample or witness satisfying all standing
ecological assumptions of the paper ($r, s, h, K, q, a, c, D_1, D_2 > 0$ and $a < K$, i.e.
$0 < A < 1$ and $C, Q, S, d > 0$) together with the amended theorem.

---

### 1. Nondimensional Predation Parameter $Q$ (`DMHT_preprint.tex`, Section 2 `model`, `DMHT_preprint.tex:69`)

* **Compiled source statement (`arXiv:1912.08102v1`)**: Section 2 (`model`,
  `DMHT_preprint.tex:69`) introduces dimensionless variables $u := N / K$, $v := P / (h K)$,
  $S := s / r$, $C := c / (h K)$, $A := a / K$, $Q := q h / (K r)$, $\tau := r t$,
  $x := X \sqrt{r / D_1}$, and $d := D_2 / D_1$ to transform the one-dimensional version of
  Eq. `(1)` (`eq01`, `DMHT_preprint.tex:54`) into Eq. `(2)` (`eq03`, `DMHT_preprint.tex:70`).
* **Note**: Substituting $N = K u$, $P = h K v$, and $\tau = r t$ into the predation term of
  Eq. `(1)` (`eq01`) yields
  $$\frac{1}{r K}\,\frac{q N P}{N + a} = \frac{1}{r K}\,\frac{q (K u)(h K v)}{K(u + A)} = \frac{q h}{r}\,\frac{u v}{u + A},$$
  so the dimensionless coefficient required to obtain Eq. `(2)` (`eq03`) is $Q = q h / r$ rather
  than $Q = q h / (K r)$ whenever $K \neq 1$.
* **Lean counterexample and amended statements**:
  * Counterexample: `Papers.arxiv_1912_08102.erratum_nondimensional_Q_formula`
    (`Papers/arxiv_1912_08102/TuringPatterns.lean`) exhibits positive parameters
    $(r, s, h, K, q, a, c, D_1, D_2) = (1, 1, 1, 2, 1, 1, 1, 1, 5)$ with $0 < a < K$ and a global
    strictly positive classical solution of Eq. `(1)` (`eq01`) on $\mathbb{R} \times \mathbb{R}^1$
    whose rescaled fields fail Eq. `(2)` (`eq03`) under $Q = q h / (K r) = 1/2$ and satisfy
    Eq. `(2)` under $Q = q h / r = 1$.
  * Amended theorems: `Papers.arxiv_1912_08102.isNondimensionalHTSol_rescale_on_iff` (arbitrary
    time domain $I \subseteq \mathbb{R}$),
    `Papers.arxiv_1912_08102.isNondimensionalHTSol_rescale_Ici_zero_iff` ($t \ge 0$ / $\tau \ge 0$,
    matching `DMHT_preprint.tex:76`), and
    `Papers.arxiv_1912_08102.isNondimensionalHTSol_rescale_iff` ($\mathbb{R}$) prove the exact
    equivalence between classical solutions of Eq. `(1)` and Eq. `(2)` under $Q = q h / r$.

---

### 2. Reversed $H_2$ Sign for Equilibrium $(0, C)$ (`DMHT_preprint.tex`, Section 2 `model`, `DMHT_preprint.tex:88`)

* **Compiled source statement (`arXiv:1912.08102v1`)**: Section 2 (`model`,
  `DMHT_preprint.tex:88`) states: *"If $H_2 < 0$, then the equilibrium point $(0, C)$ is a saddle
  point, the equilibrium point is a saddle node if $H_2 = 0$, and the equilibrium point is a stable
  node if $H_2 > 0$."*
* **Note**: At $(0, C)$, the Jacobian matrix of Eq. `(3)` (`ODEeq03`, `DMHT_preprint.tex:77`) is
  lower-triangular with diagonal entries $W_u(0, C) = 1 - Q C / A = H_2 / A$ and
  $Z_v(0, C) = -S < 0$, so $\mathrm{tr}\,J(0, C) = H_2 / A - S$ and
  $\det J(0, C) = -S H_2 / A$. Consequently, the strict sign cases on `DMHT_preprint.tex:88` are
  transposed relative to `DMHT_preprint.tex:115-119` and Subsection 3.2 (`epC`,
  `DMHT_preprint.tex:270`) of the same manuscript: when $H_2 < 0$, both eigenvalues are negative
  and $(0, C)$ is locally asymptotically stable, whereas when $H_2 > 0$, $\det J(0, C) < 0$ and
  $(0, C)$ is a hyperbolic saddle point (not Lyapunov stable).
* **Lean counterexamples and amended statements**:
  * Counterexamples: `Papers.arxiv_1912_08102.erratum_predatorOnly_htH2_neg_not_saddle` (at
    $(A, C, Q, S) = (3/20, 7/25, 23/40, 13/50)$ with $0 < A < 1$ and $H_2 = -11/1000 < 0$) and
    `Papers.arxiv_1912_08102.erratum_predatorOnly_htH2_pos_not_stable` (at
    $(A, C, Q, S) = (3/20, 7/25, 1/2, 27/100)$ with $0 < A < 1$ and $H_2 = 1/100 > 0$) in
    `Papers/arxiv_1912_08102/TemporalModel.lean`.
  * Amended theorems:
    `Papers.arxiv_1912_08102.isLocallyAsymptoticallyStable_htVectorField_predatorOnly_of_htH2_neg`,
    `Papers.arxiv_1912_08102.htJacobian_predatorOnly_det_eq_zero_of_htH2_eq_zero`, and
    `Papers.arxiv_1912_08102.not_isLyapunovStable_htVectorField_predatorOnly_of_htH2_pos`.

---

### 3. Saddle-Node Coalescence Along $\Delta = 0$ in Table 1 (`T01`, `DMHT_preprint.tex:100`)

* **Compiled source statement (`arXiv:1912.08102v1`)**: The second block of Table 1 (`T01`,
  `DMHT_preprint.tex:100`), for $H_1 > 0$, $H_2 < 0$, and $\Delta = 0$ (where $P_1 = P_2 \in \Phi$),
  lists $P_2$ as *"stable if $S > \frac{Q H_1}{H_1 + 2 A}$"*.
* **Note**: When $\Delta = 0$, $\det J(P_2) = 0$ and $P_1 = P_2 = (u^*, u^* + C)$
  ($u^* = H_1 / 2 > 0$) is a non-hyperbolic saddle-node equilibrium (as noted on
  `DMHT_preprint.tex:119`). While $S > \frac{Q H_1}{H_1 + 2 A}$ characterizes
  $\mathrm{tr}\,J(P_2) < 0$ (negativity of the single nonzero eigenvalue, producing one attracting
  parabolic sector), the quadratic prey drift $-\frac{u (u - u^*)^2}{u + A} < 0$ along
  $v \ge u + C$ drives trajectories initialized at $(u^* - \eta, u^* - \eta + C)$ ($0 < \eta < u^*$)
  monotonically away from $P_2$, so $P_2$ is not Lyapunov stable for any $S > 0$.
* **Lean counterexample and amended statement**:
  * Counterexample: `Papers.arxiv_1912_08102.erratum_table1_row2_saddleNode_not_stable`
    (`Papers/arxiv_1912_08102/CoexistenceStability.lean`) verifies at
    $(A, C, Q, S) = (3/20, 289/800, 1/2, 1)$ that $0 < A < 1$, $H_1 > 0$, $H_2 < 0$, $\Delta = 0$,
    and $S > \frac{Q H_1}{H_1 + 2 A} = 7/26$, while `¬ ODE.IsLyapunovStable` holds at $P_2$.
  * Amended theorem: `Papers.arxiv_1912_08102.htTable1_row2_repaired` proves both the exact
    trace-sign threshold $\mathrm{tr}\,J(P_2) < 0 \iff S > \frac{Q H_1}{H_1 + 2 A}$ with
    $\det J(P_2) = 0$ and unconditional failure of Lyapunov stability for all $S > 0$.

---

### 4. Dispersion Regions in Table 2 (`T02`) and Figure 2 (`F02`, `DMHT_preprint.tex:190-205`)

* **Compiled source statements (`arXiv:1912.08102v1`)**:
  1. Table 2 (`T02`, `DMHT_preprint.tex:190-198`) defines $\lambda_0 = \mathrm{Re}(\lambda(0))$
     and $\lambda_d = \max(\mathrm{Re}(\lambda(k)))$ in its caption, while listing $\lambda_0 > 0$
     and $\lambda_d < 0$ in rows `(v)` and `(vi)`.
  2. Table 2 (`T02`) row `(i)` specifies $P_1 \in \Phi$ ($H_2 < 0$), whereas Figure 2 (`F02`,
     `DMHT_preprint.tex:203`) lists $(Q, S) = (0.5, 0.27)$ at $(A, C, d) = (0.15, 0.28, 5)$ for
     case `(i)`.
  3. The caption of Figure 2 (`F02`, `DMHT_preprint.tex:203`) states for
     `(A, C, d) = (0.15, 0.28, 5)` that *"(vi) if $Q = 0.51$ and $S = 0.18$ then $P_2$ is unstable
     without a limit cycle in the ODE system and unstable in the PDE system."*
* **Note**:
  1. Since $k = 0$ belongs to the wavenumber domain, $\sup_{k} \mathrm{Re}(\lambda_+(k)) \ge
     \mathrm{Re}(\lambda_+(0)) = \lambda_0$, so $\lambda_0 > 0$ and
     $\sup_k \mathrm{Re}(\lambda_+(k)) < 0$ cannot hold simultaneously; rows `(v)` and `(vi)` instead
     correspond to positivity of the quadratic $\beta(k^2) > 0$ for all $k \ge 0$ (absence of
     positive-wavenumber Turing instability while $\lambda_0 > 0$).
  2. At $(A, C) = (0.15, 0.28)$, Figure 2's choice $Q = 0.5$ has $H_2 = 0.15 - 0.14 = 0.01 > 0$,
     placing $P_1$ outside $\Phi$ ($u_1 < 0$), whereas Table 2 row `(i)` requires $P_1 \in \Phi$
     (witnessed e.g. at $Q_1 = 0.55$, $H_2 = -0.004 < 0$); both parameter points satisfy
     $\lambda_0 < 0$ and $\mathrm{Re}(\lambda_+(k^2)) < 0$ for all $k \in \mathbb{R}$.
  3. At $(A, C, d, Q, S) = (0.15, 0.28, 5, 0.51, 0.18)$, $\Delta = (19/50)^2$ and
     $P_2 = (0.36, 0.64)$ has $\mathrm{tr}\,J(P_2) = -3/34 < 0$ and $\det J(P_2) = 513/10625 > 0$
     ($\lambda_0 = -3/68 < 0$), so $P_2$ is locally asymptotically stable in the ODE and satisfies
     $\mathrm{Re}(\lambda_+(k)) < 0$ for all $k \in \mathbb{R}$. By contrast, Figure 6's (`F06`)
     bottom-panel choice $(Q, S) = (0.53, 0.085)$ (`DMHT_preprint.tex:251`) satisfies $\lambda_0 > 0$,
     $P_1 \notin \Phi$, and $\beta(k^2) > 0$ for all $k \ge 0$.
* **Lean counterexamples and amended statements**:
  * Counterexamples: `Papers.arxiv_1912_08102.erratum_table2_sup_dispersionRe_ge_lambda0` and
    `Papers.arxiv_1912_08102.erratum_fig2_case_vi_stable`
    (`Papers/arxiv_1912_08102/TuringPatterns.lean`).
  * Regime witnesses: `Papers.arxiv_1912_08102.htTable2_region_i_witness` (certifying both
    $Q_1 = 0.55$ with $P_1 \in \Phi$ and $Q_0 = 0.5$ with $P_1 \notin \Phi$),
    `Papers.arxiv_1912_08102.htTable2_region_iii_witness`,
    `Papers.arxiv_1912_08102.htTable2_region_iv_witness`,
    `Papers.arxiv_1912_08102.htTable2_region_v_witness`, and
    `Papers.arxiv_1912_08102.htTable2_region_vi_fig6_witness`.

---

### 5. Dispersion Spectrum at $(0, C)$ in Figure 8 (`epC`, `F08`, `DMHT_preprint.tex:270-277`)

* **Compiled source statement (`arXiv:1912.08102v1`)**: At $(A, C, d) = (0.15, 0.28, 5)$, Figure 8
  (`F08`, `DMHT_preprint.tex:276`) and Subsection 3.2 (`epC`, `DMHT_preprint.tex:270`) state that at
  `(α)` $(Q, S) = (0.5, 0.0701)$, $(0, C)$ is unstable with respect to small wavenumbers and
  wavenumbers near a secondary peak $\lambda_d^\alpha$, and at `(β)` $(Q, S) = (0.55, 0.0701)$,
  $(0, C)$ is unstable with respect to small wavenumbers.
* **Note**: Since $J(0, C)$ is lower-triangular with diagonal entries $H_2 / A$ and $-S$, the exact
  dispersion roots at squared wavenumber $k^2$ are $H_2 / A - k^2$ and $-S - d k^2$. Thus:
  1. For `(β)` $(Q = 0.55)$, $H_2 = A - Q C = 0.15 - 0.154 = -0.004 < 0$, so both eigenvalues are
     strictly negative for all $k \in \mathbb{R}$ and $(0, C)$ is stable in both the ODE and PDE.
  2. For `(α)` $(Q = 0.5)$, $H_2 = 0.01 > 0$ and $\mathrm{Re}(\lambda_+(k^2)) > 0 \iff k^2 <
     H_2 / A = 1 / 15$, which is strictly monotone decreasing in $k^2$ with a single connected
     unstable interval $[0, 1/\sqrt{15})$ and no detached secondary peak.
* **Lean certification**: `Papers.arxiv_1912_08102.erratum_fig8_predatorOnly_dispersion`
  (`Papers/arxiv_1912_08102/TuringPatterns.lean`), deduced from
  `isDispersionRoot_htPredatorOnly_iff`, `htPredatorOnly_dispersion_neg_of_htH2_neg`, and
  `htPredatorOnly_dispersion_pos_iff_of_htH2_pos`.

---

### 6. Prey-Axis Boundary Condition in Region IV (`DMHT_preprint.tex`, Section 2 `model`, `DMHT_preprint.tex:118`)

* **Compiled source statement (`arXiv:1912.08102v1`)**: Region IV ($\Delta < 0$,
  `DMHT_preprint.tex:118`) states that *"all trajectories with initial conditions in the first
  quadrant go to $(0, C)$ and hence the prey goes extinct."*
* **Note**: By Kolmogorov invariance of the coordinate axes, the prey axis $\{v = 0, u \ge 0\}$
  inside the closed first quadrant $\mathbb{R}_{\ge 0}^2$ is positively invariant. Any trajectory
  initiated at $(u_0, 0)$ with $u_0 > 0$ satisfies $v(\tau) \equiv 0$ and $u' = u(1 - u)$, so it
  converges to $(1, 0) \neq (0, C)$. Thus global attraction to $(0, C)$ holds on the
  predator-positive half-quadrant $\{(u, v) \in \mathbb{R}^2 \mid u \ge 0,\, v > 0\}$.
* **Lean theorems and sharp boundary witness**:
  * Global convergence and stability on $\{z \in \mathbb{R}^2 \mid 0 \le z.1 \land 0 < z.2\}$:
    `Papers.arxiv_1912_08102.tendsto_predatorOnly_of_no_coexistence`,
    `Papers.arxiv_1912_08102.tendsto_predatorOnly_of_htDelta_neg`,
    `Papers.arxiv_1912_08102.tendsto_predatorOnly_of_strong_predation`, and
    `Papers.arxiv_1912_08102.isGloballyAsymptoticallyStableIn_predatorOnly_of_no_coexistence`.
  * Sharpness witness at $v_0 = 0$: `Papers.arxiv_1912_08102.htRegionIV_predatorZero_tendsto_preyOnly`
    exhibits $(A, C, Q, S) = (3/20, 1, 1/2, 1)$ with $\Delta < 0$ and initial condition
    $(1/2, 0) \in \mathbb{R}_{\ge 0}^2$ converging to $(1, 0) \neq (0, C)$.

## Source & Attribution

* **Title**: Turing patterns in a diffusive Holling–Tanner predator-prey model with an alternative
  food source for the predator
* **Authors**: Claudio Arancibia-Ibarra, Michael Bode, José Flores, Graeme Pettet, and
  Peter van Heijster
* **Copyright**: Copyright © 2019 Claudio Arancibia-Ibarra, Michael Bode, José Flores,
  Graeme Pettet, and Peter van Heijster (retained under the Creative Commons license below)
* **Source**: https://arxiv.org/abs/1912.08102 (formalized version: `arXiv:1912.08102v1`,
  2019-12-14)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1912_08102/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:1912.08102v1` by translating its mathematical definitions, statements, and proofs into
  Lean 4 (with statement discrepancies documented in `## Formalization Notes`). No endorsement by,
  or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All analytical results in Sections 1–4 of `arXiv:1912.08102v1` are proved in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, `megatheorem`
axioms, or open-conjecture hypotheses:

* **Formalized analytical content**:
  * Smoothness of the dimensional reaction vector field Eq. `(1)` (`eq01`,
    `DMHT_preprint.tex:54`) across $N = 0$ for $c > 0$, classical reaction-diffusion PDE solutions
    on $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`), 1D second-derivative reduction Eq. `(2)`
    (`eq03`, `DMHT_preprint.tex:70`), spatially homogeneous ODE–PDE equivalence, and exact
    nondimensionalization (`Q = q h / r`) on arbitrary time intervals (`Set.Ici 0`, `Set.univ`,
    and general `I : Set ℝ`).
  * Kolmogorov invariance of the axes, nonnegative first quadrant $\mathbb{R}_{\ge 0}^2$, open
    positive quadrant $\mathbb{R}_{> 0}^2$, and compact box $\Phi = [0, 1] \times [0, 1 + C]$
    (`phi`, Eq. `(5)`, `DMHT_preprint.tex:89`); global forward existence and uniqueness on
    $[0, \infty)$; and global asymptotic attraction $\mathrm{infDist}(x(\tau), \Phi) \to 0$ as
    $\tau \to \infty$ for all trajectories initiated in $\mathbb{R}_{\ge 0}^2$.
  * Complete nullcline and equilibrium classification (`ODEeq03` Eq. `(3)` @
    `DMHT_preprint.tex:77`, `delta` Eq. `(4)` @ `DMHT_preprint.tex:84`), nonlinear local asymptotic
    stability and Lyapunov instability of $(0, 0)$, $(1, 0)$, $(0, C)$, $P_1$, and $P_2$ across all
    seven parameter sign regimes of $(H_1, H_2, \Delta)$ in Table 1 (`T01`,
    `DMHT_preprint.tex:92-111`), Bogdanov–Takens and Hopf eigenvalue loci, full Region IV / Row 5
    global prey extinction to $(0, C)$ for all predator-positive initial states $u_0 \ge 0, v_0 > 0$
    (`tendsto_predatorOnly_of_no_coexistence`, `tendsto_predatorOnly_of_htDelta_neg`,
    `tendsto_predatorOnly_of_strong_predation`,
    `isGloballyAsymptoticallyStableIn_predatorOnly_of_no_coexistence`, and the sharp
    $v_0 = 0$ witness `htRegionIV_predatorZero_tendsto_preyOnly`), and boundary singularity / unique
    coexistence comparison at $C = 0$ (`con`, `DMHT_preprint.tex:327-337`).
  * General two-species reaction-diffusion linear dispersion and Turing instability theory on
    $\mathbb{R}^N$ (`PaperLib/Analysis/PDE/TuringInstability.lean`, Section 3 `stem`: Eq. `(6)`
    `GENPDE` @ `DMHT_preprint.tex:135`, Eq. `(7)` `ODE` @ `DMHT_preprint.tex:142`, Eq. `(8)`
    `lambda` @ `DMHT_preprint.tex:150`, Eq. `(9)` `PDE` @ `DMHT_preprint.tex:154`), 1D/2D
    Euclidean and bounded zero-flux Neumann cosine eigenmodes (`2Dp2`,
    `DMHT_preprint.tex:215`), explicit Turing conditions Eq. `(10)` (`p2ODE1`,
    `DMHT_preprint.tex:161`) and Eq. `(11)` (`p2PDE1`, `DMHT_preprint.tex:165`) at $P_2$,
    non-Turing property of $P_1$, concrete intended-domain verification on the flagship Region
    `(ii)` parameters $(A, C, d, Q, S) = (0.15, 0.28, 5, 0.575, 0.26)$, Table 2 (`T02`,
    `DMHT_preprint.tex:197`) / Figure 2 (`F02`, `DMHT_preprint.tex:204`) dispersion regime
    witnesses (`(i)`–`(vi)`), and impossibility of Turing instability together with the closed-form
    all-wavenumber dispersion spectrum at $(0, C)$ (`epC`, `DMHT_preprint.tex:269`; Figure 8 `F08`,
    `DMHT_preprint.tex:276`).
* **Numerical simulations outside formalization scope**:
  * Numerical bifurcation curves and phase-plane basin plots generated with `MATCONT` and `ode45`
    (such as the numerical homoclinic curve `Hom` in Figure 1 `F01`, `DMHT_preprint.tex:127`),
    1D/2D numerical PDE integrations computed with `PDEPE` and finite-difference Euler time-stepping
    in Subsubsections 3.1.1 (`2Dp2`, initial data Eq. `(12)` `ic` @ `DMHT_preprint.tex:208`,
    Figures 3–7 `F03`–`F07` @ `DMHT_preprint.tex:221-266`) and 3.2.1 (initial data Eq. `(13)`
    `icc` @ `DMHT_preprint.tex:281`, Figures 9–10 `F09`–`F10` @ `DMHT_preprint.tex:297-308`),
    empirical Boreal Forest abundance maps (Figure 12 `F12`, `DMHT_preprint.tex:333`), and
    numerical travelling-wave profiles left as future analytical work in Section 4 (`con`,
    Figure 13 `F13`, `DMHT_preprint.tex:344`; $C = 0$ simulations in Figure 11 `F11`,
    `DMHT_preprint.tex:324`) are numerical illustrations; their analytical parameter regimes,
    equilibria, Neumann modes, and linear dispersion properties are formalized.

## Module Mapping

| Paper section & TeX labels | Module | Main contents |
|:--- |:--- |:--- |
| §3 `stem` (`GENPDE`, `ODE`, `lambda`, `PDE`; `DMHT_preprint.tex:132-158`) | `PaperLib/Analysis/PDE/TuringInstability.lean` | Planar repelling instability, `IsTwoSpeciesRDSol`, 1D/2D/Neumann cosine eigenmodes, dispersion roots, `IsTuringUnstable`, unstable wavenumber band $(k_1, k_2)$ |
| §1 (`eq01` @ `54`) & §2 `model` (`eq03`, `ODEeq03`, `delta`, `phi`, `T01`; `DMHT_preprint.tex:68-120`) | `Papers/arxiv_1912_08102/TemporalModel.lean` | Reaction smoothness across $N = 0$, Kolmogorov invariance, global forward ODE well-posedness, global attraction to $\Phi$, equilibria, Jacobians, boundary and $P_1$/$P_2$ stability |
| §2 `model` (`T01`, `F01`; `DMHT_preprint.tex:92-128`) & §4 `con` (`F11`; `DMHT_preprint.tex:312-346`) | `Papers/arxiv_1912_08102/CoexistenceStability.lean` | Seven-way sign partition of $(H_1, H_2, \Delta)$, nonlinear stability/instability across Table 1, saddle-node / Bogdanov–Takens / Hopf loci, full Region IV extinction, $C = 0$ comparison |
| §1–§2 (`eq01`, `eq03`; `54-76`) & §3 `nusip2`/`2Dp2`/`epC` (`p2ODE1`, `p2PDE1`, `T02`, `F02`, `F08`; `DMHT_preprint.tex:159-309`) | `Papers/arxiv_1912_08102/TuringPatterns.lean` | Arbitrary-interval dimensional/nondimensional PDE equivalence, $P_2$ Turing conditions, Region `(ii)` witness $(0.15, 0.28, 5, 0.575, 0.26)$, Table 2 / Figure 2 dispersion analysis, $(0, C)$ Turing impossibility & Figure 8 |
