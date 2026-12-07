# Formalization of `arXiv:1910.09109v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory from *A Novel Approach for Optimal Trajectory
Design with Multiple Operation Modes of Propulsion System, Part 1* (`arXiv:1910.09109v1`).

## Formalization Notes

The notes below record mathematical formula discrepancies and minor notation clarifications
identified while formalizing Ehsan Taheri, John L. Junkins, Ilya Kolmanovsky, and Anouck Girard,
*A Novel Approach for Optimal Trajectory Design with Multiple Operation Modes of Propulsion System,
Part 1* (`arXiv:1910.09109v1`, https://arxiv.org/abs/1910.09109). Each item targets compiled TeX in
the source archive and states the mathematical explanation and formalization treatment; items 1–3
are additionally backed by compiling Lean 4 counterexamples on canonical carriers under standard
Lean axioms.

---

### 1. VIVT Optimal Thrust Branch on `S > 0` (`ProblemFormulation.tex`, Section 3.1, Eq. (20))

- **Source location**: `ProblemFormulation.tex`, Section 3.1, Eq. (20) (`arXiv:1910.09109v1`).
- **Note**: After stating the bang-off-bang power optimality condition $P^*(S) = P_{\max}$ for
  $S > 0$ and $0$ for $S < 0$, Eq. (20) also writes $T^*(S) = T_{\max}$ for $S > 0$ (where
  $T_{\max} = 2\eta P_{\max} / c_{\min}$ is the engine's maximum achievable thrust). For a
  constant-$I_{\mathrm{sp}}$ engine ($c$ fixed) $T$ is proportional to $P$, so $P^* = P_{\max}$
  indeed yields $T^* = T_{\max}$; however, for a VIVT engine $T = 2\eta P / c$ (Eq. (6)) depends
  jointly on $(P, c) \in [0, P_{\max}] \times [c_{\min}, c_{\max}]$. When $S > 0$ and the optimal
  exhaust velocity satisfies $c^* = \max\{c_{\min}, \min[c_{\mathrm{op}}, c_{\max}]\} > c_{\min}$
  (an intermediate or upper-bound $I_{\mathrm{sp}}$ regime), the Hamiltonian minimizer uses
  $P^* = P_{\max}$ and $c^* > c_{\min}$, giving optimal thrust $T^* = 2\eta P_{\max} / c^* < T_{\max}$
  (matching Eq. (46) and the Section 5 thrust envelope).
- **Formalization resolution**: `vivtOptimalPower` and `isMinOn_vivtHamiltonian_power` formalize
  the exact bang-off-bang power switching law, while `vivtOptimalThrust`,
  `vivtOptimalThrust_mem_Icc`, and `vivtOptimalThrust_lt_max` establish the full-power VIVT
  thrust envelope $[2\eta P_{\max}/c_{\max}, T_{\max}]$ and strict sub-maximality $T^* < T_{\max}$
  for $c^* > c_{\min}$.
- **Counterexample witness**: `Papers.arxiv_1910_09109.errata_vivt_thrust_branch_counterexample`
  (`Papers/arxiv_1910_09109/FuelOptimalIndirect.lean`) constructs an explicit $1\ \mathrm{AU}$
  Earth-departure `VivtThruster` ($\eta = 0.65$, $P_{\max} = 9600\ \mathrm{W}$,
  $I_{\mathrm{sp}} \in [3000, 6000]\ \mathrm{s}$, $m = 4000\ \mathrm{kg}$) with intermediate
  $c^* = c_{\mathrm{op}} = 4500 g_0 \in (c_{\min}, c_{\max})$ and $S(c^*) > 0$ where the joint
  Hamiltonian minimizer satisfies `IsAdmissibleVivtControl` yet
  `vivtOptimalThrust eng.eta eng.pMax S cStar < vivtThrust eng.eta eng.pMax eng.cMin`.

---

### 2. Omitted Power Factor `P` in Thrust Prose (`ProblemFormulation.tex`, Section 3.1, after Eq. (19))

- **Source location**: `ProblemFormulation.tex`, Section 3.1, prose immediately following the
  two-form Hamiltonian display Eq. (19) (`arXiv:1910.09109v1`).
- **Note**: Explaining the two forms of $H$ in Eq. (19) (parameterized by power $P$ or thrust $T$),
  the text states "one where thrust, $T = 2\eta / c$, is the control input", omitting the input
  power factor $P$ from Eq. (6) ($T = 2\eta P / c$). Substituting $2\eta / c$ in place of $T$
  violates Eq. (19),
  $H = H_0 - \bigl[\|\mathbb{B}^{\top}\bm{\lambda}\|/m + \lambda_m/c\bigr] T$, whenever $S \neq 0$
  and $P \neq 1$.
- **Formalization resolution**: `vivtThrust` uses the consistent definition $2\eta P / c$ from
  Eq. (6), preserving the thrust-form identity `vivtHamiltonian_at_optimalPrimerVector_eq_thrust`.
- **Counterexample witness**: `Papers.arxiv_1910_09109.errata_vivt_thrust_missing_P_counterexample`
  (`Papers/arxiv_1910_09109/FuelOptimalIndirect.lean`) exhibits an admissible thruster state
  ($\eta = 0.65$, $P = 9600\ \mathrm{W}$, $c = 4500 g_0$, $m = 4000\ \mathrm{kg}$, $S > 0$) where
  `2 * eng.eta / c ≠ vivtThrust eng.eta P c` and the displayed Hamiltonian identity fails for
  `2 * eng.eta / c` while holding for `vivtThrust eng.eta P c`.

---

### 3. Omitted Boxed Power Factor `\boxed{P}` in Complexified Hamiltonian (`ProblemFormulation.tex`, Section 3.3.2, Eq. (37))

- **Source location**: `ProblemFormulation.tex`, Section 3.3.2, Eq. (37) for $H(\tilde{\mathbf{x}})$
  (`arXiv:1910.09109v1`).
- **Note**: In the complexified Hamiltonian for the complex-step (CX) derivative method (Eq. (37)),
  the propulsive acceleration term is printed as $\frac{2\eta}{m\,\boxed{c}}\,\boxed{\hat{\bm{\alpha}}}$
  rather than $\frac{2\eta\,\boxed{P}}{m\,\boxed{c}}\,\boxed{\hat{\bm{\alpha}}}$, omitting the
  boxed input power factor $\boxed{P}$ present in Eqs. (7), (17), and (26), and in the mass-costate
  term $-\lambda_m \frac{2\eta \boxed{P}}{(\boxed{c})^2}$ of Eq. (37) itself. Consequently, for
  $P \neq 1$, evaluating the printed expression on real inputs disagrees with the true real
  Hamiltonian $H + H_{\mathbf{sb}}$, and differentiating with respect to mass yields an incorrect
  $-\partial H / \partial m$ (mismatching Eq. (26)).
- **Formalization resolution**: `vivtHamiltonianComplex` includes the frozen factor `u 3` ($\boxed{P}$)
  in the propulsive term, ensuring `vivtHamiltonianComplex_ofRealVec_re` recovers
  `vivtHamiltonian + secondaryBodyHamiltonian` and the mass partial derivative recovers
  `vivtCostateMassRHS`.
- **Counterexample witness**:
  `Papers.arxiv_1910_09109.errata_vivtHamiltonianComplex_missing_P_counterexample`
  (`Papers/arxiv_1910_09109/CostateDynamics.lean`) gives an explicit real orbital-and-thruster
  state ($P = 9600\ \mathrm{W}$, $\eta = 0.65$, $c = 4500 g_0$, $m = 4000\ \mathrm{kg}$) showing
  that the printed expression without $\boxed{P}$ disagrees with both `vivtHamiltonian` and
  `vivtCostateMassRHS`, whereas `vivtHamiltonianComplex` matches both exactly.

---

### 4. Column vs. Row Description in Secondary-Body Costate Formula (`ProblemFormulation.tex`, Section 3.3.1, after Eq. (31))

- **Source location**: `ProblemFormulation.tex`, Section 3.3.1, prose immediately following Eq. (31)
  (`arXiv:1910.09109v1`).
- **Note**: The prose prints "$\tilde{\mathbb{B}}_j$ denotes the $j$-th row of $\mathbf{a}_{\mathrm{sb}}$"
  (referencing Eq. (10)), whereas $\mathbf{a}_{\mathrm{sb}} \in \mathbb{R}^3$ is a three-component
  vector and Eq. (31) contracts the derivative of the $j$-th column $\tilde{\mathbb{B}}_j$ of
  $\mathbb{B}(\mathbf{x}, t) \in \mathbb{R}^{6 \times 3}$ against the $j$-th component
  $\mathbf{a}_{\mathrm{sb}, j}$.
- **Formalization resolution**: `secondaryBodyCostateRHS_eq_productRule`
  (`Papers/arxiv_1910_09109/CostateDynamics.lean`) uses this dimensionally consistent
  column/component pairing.

---

### 5. Out-of-Plane LVLH Steering-Angle Symbol (`P1.tex`, Section 5 vs. Figure 7)

- **Source location**: `P1.tex`, Section 5 prose vs. Figure 7 (`arXiv:1910.09109v1`).
- **Note**: The Section 5 prose denotes the out-of-plane LVLH thrust steering angle by $\delta$,
  whereas the lower panel of Figure 7 labels its vertical axis $\beta\ (\mathrm{deg})$.
- **Formalization resolution**: `lvlhThrustVector` (`Papers/arxiv_1910_09109/EarthDionysusMission.lean`)
  uses `delta` to match the Section 5 prose definition.

## Source & Attribution

- **Title**: *A Novel Approach for Optimal Trajectory Design with Multiple Operation Modes of Propulsion System, Part 1*
- **Author(s)**: Ehsan Taheri, John L. Junkins, Ilya Kolmanovsky, Anouck Girard
- **Copyright**: Copyright © 2019 Ehsan Taheri, John L. Junkins, Ilya Kolmanovsky, Anouck Girard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.09109 (`arXiv:1910.09109v1`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and formalization-note counterexamples in
`Papers.arxiv_1910_09109` and its supporting `PaperLib` modules are proved strictly under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms
or sorrys.

### Covered Mathematical Content

- **`PowerAndPropulsion.lean`** (`ProblemFormulation.tex`, Section 2, Eqs. (1)–(15)): Solar-array
  radial factor `solarRadialFactor` (including unit normalization at $1\ \mathrm{AU}$,
  inverse-square and Laipert coefficient specializations, $C^n$ regularity), solar degradation
  $\psi(\tau) = (1 - \sigma)^\tau$, PPU power draw, net available power, VIVT engine
  thrust/acceleration/mass-rate laws and admissibility (`VivtThruster`), osculating LVLH orthonormal
  frame and $\mathrm{SO}(3)$ direction cosine matrix `inertialToLvlhMatrix`, $N$-body planetary
  perturbation acceleration `secondaryBodyLvlhAccel`, MEE drift and control influence matrix
  (`meeDrift`, `meeControlMat`), and a non-degenerate $1\ \mathrm{AU}$ Earth-departure witness.
- **`FuelOptimalIndirect.lean`** (`ProblemFormulation.tex`, Section 3.1, Eqs. (16)–(24)): Mayer
  objective `fuelOptimalTerminalCost`, Pontryagin Hamiltonian `vivtHamiltonian` (matched to the
  Hilbert-space inner-product Pontryagin Hamiltonian on `WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)`
  in `vivtHamiltonian_eq_pontryaginHamiltonian`), Lawden primer vector optimality
  (`optimalPrimerVector`), power switching function `powerSwitchingFun` and bang-off-bang optimal
  power `vivtOptimalPower`, stationarity and global optimality of
  $c^* = \max\{c_{\min}, \min[c_{\mathrm{op}}, c_{\max}]\}$ (`vivtOptimalC`), sign invariance
  between $S(c^*)$ and $S(c_{\max})$, joint 3D control optimality
  (`vivtOptimalControl_isAdmissible_and_isMinOn`), optimal thrust magnitude `vivtOptimalThrust`, and
  formal counterexamples for Eq. (20)'s $T^*(S) = T_{\max}$ VIVT branch statement and the prose
  $T = 2\eta / c$ typo after Eq. (19).
- **`CostateDynamics.lean`** (`ProblemFormulation.tex`, Sections 3.1–3.3, Eqs. (25)–(37)): TPBVP
  terminal residual and free-final-mass transversality equivalence (`tpbvpTerminalResidual_eq_zero_iff`),
  multi-revolution target longitude `multiRevTrueLongitude`, mass and MEE costate differential
  equations (`vivtCostateMassRHS`, `vivtCostateTwoBodyRHS`, `vivtTwoBodyTPBVPRHS`), secondary-body
  Hamiltonian splitting and product rule (`secondaryBodyCostateRHS_eq_productRule`), Cartesian power
  switching function, complexified boxed-control Hamiltonian `vivtHamiltonianComplex`, second-order
  $O(\gamma_c^2)$ complex-step (CX) costate derivative convergence and quantitative error bounds
  (`cxCostateDeriv_frozen_isBigO`, `abs_cxCostateDeriv_frozen_sub_le`), concrete two-body witness,
  and counterexample for the missing $\boxed{P}$ factor in Eq. (37).
- **`CompositeSmoothing.lean`** (`ProblemFormulation.tex`, Sections 4.0–4.3, Eqs. (38)–(58) and
  Figure 2): hyperbolic tangent smoothing (HTS) for composite exhaust velocity `smoothCompositeC`
  (global uniform $O(\rho_c)$ convergence to $\max\{c_{\min}, \min[c_{\mathrm{op}}, c_{\max}]\}$
  and the Figure 2 $0.6 \sin x$ test case `smoothCompositeC_sine_test_case`), smooth bang-off-bang
  power and thrust (`smoothBangOffBangPower`, `smoothBangOffBangThrust`, `vivtSmoothThrust`),
  general $m$-channel composite smooth control `generalCompositeMultiInput`, smooth no-power
  activation (`noPowerActivation`), forced no-thrust time window (`zeroThrustWindow`), smooth
  thrust-direction blending (`smoothThrustDirection`), and coupled product-filter convergence as
  $(\rho_b, \rho_c) \to (0^+, 0^+)$.
- **`InvariantEmbedding.lean`** (`ProblemFormulation.tex`, Section 4.4, Eq. (59)): bridge between
  MEE specializations and the general indirect formulation, $C^\infty$ smoothness of the smoothed
  TPBVP ODE right-hand side (`contDiffAt_smoothedTrajectoryRHS`), and invariant-embedding
  convergence of both the control triple (`tendsto_smoothedControlTriple`) and the state-costate
  vector field $\mathbf{F}^s \to \mathbf{F}^*$ along $(\rho_b, \rho_c) \to (0^+, 0^+)$
  (`tendsto_smoothedTrajectoryRHS`, `tendsto_smoothedTrajectoryRHS_of_tendsto`).
- **`EarthDionysusMission.lean`** (`P1.tex`, Section 5, Eqs. (60)–(61) and Table 1): LVLH thrust
  steering-angle parameterization `lvlhThrustVector`, exact mission parameters for Earth-to-Dionysus
  rendezvous (`earthDionysus_mission_parameters`), and a concrete $\rho_b = \rho_c = 10^{-5}$
  smoothing witness (`exists_earthDionysus_smoothing_witness`).

### Reusable Library Modules

- `PaperLib/Optimization/Control/CompositeSmoothControl.lean`: general theory of HTS
  activation/step functions (`PaperLib.Optimization.htsActivation`, `PaperLib.Optimization.htsStep`),
  three-mode `PaperLib.Optimization.cscClamp`, multi-mode `PaperLib.Optimization.compositeControl` /
  `PaperLib.Optimization.normalizedCompositeControl`, and `PaperLib.Optimization.htsWindow`.
- `PaperLib/NumericalAnalysis/FiniteDifference/ComplexStepDerivative.lean`: general scalar and
  multivariate complex-step numerical differentiation (`PaperLib.NumericalAnalysis.complexStepDiff`,
  `PaperLib.NumericalAnalysis.complexStepPartial`, `PaperLib.NumericalAnalysis.complexStepGrad`,
  `PaperLib.NumericalAnalysis.complexStepJac`), polynomial exactness, Taylor remainder $O(h^2)$
  bounds, and frozen-parameter / non-smooth feedback bounds.

### Numerical Simulations and Convergence Scope

- Section 5 numerical simulation outputs (`P1.tex`: MATLAB `ode45` numerical integration, `fsolve`
  TPBVP solver iterates, computed final spacecraft masses in Table 1, and empirical trajectory plots
  in Figures 3–9; Figure 2 is formalized in `smoothCompositeC_sine_test_case`) are empirical
  numerical experiments rather than deductive mathematical theorems and are not reproduced via ODE
  solvers.
- Section 4.4 (`ProblemFormulation.tex`, Eq. (59)) invariant-embedding theorems establish $C^\infty$
  regularity and convergence of the smoothed control triple $\mathbf{U}^s \to \mathbf{U}^*$ and
  state-costate ODE right-hand side $\mathbf{F}^s(\mathbf{z}^s, \mathbf{U}^s, t) \to
  \mathbf{F}^*(\mathbf{z}^*, \mathbf{U}^*, t)$ as $(\rho_b, \rho_c) \to (0^+, 0^+)$; global
  trajectory-solution convergence across discontinuous switching manifolds is not claimed.
