# Inhomogeneous Domain Walls in Spintronic Nanowires (`arXiv:1907.07470v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results in *Inhomogeneous domain walls in spintronic
nanowires* (`arXiv:1907.07470v2`).

## Source & Attribution

- **Title**: *Inhomogeneous domain walls in spintronic nanowires*
- **Author(s)**: Lars Siemer, Ivan Ovsyannikov, Jens D. M. Rademacher
- **Copyright**: Copyright © 2019 Lars Siemer, Ivan Ovsyannikov, Jens D. M. Rademacher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.07470 (`arXiv:1907.07470v2`); DOI: https://doi.org/10.1088/1361-6544/ab6f4e; arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical coverage**: All definitions, remarks, lemmas, propositions, theorems, and
  corollaries in Sections 1–3 and Appendices 6.1–6.2 of `main.tex`
  (`arXiv:1907.07470v2`) are formalized in `namespace Papers.arxiv_1907_07470`, including both
  right-moving and left-moving domain walls and classical lifts to the LLGS/LLG PDE on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. Section 4 (`Numerical Results`) presents
  AUTO-07P / Mathematica / MATLAB continuation plots and Section 5 (`Discussion and Outlook`)
  contains qualitative outlook rather than formal theorems.
- **Minor source discrepancies**: Nine minor period-asymptotic, sign, inequality, boundary, and
  $\beta \neq 0$ guard discrepancies in the source preprint are documented under
  `## Formalization Notes` below, each accompanied by machine-checked witnesses/counterexamples
  under standard Lean axioms and a sharp repaired statement used for all downstream proofs.

## Formalization Notes

Minor mathematical discrepancies identified in `main.tex`
(`arXiv:1907.07470v2`), each accompanied by machine-checked witnesses/counterexamples under
standard Lean axioms and a sharp repaired statement used for all downstream proofs:

1. **Lemma 2 (`lem:chartconnections`, `main.tex:384-386`, `arXiv:1907.07470v2`) — constant period versus diverging amplitude in the center case**:
   - *Source statement*: In the center case $\mathrm{Im}(\gamma^\theta) = 0$ and
     $\mathrm{Re}(\gamma^\theta) \neq 0$ ($0 \le \theta \le \pi$, $\theta \neq \pi/2$), the lemma
     states that the fiber at fixed $\theta$ is filled with periodic orbits away from the invariant
     line $\{q = s/(2A)\}$ *"for which the period of solutions close to it tends to infinity"*.
   - *Counterexample*: `Papers.arxiv_1907_07470.lem_chartconnections_period_counterexample`
     (`BlowUpChart.lean`) exhibits $(\alpha, \beta, c_{\mathrm{cp}}, h, \mu, s, \Omega, \theta) =
     (1, 0, 0, 2, -1, 0, 0, \pi)$ (with $A(\pi) = 1$ and $\gamma^\pi = 2$), where for every
     initial condition $z_0 = \mathrm{i} y$ arbitrarily close to the invariant line $\{q = 0\}$
     ($0 < |y| < 1$), the periodic orbit has **constant** minimal period $\pi$ (independent of
     $y$, hence not tending to $+\infty$ as $y \to 0$), while its amplitude
     $\sup_{\xi \in \mathbb{R}} \|z(\xi)\|$ diverges to $+\infty$ as $y \to 0$.
   - *Repair*: Every non-equilibrium periodic orbit on the fixed-$\theta$ fiber is isochronous
     with constant minimal period $T = 2\pi / |\mathrm{Re}(\gamma^\theta)|$, bounded range, and
     no limit at $\pm \infty$ (`Papers.arxiv_1907_07470.fiberRiccatiCenterSol_isPeriodic`,
     `BlowUpChart.lean`), while the orbit amplitude $\sup_{\xi \in \mathbb{R}} \|z(\xi)\|$
     diverges to $+\infty$ as $\mathrm{Im}\,z_0 \to s/(2A)$ from either half-plane
     (`Papers.arxiv_1907_07470.fiberRiccatiCenterSol_iSup_norm_tendsto_atTop`,
     `BlowUpChart.lean`).

2. **Proposition 1 (`prop:hamilton_general`, `main.tex:452, 463`, `arXiv:1907.07470v2`) — sign of $\alpha^2$ in the $\{\theta = \pi\}$ center inequality**:
   - *Source statement*: On the south-pole blow-up chart $\{\theta = \pi\}$ with
     $\Omega = \beta^-/\alpha + s^2/2$, the periodic-orbit condition is printed as
     $\Omega < h + \mu + \frac{s^2}{4}(1 + \alpha^2)$ (and similarly in Corollary 1,
     `main.tex:649, 653`).
   - *Counterexample*: `Papers.arxiv_1907_07470.prop_hamilton_pi_sign_counterexample`
     (`ChartDynamics.lean`) exhibits $(\alpha, \beta, c_{\mathrm{cp}}, h, \mu, s, \Omega) =
     (1, 0, 0, 5/2, -1, 2, 2)$, where $\Omega = \beta^-/\alpha + s^2/2$ and
     $\Omega < h + \mu + \frac{s^2}{4}(1 + \alpha^2)$, yet $4 C^\pi - B^2 = -2 < 0$,
     $\mathrm{Im}\,\gamma^\pi > 0$, and no non-constant periodic orbit exists on
     $\{\theta = \pi\}$.
   - *Repair*: The exact discriminant condition is
     $\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$, formalized in
     `Papers.arxiv_1907_07470.prop_hamilton_pi_periodic_halfplanes` and used throughout
     `RightFlowAsymptotics.lean`, `CodimZero.lean`, `CenterVariational.lean`, and
     `CenterCase.lean`.

3. **Proposition 2 (`prop:equilibriumconnection`, `main.tex:484-486`, `arXiv:1907.07470v2`) — swapped bracket branches, non-strict boundary inequality, and transverse-stability sign hypotheses**:
   - *Source statement*: The selection of $z^0_-$ vs. $z^0_+$ on $\{\theta = 0\}$ is stated
     with $\Omega < \beta^+/\alpha - s^2/2$ paired with $z^0_-$ and
     $\Omega > \beta^+/\alpha - s^2/2$ paired with $z^0_+$, together with a weak inequality
     $\le$ at the center boundary and without stating the transverse-eigenvalue sign conditions
     needed to exclude the other equilibrium as $\xi \to -\infty$ and guarantee a 1D unstable
     manifold.
   - *Counterexample*: `Papers.arxiv_1907_07470.prop_equilibriumconnection_paper_counterexample`
     (`ChartDynamics.lean`) shows at $(1, 0, 0, 1, -1, 1/2, 1/2)$ ($\Omega > \beta^+/\alpha -
     s^2/2$) that the homogeneous domain wall connects from $z^0_- = 1 \neq z^0_+$; at
     $(1, 0, 0, -1, -1, -1/2, -1/2)$ ($\Omega < \beta^+/\alpha - s^2/2$) it connects from
     $z^0_+ = 1 \neq z^0_-$; and at the equality boundary $(1, 0, 0, -1, -1, 0, 0)$ one has
     $\gamma^0 = 0$ and $z^0_+ = z^0_- = 0$.
   - *Repair*: With strict inequalities, the corrected orientation ($\Omega > \beta^+/\alpha
     - s^2/2$ selects $z^0_-$ as $\xi \to -\infty$, while $\Omega < \beta^+/\alpha - s^2/2$
     selects $z^0_+$, and analogously on $\{\theta = \pi\}$), and the explicit transverse-stability
     sign hypotheses ($\mathrm{Re}\,z^0_+ < 0$ / $\mathrm{Re}\,z^0_- < 0$ for equilibrium
     selection, plus positive transverse eigenvalue $0 < \mathrm{Re}\,z^0_-$ /
     $0 < \mathrm{Re}\,z^0_+$ at the selected saddle for uniqueness up to translation), proved in
     `Papers.arxiv_1907_07470.prop_equilibrium_selection_atBot_z0Minus`,
     `prop_equilibrium_selection_atBot_gt`, `prop_equilibrium_selection_atBot_z0Plus`,
     `prop_equilibrium_selection_atBot_lt`, `prop_equilibrium_selection_atTop_zPiMinus`,
     `prop_equilibrium_selection_atTop_zPiPlus` (`ChartDynamics.lean`), and
     `Papers.arxiv_1907_07470.prop_equilibriumconnection_unique` (`LeftUniqueness.lean`).

4. **Linearization formula (`eq:eig1`, `main.tex:536`, `arXiv:1907.07470v2`) — sign of $\sigma$ in the in-chart eigenvalue**:
   - *Source statement*: The in-chart eigenvalues at $Z^0_\sigma$ ($\sigma = \pm 1$) are printed
     with $-\sigma\mathrm{i}\gamma^0$ rather than $+\sigma\mathrm{i}\gamma^0$.
   - *Counterexample*: `Papers.arxiv_1907_07470.eq_eig1_paper_sign_counterexample`
     (`ChartDynamics.lean`) verifies at $(1, 0, 0, 1, -1, 1/2, 1/2)$ that the actual Jacobian at
     $Z^0_-$ ($\sigma = -1$) has in-chart eigenvalue $-\mathrm{i}\gamma^0$ with real part
     $-5/2 < 0$ (agreeing with `main.tex:595`), whereas the printed $-(-1)\mathrm{i}\gamma^0$
     has opposite real part $+5/2 > 0$.
   - *Repair*: Exact Fréchet derivatives at all four equilibria $Z^0_\pm, Z^\pi_\pm$ are proved
     in `Papers.arxiv_1907_07470.hasFDerivAt_coherent2Field_Z0Plus`,
     `hasFDerivAt_coherent2Field_Z0Minus`, `hasFDerivAt_coherent2Field_ZPiPlus`, and
     `hasFDerivAt_coherent2Field_ZPiMinus` (`ChartDynamics.lean`).

5. **Corollary 1 (`cor:transition`, `main.tex:649, 653`, `arXiv:1907.07470v2`) — reversed inequality direction and `+\alpha^2` sign**:
   - *Source statement*: The flat codimension-0 perturbation branch at the center threshold is
     printed with $\Omega > s^2/2 + \beta^-/\alpha$, and the center branch repeats the
     $\Omega < h + \mu + \frac{s^2}{4}(1 + \alpha^2)$ sign typo from Proposition 1.
   - *Counterexample*: `Papers.arxiv_1907_07470.cor_transition_paper_counterexample`
     (`RightFlowAsymptotics.lean`) verifies at the center base $(1, 0, 0, 4, -1, 2)$ that
     $\Omega = 3 > \beta^-/\alpha + s^2/2 = 2$ gives $\mathrm{Im}\,\gamma^\pi > 0$ and
     $\mathrm{Re}(-\mathrm{i}\gamma^\pi) > 0$ (2D unstable rather than 2D stable at
     $Z^\pi_-$), and also refutes the $+\alpha^2$ condition at $(1, 0, 0, 5/2, -1, 2, 2)$.
   - *Repair*: The flat branch requires $\Omega < \beta^-/\alpha + s^2/2$
     (`Papers.arxiv_1907_07470.cor_transition_flat`, `CodimZero.lean`) and the center branch
     requires $\Omega = \beta^-/\alpha + s^2/2$ and
     $\Omega < h + \mu + \frac{s^2}{4}(1 - \alpha^2)$
     (`Papers.arxiv_1907_07470.cor_transition_center`, `CodimZero.lean`).

6. **Theorem 1 (`theo:codim0`, `main.tex:635, 641`, `arXiv:1907.07470v2`) — omitted $\beta \neq 0$ guard for the $c_{\mathrm{cp}} \neq 0$ inhomogeneity claim**:
   - *Source statement*: Theorem 1 states that the perturbed domain walls are inhomogeneous
     whenever $c_{\mathrm{cp}} \neq 0$ (without excluding $\beta = 0$).
   - *Counterexample*: `Papers.arxiv_1907_07470.theo_codim0_beta_zero_ccp_counterexample`
     (`CodimZero.lean`) exhibits $(\alpha, \beta, c_{\mathrm{cp}}, h, \mu) = (1, 0, 1/2, 5, -1)$
     in the codimension-0 regime ($h = 5 > h^\ast = 4$) with $c_{\mathrm{cp}} = 1/2 \neq 0$,
     where `homDWProfile (-1) 1` remains a homogeneous right domain wall at $(s_0, \Omega_0)$
     and $\partial_{c_{\mathrm{cp}}} q(E^0)|_{c_{\mathrm{cp}} = 0} = 0$.
   - *Repair*: Inhomogeneity holds whenever either $(\beta \neq 0 \land c_{\mathrm{cp}} \neq 0)$
     or $(c_{\mathrm{cp}} = 0 \land (s, \Omega) \neq (s_0, \Omega_0))$, proved in
     `Papers.arxiv_1907_07470.theo_codim0` (`CodimZero.lean`).

7. **Theorem 3 (`theo:codim2`, `main.tex:672`, `arXiv:1907.07470v2`) — omitted $\beta \neq 0$ guard for the $c_{\mathrm{cp}} \neq 0$ inhomogeneity claim**:
   - *Source statement*: Theorem 3 states that the perturbed codimension-2 family consists of
     inhomogeneous flat domain walls for all $c_{\mathrm{cp}} \neq 0$ (without excluding
     $\beta = 0$).
   - *Counterexample*: `Papers.arxiv_1907_07470.theo_codim2_beta_zero_counterexample`
     (`CodimTwo.lean`) proves at $(\alpha_0, \beta_0, h_0, \mu_0) = (1, 0, 1, -1)$ that for all
     sufficiently small $c_{\mathrm{cp}}$ (including $c_{\mathrm{cp}} \neq 0$), the selected
     $(s, \Omega)$ stays fixed at $(s_0, \Omega_0) = (1/2, 1/2)$ and the domain wall stays
     identically equal to the homogeneous profile `homDWProfile (-1) 1`.
   - *Repair*: Inhomogeneity holds for all small $c_{\mathrm{cp}} \neq 0$ whenever $\beta \neq 0$,
     proved in `Papers.arxiv_1907_07470.theo_codim2` and `theo_codim2_left` (`CodimTwo.lean`).

8. **Appendix 6.2 (`main.tex:1135`, `arXiv:1907.07470v2`) — sign of $(1 - \alpha^2)$ in the closed-form Melnikov integral $I_{CS}$**:
   - *Source statement*: The display formula for $I_{CS}$ prints $+(1 - \alpha^2)$ in front of
     $(1 - \mathrm{e}^{\pi s_0 / \sqrt{-\mu}})\cos(\pi \alpha s_0 / (2\sqrt{-\mu}))$.
   - *Counterexample*: `Papers.arxiv_1907_07470.melnikovICS_paper_sign_counterexample`
     (`MelnikovIntegrals.lean`) disproves the printed formula at $\alpha = 1/2, \mu = -1,
     s_0 = 1$.
   - *Repair*: The exact identity with $-(1 - \alpha^2)$ is proved in
     `Papers.arxiv_1907_07470.melnikovICS_eq` (`MelnikovIntegrals.lean`), and the resulting
     Melnikov determinant remains strictly positive (`melnikovCol23Matrix_det_pos`).

9. **Appendix 6.2 (`main.tex:1141`, `arXiv:1907.07470v2`) — omitted denominator in the Melnikov determinant sum of squares**:
   - *Source statement*: The display formula for $(\alpha I_S - I_C)^2 + (I_S + \alpha I_C)^2$
     omits the strictly positive denominator
     $4\mu^2\big(1 + \mathrm{e}^{2\pi s_0/\sqrt{-\mu}} - 2\mathrm{e}^{\pi s_0/\sqrt{-\mu}}
     \cos(\pi\alpha s_0/\sqrt{-\mu})\big)$.
   - *Counterexample*: `Papers.arxiv_1907_07470.melnikov_sq_sum_paper_denom_counterexample`
     (`MelnikovIntegrals.lean`) disproves the denominator-free identity at
     $\alpha = 1/2, \mu = -1, s_0 = 1$.
   - *Repair*: The exact identity including the positive denominator is proved in
     `Papers.arxiv_1907_07470.melnikov_sq_sum_eq` and yields strict positivity of the
     Melnikov determinant (`melnikovCol23Matrix_det_pos`, `melnikovCol23Matrix_isUnit`,
     `MelnikovIntegrals.lean`).

## Module Map

| Module | Role |
|---|---|
| `Model.lean` | LLGS/LLG PDE (`IsLLGSSolution`, `IsLLGSolution`) on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, spatially homogeneous equilibria (Remarks 1–2), spherical coordinates, coherent-structure ODEs `(eq:coherent1)` and `(eq:coherent2)`, and PDE lift `coherentAnsatz_isLLGSSolution`. |
| `Defs.lean` | Domain wall predicates (`IsRightDomainWall`, `IsLeftDomainWall`, `IsDomainWall`, `IsHomogeneousDomainWall`, `IsInhomogeneousDomainWall`, `IsFlatDomainWall`, Definitions 1–2), blow-up chart invariants `chartA`/`B`/`C`/`Gamma`, equilibria `Z0Plus`/`Z0Minus`/`ZPiPlus`/`ZPiMinus`, chart Hamiltonians, thresholds `hLowerThreshold`/`hUpperThreshold`, and explicit homogeneous profile `homDWProfile`. |
| `BlowUpChart.lean` | Complex Riccati reformulation on fixed-$\theta$ fibers, explicit tangent solutions (Lemma 1), blow-up equilibria (Remark 3), heteroclinic/invariant-line/center-orbit classification on fixed-$\theta$ fibers (Lemma 2). |
| `ChartDynamics.lean` | Conserved chart Hamiltonians and periodic half-plane orbits (Proposition 1), exact Jacobians at $Z^0_\pm, Z^\pi_\pm$ (`eq:eig1`), simultaneous-center example (Remark 4), equilibrium selection and flatness criterion (Proposition 2). |
| `Homogeneous.lean` | Complete classification of homogeneous domain walls (Section 3.1, including `isHomogeneousDomainWall_iff_of_beta_ne_zero` and direction/speed sign), bifurcation regime equivalences (`codim0`/`center`/`codim2`), and stability curves $\Gamma^\pm$ (Remark 5). |
| `ContourBase.lean` | Rectangular contour-integration lemmas in $\mathbb{C}$ for the center-case and Melnikov integrals. |
| `CenterIntegrals.lean` | Exact closed-form evaluation of the Appendix 6.1 integrals $I_C, I_S, J_C, J_S$ via residue calculus. |
| `CenterAsymptotics.lean` | Large-$\xi$ asymptotics of the first-order center variations `centerVarP`, `centerVarQ` and the limiting quadratic form (`tendsto_centerVar_sub_equilDeriv_sq_atTop`). |
| `MelnikovIntegrals.lean` | Exact closed-form evaluation of the Appendix 6.2 Melnikov integrals $I_C, I_S, I_{CS}$ and strict positivity/invertibility of the Melnikov determinant (`melnikovCol23Matrix_det_pos`, `melnikovCol23Matrix_isUnit`). |
| `HalfLineManifold.lean` | 7-parameter space `Param7`, saddle branch `E0Saddle`, and half-line Banach-space calculus primitives. |
| `LeftPerron.lean` | Perron integral operator on `BoundedContinuousFunction (Set.Iic (0 : ℝ)) ℝ` for the unstable manifold $W^0_u(Z^0_-)$. |
| `LeftManifold.lean` | Smooth construction of the left half-line unstable manifold `leftManifoldSol` via the implicit function theorem. |
| `LeftUniqueness.lean` | Exponential decay to $Z^0_-$ as $\xi \to -\infty$ and local uniqueness `leftManifoldSol_localUnique`. |
| `RightExtension.lean` | Global forward ODE flow `rightFlowSol` and uniform trapping near $\{\theta = \pi\}$ in the codimension-0 and center regimes. |
| `RightFlowAsymptotics.lean` | Forward asymptotics in the codimension-0 and center regimes, including `rightFlow_center_dichotomy` and the exact equivalence between flatness, convergence to $Z^\pi_-$, and $\tilde{H} \to 0$. |
| `RightManifold.lean` | Perron operator and implicit-function construction of the codimension-2 right stable manifold $W^\pi_s(Z^\pi_-)$ on $[0, +\infty)$. |
| `RightManifoldIFT.lean` | Smoothness, convergence to $Z^\pi_-$, and local uniqueness of the codimension-2 right stable manifold. |
| `MelnikovIFT.lean` | Splitting function $M(c_{\mathrm{cp}}, \alpha, \beta, h, \mu, s, \Omega)$, exact Melnikov derivative, and implicit-function selection `codim2SelectSO` / `codim2DW`. |
| `CodimZero.lean` | Theorem 1 (`theo_codim0`, `theo_codim0_left`, `theo_codim0_spatialReflect`), Corollary 1 (`cor_transition_flat`, `cor_transition_center`), and the flat LLG branch of Corollary 2 (`cor_llg_codim0_flat`). |
| `CenterVariational.lean` | Center-surface embedding `centerParamMap`, glued family `centerSol`, negative-definiteness `centerQuadForm_neg_def`, exact first-order Fréchet derivative `fderiv_centerSol_pq_eq_centerVar`, and smooth vector-field/Hamiltonian API. |
| `CenterTrapping.lean` | Third-order calculus utilities, exact second-order ray jet `centerH_ray_taylor_jet`, and uniform compact trapping `center_uniform_trapping` with $C^3$ derivative bounds. |
| `CenterTaylorBound.lean` | Uniform cubic-remainder energy expansion `centerHamiltonianLim_taylor_bound` (`eq:second order approx`). |
| `CenterCase.lean` | Theorem 2 (`theo_center`) and Corollary 2 (`cor_llg_center_nonflat`, `cor_llg_inhom_dw`). |
| `CodimTwo.lean` | Theorem 3 (`theo_codim2`, `theo_codim2_tendsto_Z0Minus_ZPiMinus`, `theo_codim2_melnikov_and_zero_speed`, `theo_codim2_left`, `theo_codim2_spatialReflect`). |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_1907_07470.*`) |
|---|---|
| Definition 1 (`def:inhom`, L139) | `IsHomogeneousDomainWall`, `IsInhomogeneousDomainWall` (`Defs.lean`) |
| Definition 2 (`def:flat`, L185) | `IsFlatDomainWall` (`Defs.lean`) |
| Remarks 1–2 (L279, L282) | `spatially_homogeneous_llgs_iff_poles`, `spatially_homogeneous_llg_iff`, `llgHomogeneousCircle_isLLGSolution` (`Model.lean`) |
| Lemma 1 (`lem:explicit`, L344) | `fiberRiccati_explicit_tan_hasDerivAt`, `exists_delta0_fiberRiccatiTanProfile`, `fiberRiccati_explicit_theta_pi_div_two` (`BlowUpChart.lean`) |
| Remark 3 (`rem:equilibria`, L369) | `isCoherent2Sol_const_Z0Plus`, `isCoherent2Sol_const_Z0Minus`, `isCoherent2Sol_const_ZPiPlus`, `isCoherent2Sol_const_ZPiMinus` (`BlowUpChart.lean`) |
| Lemma 2 (`lem:chartconnections`, L384) | `fiberRiccati_heteroclinic_im_pos`, `fiberRiccati_heteroclinic_im_neg`, `fiberRiccati_invariant_line_iff`, `fiberRiccatiCenterSol_isPeriodic`, `fiberRiccatiCenterSol_iSup_norm_tendsto_atTop` (`BlowUpChart.lean`) |
| Proposition 1 (`prop:hamilton_general`, L450) | `prop_hamilton_zero_conserved`, `prop_hamilton_pi_conserved`, `prop_hamilton_zero_periodic_halfplanes`, `prop_hamilton_pi_periodic_halfplanes` (`ChartDynamics.lean`) |
| Proposition 2 (`prop:equilibriumconnection`, L484) | `prop_equilibrium_selection_atBot_z0Minus`, `prop_equilibrium_selection_atBot_z0Plus`, `prop_equilibrium_selection_atTop_zPiMinus`, `prop_equilibrium_selection_atTop_zPiPlus`, `IsDomainWall.isFlatDomainWall_of_im_ne_zero` (`ChartDynamics.lean`) |
| Remark 4 (`rem:cycle-to-cycle`, L547) | `rem_simultaneous_centers_example` (`ChartDynamics.lean`) |
| Section 3.1 Homogeneous DWs (L560) | `isHomogeneousDomainWall_iff_of_beta_ne_zero`, `homDW_direction_iff_speed_sign` (`Homogeneous.lean`) |
| Remark 5 (`rem:stab`, L620) | `stabilityCurvePlus_eq_stabilityCurveMinus_iff`, `beta_div_alpha_sub_mu_lt_hUpperThreshold`, `stabilityCurveMinus_hUpperThreshold_ne_zero` (`Homogeneous.lean`) |
| Theorem 1 (`theo:codim0`, L634) | `theo_codim0`, `theo_codim0_left`, `theo_codim0_spatialReflect` (`CodimZero.lean`) |
| Corollary 1 (`cor:transition`, L648) | `cor_transition_flat`, `cor_transition_center` (`CodimZero.lean`) |
| Theorem 2 (`theo:center`, L663) & Appendix 6.1 (L876) | `centerHamiltonianLim_taylor_bound` (`CenterTaylorBound.lean`), `theo_center` (`CenterCase.lean`) |
| Theorem 3 (`theo:codim2`, L672) & Appendix 6.2 (L1092) | `theo_codim2`, `theo_codim2_left`, `theo_codim2_spatialReflect` (`CodimTwo.lean`) |
| Corollary 2 (LLG, L680) | `cor_llg_codim0_flat` (`CodimZero.lean`), `cor_llg_center_nonflat`, `cor_llg_inhom_dw` (`CenterCase.lean`) |
