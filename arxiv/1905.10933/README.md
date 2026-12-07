# System-theoretic Analysis of Nonlinear Infinite-dimensional Systems with Generalized Symmetries (`arXiv:1905.10933v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Bernd Kolar and
Markus Schöberl's paper *System-theoretic Analysis of Nonlinear Infinite-dimensional Systems with
Generalized Symmetries* (`arXiv:1905.10933v1`, 2019-05-23), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

* **Title**: *System-theoretic Analysis of Nonlinear Infinite-dimensional Systems with Generalized Symmetries*
* **Author(s)**: Bernd Kolar, Markus Schöberl (Institute of Automatic Control and Control Systems Technology, Johannes Kepler University, Linz, Austria)
* **Copyright**: Copyright © 2019 Bernd Kolar, Markus Schöberl (retained under CC BY 4.0).
* **Source**: [https://arxiv.org/abs/1905.10933v1](https://arxiv.org/abs/1905.10933v1) (`arXiv:1905.10933v1`); arXiv math.OC (2019), `Nolcos_2019_Kolar.tex`
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers the entire paper under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using canonical coordinate jet bundles over `(z, t, x)` and
`ContDiffOn` ($C^\infty$) regularity throughout:

1. **Jet Bundles, Evolutionary Form, and Generalized Symmetries (Section 2, Eqs. (1)–(7))**:
   coordinate jet spaces `Jet0`, `Jet1`, `Jet2`, and arbitrary-order `JetR` with `C^∞`
   prolongations, total derivatives (`totalDz1`, `totalDt1`, `totalDz2`, `totalDt2`, `totalDzR`,
   `totalDtR`) satisfying Schwarz commutativity `totalDzR_totalDtR_comm`, full-rank Jacobian
   regularity (`HasFullRankJacobian1`, `HasFullRankJacobianR`), classical and generalized vector
   fields (`PdeVectorField`, `Gen1VectorField`, `GenVectorField`), evolutionary form $v_Q$,
   group-flow variation formulas (`deriv_eps_graph_eq_evolutionaryChar`,
   `hasDerivAt_comp_evolutionary_base`, `hasDerivAt_comp_jet1_evolutionary`,
   `hasDerivAt_comp_jetR_of_graph_flow`), Olver's Proposition 5.5 (`isPdeInfSymmetryOn1_iff_evolutionary`,
   `isPdeInfSymmetryOnR_iff_evolutionary`), boundary-condition infinitesimal symmetry
   `IsPdeWithBcInfSymmetry1` / `IsPdeWithBcInfSymmetryR`, necessity of $v_Q$ for boundary
   conditions (`essential_evolutionary_for_bc_witnesses`), and strict sufficiency vs. necessity
   relative to the relaxed boundary-solution criterion (`not_isPdeWithBcInfSymmetry1_of_relaxed`).
2. **Observability & Absence of Vertical Classical Symmetries (Section 3, Eqs. (8)–(15))**:
   input-output and autonomous observability definitions (`IsIoIndistinguishable`, `IsIoObservable`,
   `IsAutonomousIndistinguishable`, `IsAutonomousObservable`, `IsPdeBoundaryTraj`,
   `IsPdeBoundaryObservable`), symmetry-to-non-observability principles
   (`not_isIoObservable_of_symmetry`, `not_isPdeBoundaryObservable_of_symmetry_family`), proof that
   the nonlinear transport PDE $\partial_t x = (x + 1)\partial_z x$ admits no nontrivial vertical
   classical infinitesimal symmetry (`no_nontrivial_vertical_classical_symmetry`,
   `no_nontrivial_vertical_classical_symmetry_exampleDom`), and explicit verification of the
   non-vertical symmetry $v = z x\,\partial_z + (x + 1) x\,\partial_x$, its evolutionary form
   $v_Q = (x + 1 - z x_z)x\,\partial_x$, boundary-condition invariance at $z = 1$, and point-output
   invariance for $y(t) = (\partial_z x / x)|_{z=0}$.
3. **Explicit Symmetry Group Action & Unconditional Non-Observability (Section 3, Eq. (16))**:
   whereas the source paper confines itself to checking the infinitesimal symmetry conditions and
   notes that integrating the evolutionary Cauchy problem Eq. `(16)` lies beyond its
   scope, this formalization constructs a global $C^\infty$ 1-parameter symmetry family `gammaSymm`
   on an open cuboid `paramBox` around $[0, 1] \times \{0\} \times \{0\}$ via the implicit function
   theorem, verifies the PDE, boundary condition, Cauchy problem, $z = 0$ strict positivity,
   exact $\varepsilon$-invariance of the point output, and nontriviality on $(0, 1)$, combines these
   with an $L^2$ energy-method uniqueness proof `example_pde_solution_unique_on_Icc` on
   $[0, 1] \times [0, T]$, and deduces unconditional non-observability (`example_pair_indistinguishable`,
   `not_isExampleObservableOn`, `not_isExampleObservable`).

## Section-to-Module Mapping

| Source Section / Equations (`Nolcos_2019_Kolar.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §2 Jet coordinates & regularity (Eq. `(4)`) | [`Papers/arxiv_1905_10933/JetSpaces.lean`](Papers/arxiv_1905_10933/JetSpaces.lean) | `Jet0`, `Jet1`, `Jet2`, `JetR`, `jet1Lift`, `jetRLift`, `totalDz2`, `totalDt2`, `totalDzR`, `totalDtR`, `totalDzR_totalDtR_comm`, `HasFullRankJacobian1`, `HasFullRankJacobianR`, `wavePde_hasFullRankJacobian1` |
| §2 Eqs. (1)–(7) | [`Papers/arxiv_1905_10933/GeneralizedSymmetry.lean`](Papers/arxiv_1905_10933/GeneralizedSymmetry.lean) | `PdeVectorField`, `Gen1VectorField`, `GenVectorField`, `evolutionaryChar`, `evolutionaryForm`, `deriv_eps_graph_eq_evolutionaryChar`, `hasDerivAt_comp_evolutionary_base`, `hasDerivAt_comp_jet1_evolutionary`, `hasDerivAt_comp_jetR_of_graph_flow`, `isPdeInfSymmetryOn1_iff_evolutionary`, `isPdeInfSymmetryOnR_iff_evolutionary`, `IsPdeWithBcInfSymmetry1`, `IsPdeWithBcInfSymmetryR`, `not_isPdeWithBcInfSymmetry1_of_relaxed`, `essential_evolutionary_for_bc_witnesses` |
| §3 Eq. (16) group action | [`Papers/arxiv_1905_10933/GroupAction.lean`](Papers/arxiv_1905_10933/GroupAction.lean) | `baseProfile`, `paramBox`, `gammaSymm`, `contDiffOn_gammaSymm`, `gammaSymm_pde`, `gammaSymm_bc`, `gammaSymm_cauchy`, `gammaSymm_init`, `gammaSymm_zero_pos`, `gammaSymm_output_eq`, `gammaSymm_init_ne` |
| §3 Eqs. (8)–(16) observability | [`Papers/arxiv_1905_10933/Observability.lean`](Papers/arxiv_1905_10933/Observability.lean) | `IsIoIndistinguishable`, `IsIoObservable`, `IsPdeBoundaryTraj`, `IsPdeBoundaryObservable`, `not_isIoObservable_of_symmetry`, `not_isPdeBoundaryObservable_of_symmetry_family`, `exampleDelta`, `exampleDeltaBC`, `exampleOutput`, `no_nontrivial_vertical_classical_symmetry`, `no_nontrivial_vertical_classical_symmetry_exampleDom`, `exampleVecField`, `lieDeriv1_exampleVecField_exampleDelta`, `lieDeriv1Gen_ev_exampleDeltaBC_at_one`, `lieDeriv1Gen_ev_exampleOutput_at_zero`, `example_pde_solution_unique_on_Icc`, `example_pair_indistinguishable`, `not_isExampleObservableOn`, `not_isExampleObservable` |
