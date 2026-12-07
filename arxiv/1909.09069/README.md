# Optimal-Time Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States* (`arXiv:1909.09069v1`).

## Formalization Notes

The notes below record five mathematical statement discrepancies in the compiled source `OptimalTrajVRS.tex` (`arXiv:1909.09069v1`, 2019-09-19), together with verified Lean counterexamples and amended formulations.

### 1. Definition 1 / Eq. (9) Sign Convention (Section III, lines 254–262)

- **Source location:** `OptimalTrajVRS.tex`, lines 254–262 (Definition 1, Eq. (9)).
- **Printed statement:**
  $$|v_H| \tan 20^\circ \ge v_z, \quad \forall v_z \le 0,\; v_H \in \mathbb{R}.$$
- **Discrepancy:** Under the Section II–III convention where upward airflow/climb is positive and descent corresponds to `v_z ≤ 0`, any `(v_H, v_z)` with `v_z ≤ 0` automatically satisfies `v_z ≤ 0 ≤ |v_H| tan 20°`, making the stated inequality trivially true for all descent velocities, including pure vertical descent (`v_H = 0, v_z ≤ 0`). In Section IV (Section IV-A onward), the authors use the NED body-fixed downward-positive `z` convention in which upright descent corresponds to `v_z > 0` and the boundary condition reads `v_z ≤ |v_H| tan 20°`.
- **Lean witness & repair:**
  - Disproof of literal quantifier: `Papers.arxiv_1909_09069.paperLiteralDef1Constraint_always_true` ([`VRSModel.lean`](Papers/arxiv_1909_09069/VRSModel.lean)).
  - Amended formulation: `Papers.arxiv_1909_09069.IsBodyFrameVRSSafe` (`v_z ≤ |v_H| tan 20°` in NED downward convention, [`VRSModel.lean`](Papers/arxiv_1909_09069/VRSModel.lean)).

### 2. Inertial-to-Body Velocity Matrix (`R_b^I` vs `R_I^b`, Section IV-B, Eq. (25), lines 493–511)

- **Source location:** `OptimalTrajVRS.tex`, lines 493–511 (Eq. (25), immediately preceding Eq. (26)).
- **Printed statement:**
  $$\begin{pmatrix} v_H \\ v_z \end{pmatrix} = \begin{bmatrix} \cos\phi & -\sin\phi \\ \sin\phi & \cos\phi \end{bmatrix} \begin{pmatrix} V_Y \\ V_Z \end{pmatrix}.$$
- **Discrepancy:** Under the 3D-to-2D roll rotation `R_b^I(φ) = R_x(φ)` used in Eq. (10) and Eq. (19), the sub-block transforming body vectors to inertial vectors is `[[cos φ, -sin φ], [sin φ, cos φ]]`. The inverse transformation from inertial `(V_Y, V_Z)` to body `(v_H, v_z)` is its transpose `R_I^b(φ) = (R_x(φ))ᵀ = [[cos φ, sin φ], [-sin φ, cos φ]]`. For example, at roll angle `φ = π/6` and pure downward inertial descent `(V_Y, V_Z) = (0, 1)`, the printed matrix produces `v_H = -1/2` whereas `(R_x(π/6))ᵀ [0, 1]ᵀ` has `v_H = +1/2`.
- **Lean witness & repair:**
  - Counterexample: `Papers.arxiv_1909_09069.paperLiteralPlanarBodyVel_ne_planarBodyVel` ([`PlanarDynamicsOCP.lean`](Papers/arxiv_1909_09069/PlanarDynamicsOCP.lean)).
  - Amended formulation: `Papers.arxiv_1909_09069.planarBodyVel` and exact 3D projection match `Papers.arxiv_1909_09069.planarBodyVel_eq_rollTranspose` ([`PlanarDynamicsOCP.lean`](Papers/arxiv_1909_09069/PlanarDynamicsOCP.lean)).

### 3. Path Constraint `C(V_Y, V_Z, φ) ≥ 0` (Eq. (26), Section IV-B, lines 513–519)

- **Source location:** `OptimalTrajVRS.tex`, lines 513–519 (Eq. (26)).
- **Printed statement:** Require `C(V_Y, V_Z, φ) ≥ 0`, where
  $$C(V_Y, V_Z, \phi) = V_Z (1 - B \tan\phi) - V_Y (B + \tan\phi), \qquad B = \tan 20^\circ.$$
- **Discrepancy:** Algebraically, whenever `cos φ ≠ 0`, `C(V_Y, V_Z, φ) = (v_z - v_H B) / cos φ` where `(v_H, v_z) = R_I^b(φ) (V_Y, V_Z)`. Compared with `v_z ≤ |v_H| B`, this expression drops the absolute value `|v_H|`, reverses the sign of `v_z - v_H B`, and divides by `cos φ`. Consequently, for `φ = 0`:
  1. Pure vertical descent `(V_Y, V_Z) = (0, 2)` yields `C(0, 2, 0) = 2 ≥ 0`, although it lies strictly inside the prohibited VRS cone.
  2. Safe vertical climb `(V_Y, V_Z) = (0, -1)` yields `C(0, -1, 0) = -1 < 0`, falsely violating `C ≥ 0`.
  3. Safe right-oblique descent `(V_Y, V_Z) = (10, 1)` yields `C(10, 1, 0) = 1 - 10 tan 20° < 0`, even though `1 ≤ 10 tan 20°`.
- **Lean witnesses & repair:**
  - Algebraic identity and counterexamples: `Papers.arxiv_1909_09069.paperLiteralConstraintC_eq_div_cos`, `Papers.arxiv_1909_09069.paperLiteralConstraintC_accepts_vertical_descent`, `Papers.arxiv_1909_09069.paperLiteralConstraintC_rejects_safe_vertical_climb`, and `Papers.arxiv_1909_09069.paperLiteralConstraintC_rejects_right_oblique_descent` ([`PlanarDynamicsOCP.lean`](Papers/arxiv_1909_09069/PlanarDynamicsOCP.lean)).
  - Repaired path constraint used throughout all 2D feasibility and maneuver theorems: `Papers.arxiv_1909_09069.IsPlanarVRSSafe` ([`PlanarDynamicsOCP.lean`](Papers/arxiv_1909_09069/PlanarDynamicsOCP.lean)).

### 4. Costate ODE `λ̇_φ` Sign (Eqs. (29)–(30), Section IV-B, lines 578–579)

- **Source location:** `OptimalTrajVRS.tex`, lines 571–581 (costate system in Eq. (30) derived from Eq. (29)).
- **Printed statement:**
  $$\dot{\lambda}_\phi = f_{\mathrm{coll}}(-\lambda_{v_Y}\cos\phi - \lambda_{v_Z}\sin\phi) - \frac{\lambda_C}{\cos^2\phi}(V_Z B - V_Y).$$
- **Discrepancy:** Differentiating Eq. (29) with respect to `φ` gives
  $$\frac{\partial H}{\partial \phi} = f_{\mathrm{coll}}(\lambda_{V_Y}\cos\phi + \lambda_{V_Z}\sin\phi) - \frac{\lambda_C}{\cos^2\phi}(V_Z B + V_Y),$$
  so the Pontryagin adjoint equation `λ̇_φ = -∂H/∂φ` has `+λ_C / cos² φ * (V_Z B + V_Y)`, rather than `-λ_C / cos² φ * (V_Z B - V_Y)`. At `f_coll = 0, φ = 0, V_Y = 0, V_Z = 1, λ_C = 1`, `-∂H/∂φ = +tan 20° > 0`, whereas the printed expression evaluates to `-tan 20° < 0`.
- **Lean witness & repair:**
  - Exact derivative and discrepancy witness: `Papers.arxiv_1909_09069.hasDerivAt_planarHamiltonian_roll` and `Papers.arxiv_1909_09069.costatePhiDeriv_discrepancy_example` ([`PlanarDynamicsOCP.lean`](Papers/arxiv_1909_09069/PlanarDynamicsOCP.lean)).

### 5. Parrot Mambo Hover Induced Velocity (Section V, line 804)

- **Source location:** `OptimalTrajVRS.tex`, line 804 (Section V, referring to Eq. (7)).
- **Printed statement:** Total mass `63 g`, rotor diameter `6.5 cm`, and "Using the equation (7), the induced velocity at hover is `1.54 m/s`."
- **Discrepancy:** With total mass `m = 0.063 kg`, `g = 9.81 m/s²`, standard air density `ρ = 1.2 kg/m³`, and a single rotor disk of radius `0.0325 m` (`A = π · 0.0325² m²`), Eq. (7) (`v_h = √(T_Hover / (2 ρ A))`) yields `v_h ≈ 8.80 m/s` using total hover thrust `T_Hover = mg`, or `v_h ≈ 4.40 m/s` per rotor (`T_Hover = mg / 4`). In either convention, `v_h > 4 m/s`, which exceeds the stated `1.54 m/s`.
- **Lean witness:** `Papers.arxiv_1909_09069.mambo_hoverInducedVelocity_gt_four` (`4 < hoverInducedVelocity mamboQuadcopterParams`, [`VRSModel.lean`](Papers/arxiv_1909_09069/VRSModel.lean)), evaluated on the per-rotor parameters `mamboQuadcopterParams` (`Defs.lean`).

## Source & Attribution

- **Title:** Optimal-time Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States
- **Authors:** Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty
- **Copyright:** Copyright © 2019 the authors, retained under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
- **Source:** [`https://arxiv.org/abs/1909.09069v1`](https://arxiv.org/abs/1909.09069v1) (`arXiv:1909.09069v1`, submitted 2019-09-19).
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), full legal text at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties:** The source preprint is provided as-is and without warranties of any kind (see Section 5 of the `CC BY 4.0` license).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv-1909.09069/`, `Papers/arxiv-1909.09069.lean`, and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing its mathematical models, differential equations, trajectory safety constraints, proofs, and statement discrepancies. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All Lean 4 theorems in `Papers/arxiv-1909.09069` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

**Formalized scope:**
- Momentum-theory hover induced velocity `v_h`, existence and multiplicity of solutions to the Glauert/Peters induced-velocity equation (universal existence via IVT, climb uniqueness for `v_z ≥ 0`, and two additional windmill-brake roots for `v_z < -2 v_h`), asymmetric Onera tip-vortex model (`InOneraCriticalRegion`, `InOneraVRS`, `InOneraTWS`), experimental `10%` fluctuation rule, and the simplified VRS/WBS constraint (`IsBodyFrameVRSSafe`), including non-convexity and impossibility of pure vertical upright descent.
- Full 3D Newton–Euler rigid-body dynamics on `SO(3)`, X-configuration motor torque allocation, rotational kinetic energy conservation under zero external torque, `SO(3)` preservation along `Ṙ = R S(ω)`, unit-quaternion kinematics `q̇ = G(q) ω` on `Quaternion ℝ` with norm conservation, and exact 3D-to-2D reduction under roll `R_x(φ)`.
- 2D state-space dynamics (`planarDynamics`), inertial-to-body velocity transformation (`planarBodyVel`), minimum-time Pontryagin Hamiltonian (`planarHamiltonian`), exact partial derivatives (`HasDerivAt`) for all five state coordinates, and admissible piecewise-`C¹` descent processes (`IsFeasiblePlanarDescentProcess`, `infPlanarDescentTime`). `PlanarBounds.phiBounds : Option (ℝ × ℝ)` models both bounded roll intervals (`some (phiMin, phiMax)`) and unrestricted roll (`none`, i.e., `φ ∈ ℝ` for flip maneuvers).
- Qualitative 2D maneuver theorems: impossibility of VRS-safe pure vertical upright descent, acceleration advantage of inverted flip maneuvers (`V̇_Z = f_coll + g > g` while remaining VRS-safe), explicit constructive 50-cycle piecewise-`C¹` 5 m descent feasibility in the narrowest corridor `Y ∈ [-2, 2]` (`exists_feasible_fiveMeter_narrow`), and all six Table 1–2 infimal-time monotonicity inequalities (including unrestricted `φ` for the two flip regimes).
- 3D wind-relative transformation and banked circular helix trajectories (`helixPos`, `helixVel`, `helixAccel`, `helixAttitude`), exact satisfaction of the 3D Newton–Euler force balance, VRS safety condition `vz0 ≤ |r ω| tan 20°`, unbounded speed growth of the Section V chirp reference (`chirpDesiredZ_exceeds_critical_speed`), and the Section V 5 m helix speedup comparison (`section5_helix_five_meters_demo`).

**Outside mathematical formalization scope:**
- Physical TU/e wind-tunnel measurements (Section III), Parrot Mambo flight hardware experiments (Section V), and numerical GPOPS-II collocation solve times reported in Table 2 (Section IV-B) are empirical/numerical artifacts rather than mathematical theorems and are not simulated in Lean; comparative infimal-time orderings across the Table 1–2 boxes are proved analytically in `NarrowCorridorFeasibility.lean`.

## Module Structure

| Source Section / Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Carriers, parameters, VRS angle, Table 1–2 boxes | [Defs.lean](Papers/arxiv_1909_09069/Defs.lean) | `Vec3`, `PlanarState`, `PlanarControl`, `QuadcopterParams`, `section2RotorParams`, `mamboQuadcopterParams`, `vrsSlope`, `PlanarBounds`, `table1Bounds`, `table2NarrowBounds` |
| Section II–III: Momentum theory, Onera & simplified VRS | [VRSModel.lean](Papers/arxiv_1909_09069/VRSModel.lean) | `hoverInducedVelocity`, `IsMomentumInducedVelocity`, `exists_isMomentumInducedVelocity`, `eq_of_isMomentumInducedVelocity_nonneg_vz`, `isMomentumInducedVelocity_vertical_windmill_two_roots`, `InOneraVRS`, `InOneraTWS`, `IsBodyFrameVRSSafe`, `not_convex_isBodyFrameVRSSafe` |
| Section IV-A: 3D Newton–Euler, quaternions & 2D reduction | [RigidBody3D.lean](Papers/arxiv_1909_09069/RigidBody3D.lean) | `totalInertialForce`, `xShapeMotorTorques`, `eulerTorqueRHS`, `hasDerivAt_rotationalKineticEnergy_zero_of_euler`, `so3_preserved_along_skew_ode`, `quatKinematicsG`, `hasDerivAt_normSq_of_quatKinematics`, `inertialAccel_rollSO3_eq_planar` |
| Section IV-B: 2D dynamics, VRS path constraint & PMP | [PlanarDynamicsOCP.lean](Papers/arxiv_1909_09069/PlanarDynamicsOCP.lean) | `planarDynamics`, `planarBodyVel`, `IsPlanarVRSSafe`, `paperLiteralConstraintC`, `planarHamiltonian`, `hasDerivAt_planarHamiltonian_roll`, `IsFeasiblePlanarDescentProcess`, `infPlanarDescentTime` |
| Section IV-B: Qualitative maneuvers & combinators | [PlanarManeuvers.lean](Papers/arxiv_1909_09069/PlanarManeuvers.lean) | `no_pure_vertical_descent`, `no_pure_vertical_descent_five_meters`, `planar_flip_inverted_accel_and_vrs_safe`, `concat_feasiblePlanarDescentProcess`, `shiftZ_feasiblePlanarDescentProcess`, `reflectY_feasiblePlanarDescentProcess` |
| Section IV-B, Tables 1–2: Narrow-corridor 5 m feasibility | [NarrowCorridorFeasibility.lean](Papers/arxiv_1909_09069/NarrowCorridorFeasibility.lean) | `exists_feasible_fiveMeter_narrow`, `infPlanarDescentTime_table2Medium_le_narrow`, `infPlanarDescentTime_table2Wide_le_medium`, `infPlanarDescentTime_table1_le_wide`, `infPlanarDescentTime_table1_freeY_le_fixedY`, `infPlanarDescentTime_table2FlipFixedY_le_table1`, `infPlanarDescentTime_table2FlipFreeY_le_table2FlipFixedY` |
| Section IV-C & V: 3D helix trajectories & flight experiments | [HelixAndExperiments.lean](Papers/arxiv_1909_09069/HelixAndExperiments.lean) | `relWindBody`, `IsThreeDimVRSSafe`, `helixPos`, `helixAttitude`, `helix_satisfies_3D_newton_euler`, `isThreeDimVRSSafe_helix_banked`, `chirpDesiredZ`, `chirpDesiredZ_exceeds_critical_speed`, `section5_helix_five_meters_demo` |
| Umbrella module | [arxiv-1909.09069.lean](Papers/arxiv_1909_09069/) | Re-exports all seven submodules |

## Non-Vacuity & Physical Instantiations

- Concrete physical quadcopter parameter bundles `section2RotorParams` (`isPhysical_section2RotorParams`, Section II Figs. 4–5) and `mamboQuadcopterParams` (`isPhysical_mamboQuadcopterParams`, Section V Parrot Mambo) satisfy positive mass, air density, disk area, gravity, and positive-definite inertia matrix `p.inertia.PosDef` (`Matrix.PosDef`).
- The 5 m descent optimal-control constraint system `IsFeasiblePlanarDescentProcess` is explicitly inhabited on the narrowest corridor `table2NarrowBounds` (`Y ∈ [-2, 2]`) by a constructive 50-cycle piecewise-`C¹` hover-to-hover zig-zag trajectory (`exists_feasible_fiveMeter_narrow`), establishing joint non-vacuity for every Table 1 and Table 2 box regime (including unrestricted roll `φ ∈ ℝ` in the flip regimes).
- The 3D Newton–Euler force balance (with strictly positive motor thrusts `∀ i, 0 < T i`) and `IsThreeDimVRSSafe` constraint are jointly inhabited at all times `t : ℝ` for any physical quadcopter by `section5_helix_five_meters_demo` (`r = 2 m`, `ω = 4 rad/s`, `v_{z0} = 2 m/s`, descending `5 m` in `2.5 s`).
