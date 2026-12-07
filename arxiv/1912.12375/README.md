# Self-Similarity in the Kepler-Heisenberg Problem (`arxiv-1912.12375`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Victor Dods and Corey Shanbrom, *Self-similarity in the Kepler-Heisenberg problem*,
> Journal of Nonlinear Science **31** (2021), Art. 50 (`arXiv:1912.12375v2`,
> DOI: `10.1007/s00332-021-09709-1`).

## Formalization Notes

Read against the compiled LaTeX source `self_sim_jnls_revision.tex`
(lines 1–801) of:

> Victor Dods and Corey Shanbrom, *Self-similarity in the Kepler-Heisenberg problem*,
> Journal of Nonlinear Science **31** (2021), Art. 50 (`arXiv:1912.12375v2`,
> DOI: `10.1007/s00332-021-09709-1`).

All proved theorems in `Papers.arxiv_1912_12375` hold under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Below we record three formula/index discrepancies in the
compiled TeX, together with their compiling genuine-carrier counterexamples and repaired
statements.

---

### 1. Potential Normalization in Proposition 3.2 (lines 249–263)

- **Compiled source display** (`self_sim_jnls_revision.tex`, lines 252–261):
  $$H(s, \theta, u, p_s, p_\theta, p_u) = \exp(-2s)\left(\frac{1}{2} p^T M(u) p - \frac{1}{4\pi}\right).$$
- **Note**: In Section 1 (line 71), the Hamiltonian is defined with potential
  $$U = -\frac{1}{8\pi\sqrt{(x^2 + y^2)^2 + 16 z^2}} = -\frac{1}{8\pi}\exp(-2s) = \frac{1}{2}\exp(-2s)\left(-\frac{1}{4\pi}\right).$$
  When moving the factor $\frac{1}{2}$ inside the parentheses in Proposition 3.2, the constant term
  $-\frac{1}{4\pi}$ was not multiplied by $\frac{1}{2}$ (resulting in $-\frac{1}{4\pi}\exp(-2s)$
  rather than $-\frac{1}{8\pi}\exp(-2s)$). Notably, the subsequent zero-energy calculations in
  Section 5.1 (`H = 0`, lines 488–567) use the intended equation $p^T M(u) p = \frac{1}{4\pi}$.
- **Counterexamples & repair in Lean**:
  - Literal display: `Papers.arxiv_1912_12375.propCoordHLiteral` (`Coordinates.lean`).
  - Genuine off-$z$-axis counterexample:
    `Papers.arxiv_1912_12375.propCoordH_literal_counterexample` (`Coordinates.lean`) and
    zero-energy $A$-orbit counterexample
    `Papers.arxiv_1912_12375.propCoordH_zero_energy_counterexample` (`OrbitExistence.lean`).
  - Amended identity: `Papers.arxiv_1912_12375.keplerHeisenbergH_eq_coordForm`
    (`Coordinates.lean`), proving
    $$H = \frac{1}{2}\exp(-2s)\left(p^T M(u) p - \frac{1}{4\pi}\right).$$

---

### 2. Shift Exponent and Symmetry Iteration in Theorem 4.1 (lines 278–292) and Section 5.2 (lines 669–696)

- **Compiled source displays** (`self_sim_jnls_revision.tex`, lines 285, 289, 291, and 669–688):
  In Theorem 4.1, the time map and self-similarity equation are written as
  $$\tau(t) = t_0 + (t_2 - t_0)\frac{1 - \lambda^{2\xi(t) + 2\lfloor\xi(t)\rfloor}}{1 - \lambda^2} \quad (\text{with }\tau(t) = t\text{ if }\lambda = 1), \qquad c(t) = \rho_\varphi \circ \delta_\lambda \circ c \circ \tau(t),$$
  and in Section 5.2 (Equations (6) and (7), lines 675–688) the $k$-th
  piece of $C$ is written as $C(t) = \rho_\varphi \circ \delta_\lambda \circ c \circ \tau_k(t)$
  (with upper summation index $k < 0$ in Equation (7)).
- **Note**:
  1. For $t$ in the $k$-th shifted fundamental domain $[\tau_k(t_0), \tau_k(t_2))$ (where
     $k = \lfloor\xi(t)\rfloor \in \mathbb{Z}$), returning $t$ to the base fundamental domain
     $[t_0, t_2)$ requires shifting by $-k = -\lfloor\xi(t)\rfloor$ domains (`tauFund`, with
     $-2\lfloor\xi(t)\rfloor$ in the exponent for $\lambda \ne 1$ and
     $t - \lfloor\xi(t)\rfloor(t_2 - t_0)$ for $\lambda = 1$), whereas $+2\lfloor\xi(t)\rfloor$
     equals $\tau_{\lfloor\xi(t)\rfloor}(t)$ and maps every point with $\lfloor\xi(t)\rfloor \ne 0$
     outside $[t_0, t_2)$.
  2. Replicating $c|_{[t_0, t_2)}$ onto the $k$-th shifted domain requires applying the $k$-th
     iterate $(\rho_\varphi \circ \delta_\lambda)^k = \rho_{k\varphi} \circ \delta_{\lambda^k}$ to
     $c(\tau_{-k}(t))$. In particular, at $t = t_0 \in [t_0, t_2)$ ($k = 0$), the literal formula
     asserts $c(t_0) = \rho_\varphi(\delta_\lambda(c(t_0))) = c(t_2)$, which fails whenever
     $\lambda \ne 1$ (since $s(c(t_2)) = s(c(t_0)) + \log\lambda \ne s(c(t_0))$); and at
     $t = \tau_2(t_0)$ ($k = 2$), a single application of $\rho_\varphi \circ \delta_\lambda$ scales
     the Korányi gauge by $\lambda$ rather than $\lambda^2$. Equivalently, if one keeps the first
     power $\rho_\varphi \circ \delta_\lambda$ globally on $I$, the corresponding time map is the
     uniform single-step shift $\tau_{-1}(t)$ rather than a floor-indexed return map.
  3. For negative domain indices $k = -m$ ($m \in \mathbb{N}$), the left endpoint of the shifted
     fundamental domain is $t_0 - (t_2 - t_0)\sum_{i=1}^m \lambda^{-2i} = t_2 - (t_2 - t_0)\sum_{i=0}^m \lambda^{-2i}$.
- **Counterexamples & repairs in Lean**:
  - Literal time map: `Papers.arxiv_1912_12375.paperTauLiteral` and
    `Papers.arxiv_1912_12375.paperTauLiteral_not_mem_Ico_of_floor_ne_zero`
    (`TimeReparametrization.lean`).
  - Genuine maximal $A$-orbit counterexample satisfying all hypotheses of Theorem 4.1 (and
    simultaneously refuting both literal Theorem 4.1 at $t = t_0$ and the un-iterated formula in
    Equation (6) at $t = \tau_2(t_0)$):
    `Papers.arxiv_1912_12375.main_thm_literal_counterexample` (`OrbitExistence.lean`).
  - Amended theorems: `Papers.arxiv_1912_12375.self_similar_of_consecutive_zeros`
    (`SelfSimilarity.lean`, proving both the fundamental-domain reconstruction
    $c(t) = \rho_{\lfloor\xi(t)\rfloor\varphi}(\delta_{\lambda^{\lfloor\xi(t)\rfloor}}(c(\tau_{\mathrm{fund}}(t))))$
    and the global single-step identity
    $c(t) = \rho_\varphi(\delta_\lambda(c(\tau_{-1}(t))))$ together with all integer-shift laws
    $c(\tau_m(t)) = \rho_{m\varphi}(\delta_{\lambda^m}(c(t)))$ on $I = I^*$),
    `Papers.arxiv_1912_12375.pastedCurve_eq_on_shifted_Icc` (`PastedTrajectory.lean`), and
    `Papers.arxiv_1912_12375.tauPsi_int_t₀_eq_sub_sum_neg` (`TimeReparametrization.lean`).

---

### 3. Intermediate Discriminant-Root Display in the Proof of Lemma 5.1 (lines 513–515)

- **Compiled source display** (`self_sim_jnls_revision.tex`, lines 513–515):
  Setting $\Delta(p_s) = \frac{1}{4\pi}\cos u - (\cos u\, p_s + \sin u\, p_\theta)^2 = 0$ is written
  as giving $p_s = -\tan u\, p_\theta \pm \sqrt{2\tan^2 u\, p_\theta^2 + \frac{1}{4\pi\cos u}}$.
- **Note**: Because $\cos u \cdot p_s + \sin u \cdot p_\theta = \cos u\,(p_s + \tan u\, p_\theta)$,
  the exact roots of $\Delta(p_s) = 0$ for $\cos u > 0$ are
  $p_s = -\tan u\, p_\theta \pm \sqrt{\frac{1}{4\pi\cos u}}$, whereas substituting the displayed
  expression into $\Delta(p_s)$ yields $-2\sin^2 u\, p_\theta^2 \ne 0$ whenever $\tan u \ne 0$ and
  $p_\theta \ne 0$. Because $2\tan^2 u\, p_\theta^2 \ge 0$, the inequality stated in Lemma 5.1
  itself (lines 446–450) remains valid as a consequence of the sharper bound, and agrees with the
  sharp bound on the equatorial plane $u = 0$ used in Proposition 5.2.
- **Counterexamples & repairs in Lean**:
  - Genuine $A$-orbit counterexample to the intermediate root display:
    `Papers.arxiv_1912_12375.jBounds_paper_root_aOrbit_counterexample` (`OrbitExistence.lean`),
    alongside `Papers.arxiv_1912_12375.jBoundsDiscriminant_paper_root_ne_zero`
    (`EndpointSymmetry.lean`).
  - Exact discriminant roots, sharp bound, and Lemma 5.1 bound:
    `Papers.arxiv_1912_12375.jBoundsDiscriminant_eq_zero_iff`,
    `Papers.arxiv_1912_12375.coordPs_sharp_bounds_of_zero_energy`, and
    `Papers.arxiv_1912_12375.coordPs_bounds_of_isAOrbit` (`EndpointSymmetry.lean`).

## Source & Attribution

- **Title**: *Self-similarity in the Kepler-Heisenberg problem*
- **Author(s)**: Victor Dods, Corey Shanbrom
- **Copyright**: Copyright © 2019–2021 Victor Dods, Corey Shanbrom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.12375v2 (`arXiv:1912.12375v2`, revision source
  `self_sim_jnls_revision.tex`;
  DOI: https://doi.org/10.1007/s00332-021-09709-1; *Journal of Nonlinear Science* **31** (2021),
  Art. 50)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjectures**: No open conjectures are assumed by any proved theorem, proposition, lemma,
  or corollary of the paper. The three open conjectures discussed in Section 2 of the paper
  (Conjectures 2.2, 2.3, and 2.4) are formalized as `Prop` definitions in
  `Papers/arxiv_1912_12375/SelfSimilarity.lean` together with the proved implication showing that
  Conjectures 2.2 and 2.3 jointly imply Conjecture 2.4 via Theorem 2.1.
- **Numerical figures**: Figures 1–3 in the LaTeX source are illustrative numerical trajectory plots
  (referenced externally via unbundled `.pdf` graphics); all mathematical definitions, statements,
  table stratifications, and proofs in the compiled text (`self_sim_jnls_revision.tex`, lines
  1–801) are formalized in full, with formula discrepancies documented in
  `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1912_12375/System.lean` | Symmetric Heisenberg geometry (`ConfigSpace ≃ TauCeti.Nil`, `horizX`, `horizY`, `horizontalDistribution`), symplectic phase space (`PhaseSpace`, `sympForm`), Hamiltonian $H = K + U$ and vector field (`keplerHeisenbergH`, `hamiltonianField`), Carnot dilations and $z$-axis rotations (`carnotDilation`, `zAxisRotation`), conserved integrals (`angMom`, `dilMom`, $\dot{J} = 2H$), maximal orbits (`IsKhOrbitOn`, `IsMaximalKhOrbit`, `eqOn_of_isKhOrbitOn`, `exists_isMaximalKhOrbit`, compact escape), and $A$-orbit predicates (`IsAOrbit`, `IsConsecutiveZeros`). |
| `Papers/arxiv_1912_12375/Coordinates.lean` | Adapted Darboux coordinates $(s, \theta, u, p_s, p_\theta, p_u)$, inverse coordinate chart (`chartToPhaseSpace`, `chartMap`, `sympForm_fderiv_chartMap`), rotation/dilation coordinate transformation laws, continuous polar angle lift (`angleLift`), adapted-coordinate Hamiltonian (`coordMatrix`, `coordQuadraticForm`, `keplerHeisenbergH_eq_coordForm`), and coordinate ODEs. |
| `Papers/arxiv_1912_12375/TimeReparametrization.lean` | Collision time (`collisionTime`), logarithmic time coordinate (`xi`), one-parameter affine shift group (`tauPsi`, `tauPsiHom`), fundamental-domain return map (`tauFund`), maximal domain (`maximalDomain`), geometric-series interval endpoints, fixed-point uniqueness (`tauPsi_fixed_point_iff`), and collision-time limits. |
| `Papers/arxiv_1912_12375/EndpointSymmetry.lean` | Zero-energy quadratic momentum identity, sharp and paper-stated dilational-momentum bounds (`coordPs_sharp_bounds_of_zero_energy`, `coordPs_bounds_of_isAOrbit`), uniform bound $\lvert J \rvert \le (2\sqrt{\pi})^{-1}$ (`abs_dilMom_le_of_isAOrbit`), equatorial velocity sign alternation, endpoint symmetry (`endpoint_eq_zAxisRotation_carnotDilation`), and fundamental-pair extraction (`exists_fundamental_pair_of_isAOrbit`). |
| `Papers/arxiv_1912_12375/PastedTrajectory.lean` | Piecewise self-similar extension (`pastedCurve`), global continuity (`continuousOn_pastedCurve`), Hamilton's equations and $C^\infty$ smoothness (`isKhOrbitOn_pastedCurve`, `contDiffOn_pastedCurve`), collision/unboundedness limits, and Picard-Lindelöf maximal-domain identification (`eq_pastedCurve_and_maximalDomain`). |
| `Papers/arxiv_1912_12375/DilationSign.lean` | Symplectic $(y, z)$-reflection and anti-symplectic time-reversal symmetries, unit-circle phase invariant and Lyapunov primitive, and the exact sign trichotomy relating $J$ and $\lambda$ (`dilMom_neg_iff_exp_coordS_lt_one`, `dilMom_pos_iff_one_lt_exp_coordS`, `dilMom_eq_zero_iff_exp_coordS_eq_one`). |
| `Papers/arxiv_1912_12375/SelfSimilarity.lean` | Main self-similarity theorems (`self_similar_of_consecutive_zeros`, `isSelfSimilarOrbit_of_isAOrbit`), quasi-periodicity at $J = 0$ (`isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero`), finite-time collision and geometric series (`hasSum_collisionTime_sub`, `finite_time_collision_of_isAOrbit`), three-family stratification (`aOrbit_stratification`), and Section 2 open conjectures (`ZAxisZeroEnergySelfSimilarConjecture`, `OffZAxisZeroEnergyOscillatoryConjecture`, `ZeroEnergySelfSimilarConjecture`, `zeroEnergySelfSimilar_of_conjectures`). |
| `Papers/arxiv_1912_12375/OrbitExistence.lean` | Closed-form planar radial zero-energy $A$-orbit attaining $\lvert J \rvert = (2\sqrt{\pi})^{-1}$ (`planarRadialOrbit`), closed-form stationary $z$-axis negative-energy orbit (`zAxisStationaryOrbit`), existence of genuine oscillatory $A$-orbits for every $\lvert J \rvert < (2\sqrt{\pi})^{-1}$ across all three strata (`exists_oscillatory_aOrbit_with_dilMom`), and genuine-orbit counterexamples to literal preprint displays. |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_1912_12375`.

| Source item (`self_sim_jnls_revision.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 (lines 62–91): Heisenberg sub-Riemannian structure, Kepler-Heisenberg Hamiltonian $H = K + U$, dilations $\delta_\lambda$, angular momentum $p_\theta$, dilational momentum $J$, conservation laws, and $\dot{J} = 2H$ | `System.lean` | `ConfigSpace`, `configToNil`, `horizX`, `horizY`, `horizontalDistribution`, `nil_inner_of_mem_horizontalDistribution`, `PhaseSpace`, `sympForm`, `keplerHeisenbergH`, `hamiltonianField`, `carnotDilation`, `angMom`, `dilMom`, `keplerHeisenbergH_eq_of_isKhOrbitOn`, `angMom_eq_of_isKhOrbitOn`, `hasDerivAt_dilMom_of_isKhOrbitOn`, `dilMom_eq_of_zero_energy` |
| Section 2 (lines 107–116), Theorem 2.1: definition of $A$-orbit (`A1`–`A3`) and self-similarity of every Kepler-Heisenberg $A$-orbit | `System.lean`, `SelfSimilarity.lean` | `IsAOrbit`, `IsSelfSimilarOrbit`, `isSelfSimilarOrbit_of_isAOrbit` |
| Section 2 (lines 138, 161): stationary $z$-axis negative-energy orbits and degenerate planar radial $z \equiv 0$ zero-energy orbits | `OrbitExistence.lean` | `zAxisStationaryOrbit`, `isMaximalKhOrbit_zAxisStationaryOrbit`, `keplerHeisenbergH_zAxisStationaryOrbit_neg`, `planarRadialOrbit`, `isMaximalKhOrbit_planarRadialOrbit`, `isAOrbit_planarRadialOrbit` |
| Section 2 (lines 147–169), Conjectures 2.2, 2.3, and 2.4 | `SelfSimilarity.lean`, `OrbitExistence.lean` | `ZAxisZeroEnergySelfSimilarConjecture`, `OffZAxisZeroEnergyOscillatoryConjecture`, `ZeroEnergySelfSimilarConjecture`, `zeroEnergySelfSimilar_of_conjectures`, `exists_oscillatory_aOrbit_with_dilMom` |
| Section 3 (lines 176–247), Proposition 3.1: lifted $z$-axis rotation $\rho_\varphi$, adapted coordinates $(s, \theta, u, p_s, p_\theta, p_u)$, canonical Darboux property, $p_s = J$, and coordinate shifts under $\rho_\varphi$ and $\delta_\lambda$ | `System.lean`, `Coordinates.lean` | `zAxisRotation`, `sympForm_zAxisRotation`, `sympForm_carnotDilation`, `coordS`, `coordU`, `coordPs`, `coordPtheta`, `coordPu`, `coordThetaPrincipal`, `coordThetaCircle`, `chartToPhaseSpace`, `chartMap`, `sympForm_fderiv_chartMap`, `zAxisRotation_chartToPhaseSpace`, `carnotDilation_chartToPhaseSpace`, `coordS_carnotDilation`, `coordThetaCircle_zAxisRotation` |
| Section 3 (lines 249–263), Proposition 3.2: Hamiltonian in adapted coordinates (see `## Formalization Notes` §1) | `Coordinates.lean`, `OrbitExistence.lean` | `coordMatrix`, `coordQuadraticForm`, `keplerHeisenbergH_eq_coordForm`, `propCoordHLiteral`, `propCoordH_literal_counterexample`, `propCoordH_zero_energy_counterexample` |
| Section 4 (lines 278–292), Theorem 4.1: explicit self-similarity formula on maximal domain $I$ for consecutive zeros $t_0, t_1, t_2$ (see `## Formalization Notes` §2) | `SelfSimilarity.lean`, `OrbitExistence.lean` | `self_similar_of_consecutive_zeros`, `isSelfSimilarOrbit_iff_tauPsi_int`, `main_thm_literal_counterexample` |
| Section 4 (lines 313–319), Corollary 4.2: every $A$-orbit with $J = 0$ is quasi-periodic | `SelfSimilarity.lean` | `IsQuasiPeriodicOrbit`, `isQuasiPeriodicOrbit_of_isAOrbit_of_dilMom_eq_zero`, `isQuasiPeriodicOrbit_of_isAOrbit`, `quasi_periodic_coords_of_isAOrbit` |
| Section 4 (lines 321–331), Corollary 4.3: finite-time collision and geometric series $t_{\mathrm{col}} = t_0 + (t_2 - t_0)/(1 - \lambda^2)$ | `SelfSimilarity.lean` | `ApproachesOrigin`, `HasFiniteFutureCollision`, `HasFinitePastCollision`, `hasSum_collisionTime_sub`, `finite_time_collision_of_isAOrbit`, `not_infinite_future_collision_of_isAOrbit`, `not_infinite_past_collision_of_isAOrbit` |
| Section 4 (lines 335–355), Corollary 4.4 & Table 1: stratification of $A$-orbits by sign of $J$ and $\lambda - 1$ | `DilationSign.lean`, `SelfSimilarity.lean`, `OrbitExistence.lean` | `dilMom_neg_iff_exp_coordS_lt_one`, `dilMom_pos_iff_one_lt_exp_coordS`, `dilMom_eq_zero_iff_exp_coordS_eq_one`, `aOrbit_family_trichotomy`, `aOrbit_stratification`, `exists_future_collision_aOrbit`, `exists_quasi_periodic_aOrbit`, `exists_past_collision_aOrbit` |
| Section 5.1 (lines 445–529), Lemma 5.1: pointwise bounds on $p_s$ (see `## Formalization Notes` §3) | `EndpointSymmetry.lean`, `OrbitExistence.lean` | `jBoundsDiscriminant`, `jBoundsDiscriminant_eq_zero_iff`, `coordPs_sharp_bounds_of_zero_energy`, `coordPs_bounds_of_zero_energy`, `coordPs_bounds_of_isAOrbit`, `jBounds_paper_root_aOrbit_counterexample` |
| Section 5.1 (lines 531–537), Proposition 5.2: uniform bound $\lvert J \rvert \le \frac{1}{2\sqrt{\pi}}$ on $A$-orbits (and sharpness) | `EndpointSymmetry.lean`, `OrbitExistence.lean` | `abs_dilMom_le_of_zero_z`, `abs_dilMom_le_of_isAOrbit`, `exists_isAOrbit_attaining_dilMom_bound` |
| Section 5.1 (lines 543–639), Lemma 5.3: endpoint relation $c(t_2) = \rho_\varphi \circ \delta_\lambda \circ c(t_0)$ | `EndpointSymmetry.lean` | `coordPu_eq_of_isConsecutiveZeros`, `endpoint_eq_zAxisRotation_carnotDilation`, `exists_fundamental_pair_of_isAOrbit` |
| Section 5.2 (lines 655–666), Lemma 5.4: group homomorphism $\psi \mapsto \tau_\psi$, interval shifts, and unique fixed point $t_{\mathrm{col}}$ | `TimeReparametrization.lean` | `tauPsiHom`, `tauPsi_add`, `tauPsiEquiv_symm`, `tauPsi_zero`, `tauPsi_image_Icc`, `tauPsi_int_t₀_eq_sum_pos`, `tauPsi_int_t₂_eq_sum_pos`, `tauPsi_int_t₀_eq_sub_sum_neg`, `tauPsi_fixed_point_iff` |
| Section 5.2 (lines 699–705), Proposition 5.5: continuity of the pasted curve $C$ | `PastedTrajectory.lean` | `pastedCurve`, `continuousOn_pastedCurve` |
| Section 5.2 (lines 707–719), Proposition 5.6: smoothness of $C$ and satisfaction of Hamilton's equations | `PastedTrajectory.lean` | `isKhOrbitOn_pastedCurve`, `contDiffOn_pastedCurve` |
| Section 5.3 (lines 722–726): Picard-Lindelöf uniqueness and maximal-domain identification $C = c$ on $I$ | `System.lean`, `PastedTrajectory.lean` | `eqOn_of_isKhOrbitOn`, `eq_pastedCurve_and_maximalDomain` |
