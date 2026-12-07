# Formalization of *Population collapse in Elite-dominated societies: A differential equations model without differential equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalized in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no custom axioms, and no external megatheorems. All formalized declarations reside in `namespace Papers.arxiv_1908_02870`.

## Formalization Notes

The notes below record compiled-source mathematical discrepancies and clarifications encountered while formalizing Naghmeh Akhavan and James A. Yorke, *"Population collapse in Elite-dominated societies: A differential equations model without differential equations"* (`arXiv:1908.02870v1`, submitted `2019-08-07`, `main.tex`). Each item gives the exact compiled source location, the discrepancy or clarification, a compiling Lean 4 counterexample or witness on genuine intended-domain objects satisfying all standing assumptions, and the sharp amended result proved in the formalization.

---

### 1. Per-capita derivative and boundedness guard in Hypothesis `H₂**` and Lemma 10 (`Section 8`, `lines 767–777`)

- **Source location**: `main.tex`, Section 8, displayed hypothesis `H₂**` (`lines 767–772`, `Eq. (8.1)`) and `Lemma 10` (`lines 775–777`).
- **Note**: Two clarifications are needed to align `H₂**` with its proof (`lines 779–793`) and its use in `Case 2` of `Theorem 3` (`line 808`):
  1. *Per-capita vs absolute derivative*: The compiled source prints the premise of `H₂**` as `|C'(t)| < \delta_2` (`line 767`), whereas the proof on `line 781` invokes uniform continuity of `C'/C` on `|C'(t)/C(t)| < \delta / 2` and `Case 2` on `line 808` uses `|C'(t_n)/C(t_n)| \le \delta_2`. Literally using `|C'(t)| < \delta_2` does not follow from `H₁*`, `H₂*`, and `H₃`: along any decaying bounded trajectory where `C(t) \to 0` while `C'(t)/C(t) = E'(t)/E(t) = -1` remains bounded away from `0`, `|C'(t)| = C(t)` becomes arbitrarily small while `(C/E)(t)` stays constant and never drops by `(1 + \varepsilon_2)^{-1}`.
  2. *Boundedness precondition (`H_B`)*: Both `H₁*` (uniform continuity of `C'/C`) and `H₂*` are explicitly gated on bounded trajectories (`lines 281–282`), and Lemma 10's proof uses both. Without an explicit boundedness guard `IsHB B C E →`, an unbounded trajectory such as `(B, C, E)(t) = (1, 1 + t, 1 + t)` vacuously satisfies `H₁*`, `H₂*`, and `H₃` while `|C'(t)/C(t)| = 1/(1 + t) \to 0` and `(C/E)(t) \equiv 1` never drops.
- **Counterexample (`ErrataAndDiscussion.lean`)**: `Papers.arxiv_1908_02870.h2StarStar_literal_counterexample` constructs the explicit `C^1` system `(R_B, R_C, R_E)(B, C, E) = (0, B - 2, (B - 2) + (B - 1)^2)` and trajectory `(B, C, E)(t) = (1, \exp(-t), \exp(-t))`, proves `IsHTrajectory R_B R_C R_E B C E` and `IsHStarTrajectory B C E` (including non-vacuous `H₂`: `R_C(2,1,1) = 0`, `R_E(2,1,1) = 1 > 0`), and shows that for all `\delta_2 > 0` and `\varepsilon_2 > 0` there exists `t \ge 0` with `|C'(t)| < \delta_2` and `(C/E)(t + 1) = (C/E)(t) = 1 \not< (1 + \varepsilon_2)^{-1} (C/E)(t)`.
- **Amended formalization (`HStarCollapse.lean`)**: `IsH2StarStar` includes the explicit boundedness guard `IsHB B C E →` and uses the relative rate `|derivWithin C (Ici 0) t / C t| \le \delta_2`, matching `line 808` and Section 8; `isH2StarStar_of_isH1Star_isH2Star_isH3` proves `Lemma 10` unconditionally from `IsH1Star`, `IsH2Star`, and `IsH3`. Because `Theorem 3` assumes `H_B`, this preserves `Theorem 3` at full strength.

---

### 2. Lyapunov domain `\Omega_V = \{E > 0\}` vs `\{C > 0, E > 0\}` in Section 7 (`lines 720, 735–755`)

- **Source location**: `main.tex`, Section 7, `line 720` (`\mathbf{V} := C/E` not defined when `E = 0`), `line 724` (`E > 0`), and `lines 735–755` (`Claim` and `Proof of Theorem 2`).
- **Note**: On `\Omega_F = [0, \infty)^3`, choosing `\Omega_V = \{(B, C, E) \in \Omega_F \mid E > 0\}` allows two-sided bounded trajectories in the boundary plane `\{C = 0, E > 0\}` where `\mathbf{V}(B, 0, E) = 0` identically, so `\dot{\mathbf{V}} = 0` even though `R_C(B, 0, E)` need not equal `R_E(B, 0, E)` and need not vanish. Consequently, the Section 7 Claim (`"There are no doubly bounded trajectories that stay in D for all time"`) fails on `\{E > 0\}` whenever `C = 0` admits a doubly bounded solution (e.g., `(0, 0, 1)`).
- **Counterexample (`ErrataAndDiscussion.lean`)**: `Papers.arxiv_1908_02870.section7_bkl_domain_counterexample` constructs the polynomial H-model system `(R_B, R_C, R_E)(B, C, E) = (0, B - 2, 2 B^2 - 3 B)` on `\Omega_F = [0, \infty)^3` together with the positive trajectory `(B, C, E)(t) = (1, \exp(-t), \exp(-t))`, proving full `IsHTrajectory R_B R_C R_E B C E`, non-vacuous `H₂` (`R_C(2,1,1) = 0, R_E(2,1,1) = 2 > 0`), `R_C \le R_E` everywhere on `\Omega_F`, and flow-invariance (`IsFlowInvariant`) of `\Omega_V' = \{B \ge 0, C \ge 0, E > 0\}` with `\nabla(C/E)\cdot F \le 0`, while proving that `Y(t) = (0, 0, 1)` is a doubly bounded two-sided solution in `lyapunovZeroSet \Omega_V' gradV F` with `R_C(0, 0, 1) = -2 \ne 0`.
- **Amended formalization (`HModelBKLCollapse.lean`)**: `tendsto_zero_of_isHTrajectory_via_bkl` takes `\Omega_V = \{(B, C, E) \mid B \ge 0, C > 0, E > 0\}` (so `\mathbb{E}_0 = \{C = 0 \lor E = 0\}` and the gradient identity `\dot{\mathbf{V}} = (R_C - R_E)(C/E)` forces `R_C = R_E` on `D`) and makes explicit the standing monotonicity hypothesis `\forall p \in \Omega, R_C p \le R_E p`, proving `C(t) \to 0` and `E(t) \to 0`. Note that `tendsto_zero_of_isHTrajectory` (`HStarCollapse.lean`) proves `Theorem 2` unconditionally without needing `R_C \le R_E` off the trajectory via reduction to `IsHStarTrajectory`.

---

### 3. Printed equilibrium equations in Section 9 (`Eqs. (9.5)` and `(9.7)–(9.10)`, `lines 851–868`)

- **Source location**: `main.tex`, Section 9, `lines 851–868` (`Eqs. (9.5)` and `(9.7)–(9.10)` in the regime `Z < 1, \kappa Z \le 1`).
- **Note**: Three algebraic discrepancies appear in the printed equilibrium formulas for `Eq. (9.1)` (`lines 829–837`) when `Z < 1, \kappa Z \le 1`:
  1. `Eq. (9.5)` (`line 851`) prints `G = \xi_1 + \frac{\xi_2 - \xi_1}{\rho} Z` with an extraneous `1/\rho` factor instead of `G(Z) = \xi_1 + (\xi_2 - \xi_1) Z` (`Eq. (5.6)`).
  2. `Eq. (9.10)` (`line 866`, fourth component) prints `E^e = \frac{\xi_1 - \xi_2}{\xi_1} B_{Stor}^e - C^e`, omitting the factor `1/\rho` in front of `B_{Stor}^e` coming from `Z = (B_{Stor}/\rho)/(C + \kappa E)`.
  3. `Eqs. (9.7)–(9.10)` (`lines 856–867`) solve a quadratic formula for `B_{Env}^e` (`(-L_3 - (\lambda L_1 - L_2)) / (2 L_1)`), whereas substituting `B_{Stor} = A B_{Env} u`, `C = B_0 u`, and `E = u \widehat{E}(u)` into the `E'=0` equilibrium equation `\xi_1(1 - \kappa) C = \mu E(C + \kappa E)` divides out a factor of `u = 1 - B_{Env}/\lambda > 0` once (`B_0 u` on the left, `u^2` on the right), leaving a genuine cubic polynomial in `u` (equivalently in `B_{Env}`) rather than a quadratic. (Also, `line 860` writes `for model (5.1)` where `Eq. (9.1)` is intended.)
- **Counterexample (`ErrataAndDiscussion.lean`)**: `Papers.arxiv_1908_02870.downwardMobility_printedEqs_counterexample` uses the valid Elite-dominated equilibrium witness `(B_{Env}, B_{Stor}, C, E) = (2, 2, 1, 1)` at `(\lambda, \gamma, \varepsilon, \rho, \nu, \sigma, \kappa, \xi_1, \xi_2, \mu) = (4, 2, 1/2, 2, 1, 1, 2, -1, 1, 1/3)` (`Z = 1/3 < 1`, `\kappa Z = 2/3 \le 1`) and proves all three printed expressions differ strictly from the true equilibrium values.
- **Amended formalization (`DownwardMobility.lean`)**: `isDownwardMobilityEq_iff_cubic` proves the exact `↔` characterization of positive equilibria in `Z < 1, \kappa Z \le 1` via the cubic equation in `u = 1 - B_{Env}/\lambda`, together with the regime boundary `\mu E \le \xi_2`; `isDownwardMobilityEq_of_lt_one_lt_kappa_mul` covers the complementary regime `Z < 1 < \kappa Z`.

---

### 4. Figure 4 / Table 1 downward-mobility equilibrium nonexistence (`Section 9`, `lines 820–825`; `Table 1`, `lines 919–940`)

- **Source location**: `main.tex`, Section 9, `Figure 4` caption (`lines 820–825`) and `Table 1` (`lines 919–940`).
- **Note**: The caption of `Figure 4` states that an equilibrium trajectory of the downward-mobility system `Eq. (9.1)` is calculated for the initial conditions and parameters in `Table 1` (`\xi_1 = -4 \times 10^{-2}`, `\xi_2 = 2 \times 10^{-2}`, `\nu = 1.67 \times 10^{-5}`, `\gamma = 10^{-2}`, `\sigma = 5 \times 10^{-4}`, `\rho^{-1} = 5 \times 10^{-3}`, `\lambda = 10^2`, `\kappa = 1.5`, `\varepsilon = 10^{-5}`, `\mu = 10^{-4}`). However, for those exact numerical parameters in `Table 1`, `Eq. (9.1)` admits no strictly positive equilibrium `(B_{Env}, B_{Stor}, C, E) \in (0, \infty)^4` in any `(Z, \kappa Z)` regime. The paper's broader qualitative conclusion that downward mobility can produce a positive equilibrium remains true for other Elite-dominated parameter choices.
- **Formalization (`DownwardMobility.lean`)**: `Papers.arxiv_1908_02870.not_exists_isDownwardMobilityEq_table1` formally proves nonexistence of any strictly positive equilibrium at the exact `Table 1` parameters across all regimes (`Z \ge 1`, `Z < 1` with `\kappa Z \le 1`, and `Z < 1 < \kappa Z`), while `Papers.arxiv_1908_02870.exists_downwardMobilityEq_witness` constructs an explicit valid Elite-dominated positive equilibrium.

---

### 5. Quadratic maximum identity in proof of `H₄` (`Section 5`, `lines 595, 601–607`)

- **Source location**: `main.tex`, Section 5, `Case 1` of the proof of `Theorem 6`, `lines 601–607` (and `Eq. (5.18)` on `line 595`).
- **Note**: `Line 601` states `\max \{x(1 - x/\lambda)\} = (\lambda/2)^2` for `\lambda > 0` and carries `\gamma \lambda^2 / \varepsilon` into `Eq. (5.18)` (`line 595`) and `line 607`. In fact, `x(1 - x/\lambda) = \lambda/4 - (x - \lambda/2)^2/\lambda` has maximum `\lambda/4` (attained at `x = \lambda/2`), not `(\lambda/2)^2`; when `\lambda < 1` (such as `\lambda = 1/2`), `(\lambda/2)^2 < \lambda/4` fails as an upper bound. The statement of `Theorem 6` itself remains completely true: replacing `\sup \gamma \lambda^2 / \varepsilon` in `B_4` by `\sup \gamma \lambda / \varepsilon` (or bounding both terms uniformly via `M^2 / \inf \varepsilon` as in `handyStar_isH4`) restores the estimate `\gamma B_{Env}(1 - B_{Env}/\lambda) \le \gamma \lambda / 4` cleanly. (Separately, the prose parameter list on `line 417` writes `\nu > 1`, whereas `Eq. (5.7)` (`line 445`), `Eq. (5.8)` (`line 468`), and `Table 1` (`\nu = 1.67 \times 10^{-5}`) use `\nu > 0` / `\inf \nu > 0`, which the formalization follows.)
- **Counterexample (`ErrataAndDiscussion.lean`)**: `Papers.arxiv_1908_02870.h4_quadratic_max_counterexample` proves both the true sharp inequality `x(1 - x/\lambda) \le \lambda/4` for all `\lambda > 0, x \in \mathbb{R}` and the explicit violation `(\lambda/2)^2 = 1/16 < 1/8 = x(1 - x/\lambda)` at `\lambda = 1/2, x = 1/4`.
- **Amended formalization (`HandyHypotheses.lean`)**: `handyStar_isH4` proves `IsH4` for every `IsHandyStarTrajectory` without relying on the misstated quadratic bound.

---

### 6. Minor Section 10 divergence notes (`lines 895, 897`)

- **Source location**: `main.tex`, Section 10 (`Discussion`), `lines 895` and `897`.
- **Formalization note**:
  - `Line 895` discusses omitting `H_Z` and notes `E(t) \to \infty` as an illustration (an unlimited external food source); as verified by `omitting_HZ_noCollapse_witness` in `ErrataAndDiscussion.lean`, even bounded trajectories (`H_B` intact) with `H_1^*`, `H_2^*`, `H_3` can fail `E(t) \to 0` when `H_Z` is dropped (e.g., `E(t) = 2 - \exp(-t) \to 2`), whereas `not_tendsto_top_of_bounded_and_tendsto_zero` shows `E(t) \to \infty` cannot occur under `H_B`.
  - `Line 897` states `"If we only assume H*_1, H*_2, and H_3, we can still conclude that for each bounded trajectory, C(t) \to \infty"`, which is an evident typographical slip for `C(t) \to 0`: `tendsto_C_zero_of_isH1Star_isH2Star_isH3_isHB` proves `H_1^*, H_2^*, H_3, H_B \implies C(t) \to 0`, and `not_tendsto_top_of_bounded_and_tendsto_zero` confirms boundedness precludes `C(t) \to \infty`.

## Source & Attribution

- **Title**: Population collapse in Elite-dominated societies: A differential equations model without differential equations
- **Authors**: Naghmeh Akhavan, James A. Yorke
- **Copyright**: Copyright © 2019 Naghmeh Akhavan, James A. Yorke (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/1908.02870v1](https://arxiv.org/abs/1908.02870v1) (`arXiv:1908.02870v1`, submitted `2019-08-07`; formalization corresponds to `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is licensed as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules under `Papers/arxiv_1908_02870/`, together with this `README.md`, are an AI-generated mathematical formalization adapted from the source preprint, translating its definitions, theorems, and proofs into Lean 4 (with formal counterexamples and sharp repairs for the compiled-source discrepancies recorded in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical definition, proposition, lemma, and theorem in Sections 1–10 and Table 1 / Figure 1 of `main.tex`, formalized under standard Lean axioms:

- **Section 2 (The H equation model)**: the autonomous 3-dimensional per-capita growth system `Eq. (1.1)` (`B' = B * R_B(B, C, E)`, `C' = C * R_C(B, C, E)`, `E' = E * R_E(B, C, E)`) on $\Omega = [0, \infty)^3$, hypotheses $\mathrm{H}_1$, $\mathrm{H}_2$, $\mathrm{H}_3$, $\mathrm{H}_B$, $\mathrm{H}_Z$, nonexistence of strictly positive-population equilibria under $\mathrm{H}_2$ (`Proposition 1`, `not_exists_equilibrium_pos_of_isH2`), and the main H-model collapse theorem (`Theorem 2`, `tendsto_zero_of_isHTrajectory`).
- **Section 3 (The H\* equationless model)**: qualitative trajectory hypotheses $\mathrm{H}_1^*$, $\mathrm{H}_2^*$, $\mathrm{H}_3$, $\mathrm{H}_B$, $\mathrm{H}_Z$ without differential equations, population collapse for H\* trajectories (`Theorem 3`, `tendsto_zero_of_isHStarTrajectory`), and the reduction proving every H trajectory is an H\* trajectory (`Proposition 4`, `IsHTrajectory.isHStarTrajectory`).
- **Section 4 (Trapping region and boundedness)**: hypotheses $\mathrm{H}_4$ and $\mathrm{H}_5$, the compact forward-invariant box $\Gamma = [0, B_4] \times [0, C_5] \times [0, C_5]$, boundedness $\mathrm{H}_B$ (`Proposition 5`, `exists_trappingBox_invariant_and_isHB`), and non-vacuous witnesses (`concreteHTrajectory_witness`, `concreteTrapping_witness`).
- **Section 5 (Elite-dominated HANDY and HANDY\* models)**: constant-parameter HANDY (`Eq. (5.7)`, `IsHandyParams`) and time-varying $C^1$ HANDY\* (`Eqs. (5.1)–(5.8)`, `IsHandyStarParams`, `IsHandyStarTrajectory`), balance supply `handyZeta` (`Eq. (5.17)`), forward positivity propagation from $B(0) > 0, C(0) > 0, E(0) > 0$ (`handyStar_pos_of_init`, covering Table 1's initial state $B_{Stor}(0) = 0$), `Lemma 7` (`handyStar_three_birds`, $Y' \le H - \hat\varepsilon Y$), verification of `H₄` (`handyStar_isH4`) and `H₅` (`handyStar_isH5`), `Theorem 6` proving every positive-population HANDY\* trajectory with $B(0) > 0$ satisfies H\* and collapses (`isHStarTrajectory_of_isHandyStarTrajectory`), global $C^1$ ODE existence via Picard–Lindelöf (`handyField`, `handyField_bounds_on_Icc`, `exists_handyStarTrajectory_of_isHandyStarParams`, `exists_handyTrajectory_of_isHandyParams`), and an explicit collapse theorem at the Table 1 / Figure 1 parameters and initial state $(300, 0, 1000, 1)$ (`table1HandyCollapse_witness`).
- **Section 6 (Generalized Barbashin–Krasovskii–LaSalle theorem)**: invariance (`IsFlowInvariant`) and doubly bounded two-sided trajectories (`IsDoublyBounded`), `Proposition 8` conclusion `(BKL2)` (`bkl_omegaLimit_doublyBounded_and_mem_zeroSet`), conclusion `(BKL1)` (`bkl_tendsto_infDist_compl`) on closed ODE domains $\Omega_F$ with singular Lyapunov domain $\Omega_{\mathbf{V}} \subseteq \Omega_F$, and a concrete two-dimensional witness (`bkl_expDecay_witness`).
- **Section 7 (BKL proof of H-model collapse)**: `Lemma 9` monotonicity of $C/E$ under $\mathrm{H}_3$ (`antitoneOn_ratio_of_isH3`) and the repaired BKL collapse proof of `Theorem 2` (`tendsto_zero_of_isHTrajectory_via_bkl`) on $\Omega_{\mathbf{V}} = \{B \ge 0, C > 0, E > 0\}$ under $R_C \le R_E$ on $\Omega$.
- **Section 8 (Proof of H\* collapse)**: repaired `Lemma 10` implication $\mathrm{H}_1^*, \mathrm{H}_2^*, \mathrm{H}_3 \implies \mathrm{H}_2^{**}$ (`isH2StarStar_of_isH1Star_isH2Star_isH3`) and the two-case extinction proof of `Theorem 3` (`tendsto_zero_of_isHStarTrajectory`).
- **Section 9 (Downward mobility)**: equilibrium analysis of the downward-mobility HANDY system `Eq. (9.1)` across all $(Z, \kappa Z)$ regimes (`not_isDownwardMobilityEq_of_one_le_Z`, `isDownwardMobilityEq_iff_cubic`, `isDownwardMobilityEq_of_lt_one_lt_kappa_mul`), an explicit positive equilibrium witness (`exists_downwardMobilityEq_witness`), and nonexistence of positive equilibria at Table 1 parameters (`not_exists_isDownwardMobilityEq_table1`).
- **Section 10 (Discussion and necessity witnesses)**: formal witnesses for the necessity of $\mathrm{H}_B$ (`omitting_HB_blowup_witness`) and $\mathrm{H}_Z$ (`omitting_HZ_noCollapse_witness`), clarification of the Section 10 divergence notes (`tendsto_C_zero_of_isH1Star_isH2Star_isH3_isHB`, `not_tendsto_top_of_bounded_and_tendsto_zero`), and compiling counterexamples for compiled-source statement discrepancies (`ErrataAndDiscussion.lean`, `## Formalization Notes`).

Note on `## Formalization Notes`: Five compiled-source discrepancies (plus minor Section 10 divergence notes) are documented and formally resolved — namely `H₂**` and `Lemma 10` (`|C'/C|` rather than `|C'|` plus the explicit `IsHB` guard), the Section 7 BKL Lyapunov domain (`Ω_V = {B ≥ 0, C > 0, E > 0}` with `R_C ≤ R_E` on `Ω`), the Section 9 printed equilibrium formulas (`Eqs. (9.5)` and `(9.7)–(9.10)` vs the exact cubic equilibrium), the Figure 4 / Table 1 downward-mobility equilibrium nonexistence, and the Section 5 quadratic upper bound (`λ/4` rather than `(λ/2)^2`). All are formally verified in Lean; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2–3 (`Eq. (1.1)`, `Proposition 1`, `Proposition 4`) | `Papers/arxiv_1908_02870/Models.lean` | `omega3`, `IsHTrajectory`, `not_exists_equilibrium_pos_of_isH2`, `IsHStarTrajectory`, `IsHTrajectory.isHStarTrajectory` |
| Sec. 4 (`Proposition 5`) | `Papers/arxiv_1908_02870/TrappingRegion.lean` | `IsH4`, `IsH5`, `trappingBox`, `IsTrappingRegion`, `exists_trappingBox_invariant_and_isHB`, `concreteHTrajectory_witness`, `concreteTrapping_witness` |
| Sec. 5 (`Eqs. (5.1)–(5.8)`, `Eq. (5.17)`) | `Papers/arxiv_1908_02870/Handy.lean` | `handyZeta`, `IsHandyStarParams`, `IsHandyStarTrajectory`, `handyStar_pos_of_init` |
| Sec. 5 (`Lemma 7`, `H₄`, `H₅` verification) | `Papers/arxiv_1908_02870/HandyHypotheses.lean` | `handyStar_three_birds`, `lipschitz_min_one_of_deriv_le_on_le_one`, `handyStar_isH4`, `handyStar_isH5` |
| Sec. 5 (`Theorem 6`) | `Papers/arxiv_1908_02870/HandyCollapse.lean` | `isHStarTrajectory_of_isHandyStarTrajectory` |
| Sec. 5 (Clamped vector field) | `Papers/arxiv_1908_02870/HandyField.lean` | `HandyE4`, `handyMk4`, `handyClamp`, `handyField`, `handyField_continuousOn`, `handyField_lipschitz` |
| Sec. 5 (Flow trapping box bounds) | `Papers/arxiv_1908_02870/HandyBoxBounds.lean` | `handyField_bounds_on_Icc` |
| Sec. 5 (Global existence), Fig. 1, Table 1 | `Papers/arxiv_1908_02870/HandyExistence.lean` | `exists_handyStarTrajectory_of_isHandyStarParams`, `exists_handyTrajectory_of_isHandyParams`, `table1HandyCollapse_witness` |
| Sec. 6 (`Eq. (6.1)`, `Proposition 8`) | `Papers/arxiv_1908_02870/LyapunovBKL.lean` | `IsDoublyBounded`, `IsFlowInvariant`, `lyapunovZeroSet`, `bkl_omegaLimit_doublyBounded_and_mem_zeroSet`, `bkl_tendsto_infDist_compl`, `bkl_expDecay_witness` |
| Sec. 7 (`Lemma 9`), Sec. 8 (`Lemma 10`, `Theorem 3`, `Theorem 2`) | `Papers/arxiv_1908_02870/HStarCollapse.lean` | `antitoneOn_ratio_of_isH3`, `IsH2StarStar`, `isH2StarStar_of_isH1Star_isH2Star_isH3`, `tendsto_zero_of_isHStarTrajectory`, `tendsto_zero_of_isHTrajectory` |
| Sec. 7 (`Theorem 2` BKL proof) | `Papers/arxiv_1908_02870/HModelBKLCollapse.lean` | `tendsto_zero_of_isHTrajectory_via_bkl` |
| Sec. 9 (`Eq. (9.1)`–`Eq. (9.10)`), Fig. 4, Table 1 | `Papers/arxiv_1908_02870/DownwardMobility.lean` | `IsHandyParams`, `IsDownwardMobilityEq`, `not_isDownwardMobilityEq_of_one_le_Z`, `isDownwardMobilityEq_iff_cubic`, `isDownwardMobilityEq_of_lt_one_lt_kappa_mul`, `exists_downwardMobilityEq_witness`, `not_exists_isDownwardMobilityEq_table1` |
| Sec. 10 & formalization notes | `Papers/arxiv_1908_02870/ErrataAndDiscussion.lean` | `omitting_HB_blowup_witness`, `omitting_HZ_noCollapse_witness`, `h2StarStar_literal_counterexample`, `section7_bkl_domain_counterexample`, `downwardMobility_printedEqs_counterexample`, `h4_quadratic_max_counterexample` |

## Verification

All 13 modules in `Papers.arxiv_1908_02870.*` compile cleanly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) with zero `sorry`s, zero warnings (`-DwarningAsError=true`), clean `module` system hygiene, and clean `standard verification checks` verification.
