# An Analysis of a Fishing Model with Nonlinear Harvesting Function (`arXiv:1905.05823`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor typographical discrepancies appear in intermediate algebraic expressions in `main.tex` (`arXiv:1905.05823`). Neither affects the sign conclusions or main results of the paper; both are documented with explicit counterexamples and exact amended identities in the formalization.

1. **Derivative at the nontrivial equilibrium `K₀` (Section 2, `main.tex`, line 126)**:
   - *Source text*: For `f(N) = r N (1 - N / K) - q E N^2` and `K₀ = r K / (r + q E K)`, line 126 writes `df(K₀)/dN = (-r^2 - q E K) / (r + q E K) < 0`.
   - *Discrepancy*: Evaluating `df/dN = r - 2 r N / K - 2 q E N` at `N = K₀` gives
     `r - 2 r^2 / (r + q E K) - 2 r q E K / (r + q E K) = (-r^2 - r q E K) / (r + q E K) = -r`,
     so a factor of `r` is missing from the second numerator term `-q E K`. The strict negativity `-r < 0` for `r > 0` holds unchanged.
   - *Formalization*: `Papers.arxiv_1905_05823.deriv_harvestedField_effectiveCapacity` and `deriv_harvestedField_effectiveCapacity_eq_corrected` prove the exact value `-r = (-r^2 - r * q * E * K) / (r + q * E * K) < 0`, and `errata_line126_deriv_effectiveCapacity_counterexample` constructs an explicit counterexample (`r = 2, K = 1, q = 1, E = 1`) to the printed expression.

2. **Exponent on `θ₁` in the right-hand first-derivative expansion (Section 2, `main.tex`, line 194)**:
   - *Source text*: Expanding `d U_{A₁}(E₁° + ε, \overline{E₂}) / dE₁` in powers of `ε > 0` with `θ₁ = q K E₁° + (r + q K \overline{E₂}) > 0`, line 194 prints the linear-in-`ε` numerator term as `-3 q K C θ₁ ε`.
   - *Discrepancy*: Expanding `-C (θ₁ + q K ε)^3` yields `-C θ₁^3 - 3 q K C θ₁^2 ε - 3 q^2 K^2 C θ₁ ε^2 - C q^3 K^3 ε^3`; using the stationarity identity `C θ₁^3 = q r^2 P K^2 (r + q K \overline{E₂}) - q^2 r^2 P K^3 E₁°`, the `ε`-linear coefficient is `-3 q K C θ₁^2 ε` (quadratic in `θ₁`, matching the dimensional homogeneity of `θ₁^3`). Every term in the true numerator remains strictly negative for `ε > 0`, so the first-derivative sign conclusion `d U_{A₁}(E₁° + ε, \overline{E₂}) / dE₁ < 0` holds unchanged.
   - *Formalization*: `Papers.arxiv_1905_05823.deriv_player1Payoff_add_pos` proves the exact numerator identity with `-3 * q * K * C * θ₁ ^ 2 * ε` and strict negativity `< 0`, and `errata_line194_rightDerivativeNumerator_counterexample` exhibits an explicit counterexample (`r = P = 1, K = √27, q = C = 1 / √27, E₂ = 1, ε = 1`, where `θ₁ = 3 ≠ 1`) to the printed intermediate formula.

## Source & Attribution

- **Title**: *An Analysis of a Fishing Model with Nonlinear Harvesting Function*
- **Author(s)**: Elahe Sorouri, Madjid Eshaghi Gordji, Reza. Memarbashi
- **Copyright**: Copyright © 2019 Elahe Sorouri, Madjid Eshaghi Gordji, Reza. Memarbashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.05823 (`arXiv:1905.05823v1`); arXiv math.DS (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical model, equation, derivation, and conclusion in `main.tex` (`arXiv:1905.05823`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1905_05823`.

1. **Population Dynamics & Equilibrium Harvest (`PopulationODE.lean`)**:
   - Logistic net growth `W = r * N * (1 - N / K)`, quadratic catch `H = q * E * N ^ 2`, and effective carrying capacity `K₀ = r * K / (r + q * E * K)`.
   - Linearized stability at `N = 0` (`f'(0) = r > 0`, unstable) and `N = K₀` (`f'(K₀) = -r < 0`, stable), including a counterexample to a missing factor `r` in the printed rational expression on line 126 of `main.tex` (see `## Formalization Notes`).
   - Separation-of-variables solution branches `subCapacitySol` (`N₀ < K₀`) and `superCapacitySol` (`K₀ < N₀`), equivalence with `ODE.bernoulliVerhulstSol` (`θ = 1`), IVP uniqueness on `[0, T]`, Lyapunov contraction, and asymptotic convergence `lim_{t → +∞} N(t) = K₀`.
   - Equilibrium biomass `N = K₀` and equilibrium harvest curve `H = q * E * (r * K / (r + q * E * K)) ^ 2`.

2. **Two-Player Static Fishery Game & Zero-Profit Threshold (`StaticGame.lean`)**:
   - Strategy sets `S_i = [0, ∞)`, effort-proportional harvest shares `H₁`, `H₂`, and payoffs `U_{A₁}`, `U_{A₂}` on `Fin 2 → ℝ`.
   - Zero-profit root characterization and positive-profit threshold `E₂ < r * (√(P / (q * C)) - 1 / (q * K))`, plus strict negativity of positive effort at or above the threshold.

3. **Critical Cubic, First-Derivative Test & Cardano Best Responses (`BestResponse.lean`)**:
   - First-order stationarity equivalence with the critical cubic , positivity of the right-hand side below the threshold, unique real root `E₁ = 0` of the left-hand side, and global strict monotonicity.
   - First-derivative test around the unique positive critical effort `E₁°` (including a counterexample to a missing exponent on `θ₁` in line 194 of `main.tex`; see `## Formalization Notes`), Cardano closed-form root via `Real.cardanoRoot`, and global optimality of the piecewise best-response functions `B₁`, `B₂` in the sense of `GameTheory.IsBestResponseOn`.

4. **Nash Equilibrium System, Specialization, Effort Waste & Cooperation (`NashEquilibrium.lean`)**:
   - Equivalence between `GameTheory.IsNashEquilibriumOn` and the coupled best-response system , exact closed-form symmetric Nash equilibrium `E*`, and global uniqueness whenever the zero-profit threshold is positive.
   - Parameter specialization `r = P = 1`, `q = C = 1 / √27`, `K = √27` and proof that `(E₁*, E₂*) = (1, 1)` is the exact unique Nash equilibrium.
   - Exact and numerical individual/total equilibrium harvests (`√27 / 9 ≈ 0.577` and `2 √27 / 9 ≈ 1.15`), exact equal-harvest quadratic `2 E_T^2 - 5 E_T + 2 = 0` (roots `1/2` and `2`, exact effort waste `3/2`), rounded quadratic `1.15 E_T^2 - 2.9 E_T + 1.15 = 0` (`Δ = 3.12`, roots `≈ 0.49` and `≈ 2.03`, difference `≈ 1.54`), and strict Pareto improvement at the cooperative symmetric profile `(1/4, 1/4)`, proving failure of `GameTheory.IsParetoOptimalOn` at `(1, 1)`.

## Module Map

- `Papers/arxiv_1905_05823.lean` — Umbrella module importing and re-exporting all paper modules.
- `Papers/arxiv_1905_05823/PopulationODE.lean` — Population dynamics, equilibria, separation of variables, asymptotic stability, and equilibrium harvest curve.
- `Papers/arxiv_1905_05823/StaticGame.lean` — Two-player static game payoffs and zero-profit threshold `(2.4)`.
- `Papers/arxiv_1905_05823/BestResponse.lean` — Critical cubic `(2.5)`, first-derivative test, and Cardano best-response functions `(2.6)`.
- `Papers/arxiv_1905_05823/NashEquilibrium.lean` — Coupled Nash system `(2.7)`, specialization `(2.8)`, unique equilibrium `(1, 1)`, effort waste, and cooperative Pareto improvement.
- `## Formalization Notes` — Formalization notes and counterexamples for two typographical discrepancies in `arXiv:1905.05823`.
