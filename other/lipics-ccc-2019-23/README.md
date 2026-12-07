# Parity Helps to Compute Majority

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2019.23`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Parity Helps to Compute Majority* by Igor Carboni Oliveira, Rahul
Santhanam, and Srikanth Srinivasan (LIPIcs CCC 2019, `doi:10.4230/LIPIcs.CCC.2019.23`).

## Source & Attribution

- **Title**: *Parity Helps to Compute Majority*
- **Author(s)**: Igor Carboni Oliveira, Rahul Santhanam, Srikanth Srinivasan
- **Copyright**: Copyright © Igor Carboni Oliveira, Rahul Santhanam, Srikanth Srinivasan (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2019-23`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2019.23; LIPIcs CCC 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Mapping

| Paper Reference | Description | Lean Declaration | Module |
| --- | --- | --- | --- |
| Theorem 1 (§1.1) | Depth-$d$ ($d \ge 5$) $\mathrm{AC}^0[\oplus]$ upper bound for Majority | `Papers.lipics_ccc_2019_23.theorem1` | `UpperBoundLargeDepth.lean` |
| Theorem 2 (§1.1, §3.3) | Depth-$d$ ($d \ge 3$) $\mathrm{AC}^0[\oplus]$ lower bound $\exp(\Omega(n^{1/(2d-4)}))$ for Majority | `Papers.lipics_ccc_2019_23.theorem2` | `SwitchingLowerBound.lean` |
| Corollary 3(i) (§1.1) | Near-optimal depth-3 $\mathrm{AC}^0[\oplus]$ size $\exp(\widetilde{\Theta}(n^{1/2}))$ for Majority | `Papers.lipics_ccc_2019_23.corollary3_i` | `MainResults.lean` |
| Corollary 3(ii) (§1.1) | Near-optimal depth-4 $\mathrm{AC}^0[\oplus]$ size $\exp(\widetilde{\Theta}(n^{1/4}))$ for Majority | `Papers.lipics_ccc_2019_23.corollary3_ii` | `MainResults.lean` |
| Corollary 3 (§1.1) | Combined depth-3 and depth-4 tight bounds for Majority | `Papers.lipics_ccc_2019_23.corollary3` | `MainResults.lean` |
| Theorem 4 (§2.1) | Depth-$d$ ($d \ge 5$) $\mathrm{AC}^0[\oplus]$ upper bound for all symmetric functions | `Papers.lipics_ccc_2019_23.theorem4` | `UpperBoundLargeDepth.lean` |
| Lemma 5 (§2.1) | Integer elementary symmetric polynomial interpolation (Alman–Williams) | `Papers.lipics_ccc_2019_23.lemma5` | `SymmPolyCircuits.lean` |
| Lemma 6 (§2.2) | LTF as polynomial-size OR of exact threshold functions (Hansen–Podolskii) | `Papers.lipics_ccc_2019_23.lemma6_ltf_or_of_exactThreshold` | `ThresholdWeights.lean` |
| Lemma 7 (§2.2) | Exact threshold via $\mathrm{AC}^0$ over a single layer of symmetric gates | `Papers.lipics_ccc_2019_23.lemma7_exactThreshold_over_symmetric` | `ThresholdUpperBound.lean` |
| Theorem 8 (§2.2) | Depth-$d$ ($d > c$) $\mathrm{AC}^0[\oplus]$ upper bound for linear threshold functions | `Papers.lipics_ccc_2019_23.theorem8` | `MainResults.lean` |
| Remark after Thm 8 (§2.2) | Extension to $\mathrm{AC}^0$ truth-table reductions and Boolean polytopes | `Papers.lipics_ccc_2019_23.theorem8_ac0_reduction`, `theorem8_polytope` | `MainResults.lean` |
| Theorem 9 (§2.3) | Depth-4 $\mathrm{AC}^0[\oplus]$ upper bound $\exp(O(n^{1/4} (\log n)^{3/4}))$ for symmetric functions | `Papers.lipics_ccc_2019_23.theorem9` | `DepthFourUpperBound.lean` |
| Lemma 10 (§2.3) | Depth-4 $\mathrm{AC}^0[\oplus]$ circuit with OR output for $E_{n,n/2}$ | `Papers.lipics_ccc_2019_23.lemma10` | `DepthFourUpperBound.lean` |
| Lemma 11 (§2.3) | Modified Amano random $\wedge\vee\wedge$ formula for Majority approximation | `Papers.lipics_ccc_2019_23.lemma11` | `AmanoFormula.lean` |
| Theorem 12 (§3.1) | Depth-$d$ ($d \ge 2$) $\mathrm{AC}^0[\oplus]$ lower bound $\exp(\Omega(n^{1/(2d-3)}))$ for Majority | `Papers.lipics_ccc_2019_23.theorem12` | `ApproxDegreeLowerBound.lean` |
| Definition 13 (§3.1) | $(\varepsilon_0, \varepsilon_1)$-error probabilistic polynomials and $\mathrm{pdeg}_{\varepsilon_0,\varepsilon_1}$ | `Papers.lipics_ccc_2019_23.ApproximatesTwoSided`, `twoSidedProbDegree` | `Defs.lean` |
| Lemma 14 (§3.1) | Razborov one-sided probabilistic polynomials for $\mathrm{AND}_m$ and $\mathrm{OR}_m$ | `Papers.lipics_ccc_2019_23.lemma14_or`, `lemma14_and` | `OneSidedApprox.lean` |
| Corollary 15 (§3.1) | Asymmetric probabilistic degree bound $O(c \log s)^{d-1}$ for depth-$d$ $\mathrm{AC}^0[\oplus]$ | `Papers.lipics_ccc_2019_23.corollary15` | `CircuitApprox.lean` |
| Lemma 16 (§3.1) | Asymmetric probabilistic degree lower bound $\Omega(\sqrt{n \log(1/\varepsilon)})$ for Majority | `Papers.lipics_ccc_2019_23.lemma16` | `ApproxDegreeLowerBound.lean` |
| Definition 17 (§3.1) | Certifying multilinear polynomials over $\mathbb{F}_2$ | `Papers.lipics_ccc_2019_23.IsCertifyingPoly` | `Defs.lean` |
| Fact 18 (§3.1) | Certifying polynomials for $\mathrm{Maj}_n$ have degree $\ge \lceil n/2 \rceil$ | `Papers.lipics_ccc_2019_23.fact18` | `ApproxDegreeLowerBound.lean` |
| Theorem 19 (§3.1) | Nie–Wang degree-$D$ closure bound $|\mathrm{cl}_D(E)| / 2^n \le |E| / N_D$ | `Papers.lipics_ccc_2019_23.theorem19_nie_wang` | `ApproxDegreeLowerBound.lean` |
| Theorem 21 (§3.2) | Depth-3 $\mathrm{AC}^0[\oplus]$ lower bound $\exp(\Omega(\sqrt{n}))$ for Majority | `Papers.lipics_ccc_2019_23.theorem21` | `SwitchingLowerBound.lean` |
| Lemma 22 (§3.2) | Håstad's sharp $(7pk)^t$ Switching Lemma for $k$-DNF and $k$-CNF | `Papers.lipics_ccc_2019_23.lemma22_dnf`, `lemma22_cnf` | `BalancedSwitching.lean` |
| Corollary 23 (§3.2) | Balanced random restriction switching lemma $O(\sqrt{n}) \cdot (7pk)^t$ | `Papers.lipics_ccc_2019_23.corollary23_dnf`, `corollary23_cnf` | `BalancedSwitching.lean` |
| Lemma 24 (§3.2) | Depth-2 $\mathrm{AC}^0[\oplus]$ probabilistic-degree simplification under balanced restrictions | `Papers.lipics_ccc_2019_23.lemma24` | `DepthTwoSimplification.lean` |

## Canonical Carriers & Conventions

- **`AC0ParityCircuit n`** is defined as `Computability.RazborovYaoKleene.ModPCircuit 2 (Fin n)`
  with circuit size `C.size` and alternating depth `C.altDepth` (negations free; unbounded AND,
  OR, and Parity gates each contribute 1).
- **Unbounded-fan-in `AC⁰` circuits** use `BooleanCircuit.UnboundedCircuit`.
- **Majority and symmetric functions** use `Cslib.majority n`, `Cslib.BooleanFunction.IsSymmetric`,
  and Hamming weight `Cslib.BitString.weight`.
- **Probabilistic polynomials over $\mathbb{F}_2$** use `PaperLib.BooleanCube.ProbPoly (ZMod 2) n`,
  `evalBitString`, `multilinearize`, and `degreeClosure`.
- **Restrictions, DNFs, CNFs, and decision trees** use `Cslib.BitString.PartialAssignment`,
  `Cslib.Logic.PL.DNF`, `Cslib.Logic.PL.CNF`, and `Cslib.DecisionTree`.
- Binary logarithms in the paper ($\log$) are formalized as `Real.logb 2`.

## Module Architecture

- `Papers/lipics-ccc-2019-23.lean` — Top-level umbrella importing all 19 modules.
- `Papers/lipics-ccc-2019-23/Defs.lean` — Core definitions (Definitions 13 and 17, circuit and
  threshold predicates, balanced restriction probabilities) and non-vacuity witnesses.
- `Papers/lipics-ccc-2019-23/CircuitCombinators.lean` — `AC⁰[⊕]` circuit combinators (constants,
  negations, input substitution, restriction, composition, layer collapsing, `AC⁰` embedding).
- `Papers/lipics-ccc-2019-23/SymmPolyCircuits.lean` — Lemma 5 and algebraic construction of
  $D_{i,j}$ circuits for small $|i - j|$.
- `Papers/lipics-ccc-2019-23/CoinProblemUpperBound.lean` — Combinatorial coin-problem circuits
  for large $|i - j|$ and Boppana's depth-3 Majority upper bound.
- `Papers/lipics-ccc-2019-23/UpperBoundLargeDepth.lean` — Theorems 4 and 1 ($d \ge 5$ upper
  bounds for symmetric functions and Majority).
- `Papers/lipics-ccc-2019-23/ThresholdWeights.lean` — Integer-weight bounds for linear and exact
  threshold functions, Lemma 6, Chinese remaindering, and multi-operand carry-save addition.
- `Papers/lipics-ccc-2019-23/ThresholdNC1.lean` — Constant-depth polynomial-size `AC⁰`
  simulation of $\mathrm{NC}^1$ circuits on polylogarithmically many bits.
- `Papers/lipics-ccc-2019-23/ThresholdUpperBound.lean` — Lemma 7 and combined Lemmas 6–7 for
  linear threshold functions over a bottom layer of symmetric gates.
- `Papers/lipics-ccc-2019-23/AmanoFormula.lean` — Lemma 11 (Amano's random depth-3
  $\wedge\vee\wedge$ formula).
- `Papers/lipics-ccc-2019-23/DepthFourBuckets.lean` — Bucket-partition random depth-3 circuit
  and covering argument.
- `Papers/lipics-ccc-2019-23/DepthFourUpperBound.lean` — Lemma 10 and Theorem 9 (depth-4 upper
  bounds for $E_{n,n/2}$ and all symmetric functions).
- `Papers/lipics-ccc-2019-23/OneSidedApprox.lean` — Lemma 14 (Razborov one-sided approximations)
  and gate composition.
- `Papers/lipics-ccc-2019-23/CircuitApprox.lean` — Corollary 15 (asymmetric probabilistic degree
  upper bound for `AC⁰[⊕]` circuits).
- `Papers/lipics-ccc-2019-23/ApproxDegreeLowerBound.lean` — Fact 18, Theorem 19 (Nie–Wang),
  Lemma 16, and Theorem 12.
- `Papers/lipics-ccc-2019-23/SwitchingHelpers.lean` — Circuit restriction to free coordinates,
  DNF/decision-tree conversions, and two-step balanced restriction composition.
- `Papers/lipics-ccc-2019-23/BalancedSwitching.lean` — Lemma 22 (sharp $(7pk)^t$ Håstad
  Switching Lemma) and Corollary 23 (balanced switching lemma).
- `Papers/lipics-ccc-2019-23/DepthTwoSimplification.lean` — Lemma 24 (depth-2 `AC⁰[⊕]`
  simplification under balanced random restrictions).
- `Papers/lipics-ccc-2019-23/SwitchingLowerBound.lean` — Theorems 21 and 2 (depth-3 and general
  depth-$d$ lower bounds for Majority).
- `Papers/lipics-ccc-2019-23/MainResults.lean` — Theorem 8, $\mathrm{AC}^0$-reduction/polytope
  corollaries, Corollary 3(i)–(ii), and non-vacuity witnesses.
