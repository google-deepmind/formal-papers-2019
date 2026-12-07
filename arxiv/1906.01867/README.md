# Non-Wire Alternatives: an Additional Value Stream for Distributed Energy Resources (`arXiv:1906.01867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to compiled text in `arXiv:1906.01867v1` (`main_NWAs_journal.tex` and its included `.tex` files). Items 1–4 are witnessed by compiling Lean 4 counterexamples on genuine carriers together with sharp amended theorems in `Papers/arxiv_1906_01867/Errata.lean`; Item 5 documents an explicit monotonicity hypothesis required for Theorem 1's epigraph reformulation in `Papers/arxiv_1906_01867/Reformulation.lean`.

1. **1-based year indexing, strict inequality, and continuous real expansion variable in capacity-expansion reformulation**
   - **Location (`arXiv:1906.01867v1`)**: `Cap_Ex_Problem.tex`, Section II, Eq. (1), Lemma 1 (Eq. (3) / Eq. (3c)), and `Appendices.tex`, Appendix A; carried over to `NWAs_planning.tex`, Section IV.A, Theorem 1 (Eq. (7) / Eq. (7e)), and `Appendices.tex`, Appendix D (Eq. (13) / Eq. (13c)).
   - **Note**: In `Cap_Ex_Problem.tex` (Section II), the planning horizon is introduced with 1-based indexing (`𝒜 = {1, 2, ..., 20}`), and Eq. (1) defines `CapEx(l^p) = δ` via `l^p_{δ+1} > l̄` and `l^p_a ≤ l̄` for all `a ≤ δ`. However, Lemma 1 (Eq. (3c)) imposes `l^p_a ≤ l̄` only for `a < δ`, and Appendix A uses a continuous perturbation `δ = CapEx(l^p) ± ε` (`ε > 0`). With 1-based year indices `a ∈ {1, ..., A}`, strict inequality `a < δ` fails to constrain year `a = δ` itself, permitting `δ' = δ* + 1` at strictly smaller present cost (`100 < 110`). Furthermore, even replacing `a < δ` by `a ≤ δ` while keeping continuous real `δ ∈ [0, A]` allows `δ ∈ [1, 2)` (e.g. `δ = 1.5`) when `l^p_1 ≤ l̄ < l^p_2`, driving the objective strictly below `I / (1 + ρ)^1 = 110` toward an unattained infimum `100`.
   - **Lean counterexamples**: `exists_oneBased_strictLt_refutes_lemma1`, `exists_oneBased_strictLt_epigraph_below_origObj`, and `exists_oneBased_le_real_unattained` in `Papers/arxiv_1906_01867/Errata.lean`.
   - **Formalized statement**: Under 0-based year indexing (`a ∈ {0, ..., A - 1}`, `IsCapExRule`), both discrete `δ ∈ {0, ..., A}` (`isLeast_capExPresentCost_eq_presentCapEx`) and real `δ ∈ [0, A]` (`repaired_zeroBasedReal_capEx_min`) uniquely attain `presentCapEx` at `capExYear`. Under 1-based year indexing (`a ∈ {1, ..., A}`), restricting `δ` to integers (`δ : ℕ`, `IsOneBasedNatFeasible`, `a ≤ δ`) uniquely recovers `presentCapEx` at `capExYear` (`repaired_oneBasedNat_capEx_min`, `repaired_oneBasedNat_presentCapEx_eq_sInf`).

2. **Omission of `j = 0` (immediate expansion) in the Appendix D fixed-year sweep**
   - **Location (`arXiv:1906.01867v1`)**: `Appendices.tex`, Appendix D, final paragraph.
   - **Note**: Appendix D states that the master problem is decomposed into `|𝒜| + 1` linear subproblems `P(j)`, yet immediately writes "We solve `P(j) ∀ j ∈ 𝒜`" (and describes `P(j)` as enforcing `l̄` from year `1` through `j`). When `j = 0` (immediate capacity expansion before year 1) is omitted, every `j ≥ 1` subproblem is infeasible if year-1 base load exceeds `l̄` even at maximum NWA capacity, whereas `P(0)` is feasible and optimal (`P(0) = 121 = sInf origObjSet`).
   - **Lean counterexample**: `exists_omitting_zero_misses_feasible_expansion` in `Papers/arxiv_1906_01867/Errata.lean` (see also `exists_zero_capExYear_only_feasible` in `Papers/arxiv_1906_01867/DecompositionBenchmarks.lean`).
   - **Formalized statement**: Sweeping over all `j ∈ {0, ..., A}` (`Fin (A + 1)`) recovers exact equivalence (`sInf_origObjSet_eq_sInf_feasible_fixedCapExProblemValue`, `exists_min_fixedCapExProblemValue_eq_sInf_origObjSet`, and `sInf_masterObjSet_eq_sInf_masterFixedValue`).

3. **Non-unimodality of `j ↦ P(j)` and suboptimality of Algorithm 1's early-stopping rule**
   - **Location (`arXiv:1906.01867v1`)**: `Solution_technique.tex`, Section V.B, Algorithm 1.
   - **Note**: Section V.B states that convexity of the objective of Eq. (7) justifies terminating Algorithm 1 once `P(j) > P(j - 1)`. Because adding the discrete peak-limit constraint `l^p_{j-1} ≤ l̄` alters the feasible set non-convexly across `j`, the optimal value function `j ↦ P(j)` need not be unimodal even when all technologies satisfy `IsConvexNwaTech`, investment costs are linear, `0 < I`, and `0 < ρ`. In a 2-year PV NWA planning problem, `P(0) = 121 < 125 = P(1)` causes Algorithm 1 to terminate early and return `121`, missing the strictly smaller feasible optimum `P(2) = 115`.
   - **Lean counterexamples**: `exists_alg1_early_stop_suboptimal` in `Papers/arxiv_1906_01867/Errata.lean` and `exists_alg1EarlyStopValue_ne_sInf` in `Papers/arxiv_1906_01867/Reformulation.lean`.
   - **Formalized statement**: Algorithm 1's early stopping is exact under an explicit discrete unimodality hypothesis (`alg1EarlyStopValue_eq_sInf` under `IsDiscreteUnimodalOn`), while unconditional exactness holds when scanning all feasible `j ∈ {0, ..., A}` (`seqScanMinValue_eq_sInf`, `sInf_origObjSet_eq_sInf_feasible_fixedCapExProblemValue`).

4. **Unsummed `p_{i,j}` and realized matrix `a_{i,j}` in the Appendix C robust counterpart**
   - **Location (`arXiv:1906.01867v1`)**: `Appendices.tex`, Appendix C, Eq. (12) / Eq. (12b).
   - **Note**: Following Bertsimas–Sim, Appendix C prints the first constraint of Eq. (12) (namely Eq. (12b)) as `∑_j a_{i,j} x_j + z_i · Γ_i + p_{i,j} ≤ b_i ∀ i`, using the uncertain realized entry `a_{i,j}` in place of the nominal entry `ā_{i,j}` and leaving `p_{i,j}` unsummed in place of `∑_{j ∈ J_i} p_{i,j}`. Omitting the sum over `j ∈ J_i` makes the printed counterpart strictly weaker than robust feasibility, and substituting a favorable realized matrix `A` for nominal `Ā` similarly admits robust-infeasible solutions.
   - **Lean counterexamples**: `exists_printed_appendixC_witness_not_robustFeasible` and `exists_printed_appendixC_realizedA_not_robustFeasible` in `Papers/arxiv_1906_01867/Errata.lean`.
   - **Formalized statement**: Using `ā_{i,j}` and `∑_{j ∈ J_i} p_{i,j}` (`IsBertsimasSimWitness`) restores exact equivalence with `IsRobustLinearFeasible` (`repaired_bertsimasSim_equivalence` and `isRobustLinearFeasible_iff_exists_bertsimasSimWitness`).

5. **Implicit monotonicity of peak-load cost `C^D(l^p)` in Theorem 1's epigraph equivalence**
   - **Location (`arXiv:1906.01867v1`)**: `NWAs_planning.tex`, Section IV.A, Theorem 1 (Eq. (6)–(7), specifically Eq. (7d)) and `Appendices.tex`, Appendix B.
   - **Note**: Section IV.A states that `C^D(l^p)` is convex (representing peak-demand charges, which are non-decreasing in peak load in utility applications) without explicitly listing monotonicity as a formal hypothesis of Theorem 1. Replacing the exact yearly peak `l^p_a(x) = max_t l_{a,t}(x)` in Eq. (6) with the half-plane epigraph inequality `l^b_{a,t} + ∑_i l^i_{a,t}(x_i) ≤ l^p_a` in Eq. (7d) preserves the optimal value and minimizers only when `C^D` is monotone (non-decreasing): for a decreasing convex functional such as `C^D(l^p) = -l^p_2`, choosing `l^p_2 > max_t l_{2,t}(x)` in Eq. (7d) makes the epigraph objective strictly smaller than Eq. (6) even at `δ = 0`.
   - **Formalized statement**: Theorem 1 (`sInf_origObjSet_eq_sInf_epigraphObjSet`, `sInf_origObjSet_eq_sInf_epigraphRealObjSet`, `isOrigOptimal_iff_exists_isEpigraphOptimal`, and `isOrigOptimal_iff_exists_isEpigraphRealOptimal` in `Papers/arxiv_1906_01867/Reformulation.lean`) explicitly includes `Monotone P.peakCost` alongside `0 < T`, `0 ≤ I`, and `0 ≤ ρ`.

## Source & Attribution

- **Title**: *Non-Wire Alternatives: an Additional Value Stream for Distributed Energy Resources*
- **Author(s)**: Jesus E. Contreras-Ocaña, Yize Chen, Uzma Siddiqi, Baosen Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1906.01867 (`arXiv:1906.01867v1`); arXiv math.OC (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical formulations, theorems, lemmas, decomposition algorithms, and robust optimization counterparts in `arXiv:1906.01867v1` (Sections II–V and Appendices A–D):
  - Capacity expansion rule `CapEx(l^p)` and present cost reformulation (Section II, Eq. (1)–(3), Lemma 1, Appendix A).
  - Generic NWA model `NwaTech` and the four concrete DER technologies—Energy Efficiency (EE), Solar PV, Demand Response (DR), and Lithium-ion Energy Storage (ES) with degradation—together with convexity and linearity proofs (Section III, Eq. (4)–(5)).
  - Deterministic NWA planning problem, epigraph equivalence, and non-convexity of the epigraph feasible set (Section IV.A, Eq. (6)–(7), Theorem 1, Appendix B).
  - Symmetric interval budgeted uncertainty, right-hand-side absorption, repaired Bertsimas–Sim deterministic LP counterpart equivalence and optimality, and scalar protection scaling `Γ ∈ [0, 1]` (Section IV.B, Section VI.B, Appendix C, Eq. (11)–(12)).
  - Dantzig–Wolfe decomposition (DWDA) master problem, `A + 1` fixed-year reduction, `(ι ⊕ Unit)`-block Lagrangian dual separability, LP master duality and column-generation stopping criteria, subproblem Benders variable-coupling decomposition, sequential prefix-scanning Algorithm 1, and unimodal early-stopping conditions (Section V, Appendix D, Eq. (13)).
  - Compiling Lean 4 counterexamples and amended statements for compiled-source discrepancies, plus Theorem 1's explicit monotonicity hypothesis, documented in `## Formalization Notes`.
- **Empirical / numerical material**: Section IV.B's GAN scenario-generation narrative and Section VI's empirical University of Washington / Seattle City Light numerical simulations (Monte Carlo load-shedding plots, Gurobi solver timing curves, and VOLL–`Γ` empirical tradeoffs) are empirical simulation results rather than mathematical theorems; the mathematical scaling of `50 ± 5 · Γ` and budget monotonicity (`sInf_robustObj_mono_budget`) from Section VI.B are formalized in `Robust.lean`.

## Module Map

| Source section(s) | Lean module | Contents |
|---|---|---|
| Sections II–III (`Cap_Ex_Problem.tex`, `NWAs.tex`) | `Papers/arxiv_1906_01867/Defs.lean` | `capExYear`, `IsCapExRule`, `presentCapEx`, `capExPresentCostReal`, `NwaTech`, `IsConvexNwaTech`, EE/PV/DR/ES models (`eeNwaTech`, `pvNwaTech`, `drNwaTech`, `esNwaTech`) |
| Sections III, IV.A, V.B (`NWAs.tex`, `NWAs_planning.tex`, `Appendices.tex`) | `Papers/arxiv_1906_01867/Planning.lean` | `NwaPlanningProblem`, `IsOrigFeasible`, `origObj`, `IsEpigraphFeasible`, `epigraphObj`, `IsFixedCapExFeasible`, `fixedCapExProblemValue`, `fourTech`, `exists_nontrivial_fourTech_benchmark` |
| Sections II, IV.A, V.B; Appendices A, B (`Cap_Ex_Problem.tex`, `NWAs_planning.tex`, `Solution_technique.tex`) | `Papers/arxiv_1906_01867/Reformulation.lean` | Lemma 1 (`isLeast_capExPresentCost_eq_presentCapEx`), Theorem 1 (`sInf_origObjSet_eq_sInf_epigraphObjSet`, `isOrigOptimal_iff_exists_isEpigraphOptimal`), non-convexity (`exists_not_convex_epigraphFeasibleSet`), `convexOn_epigraphObj_fixedCapEx`, `seqScanMinValue_eq_sInf`, `alg1EarlyStopValue_eq_sInf` |
| Sections IV.B, VI.B; Appendix C (`NWAs_planning.tex`, `CaseStudy.tex`, `Appendices.tex`) | `Papers/arxiv_1906_01867/Robust.lean` | `rhsAbsorbMatrix`, `activeDeviationSet`, `SymmBudgetedPerturbations`, `IsRobustLinearFeasible`, `IsBertsimasSimWitness`, `isRobustLinearFeasible_iff_exists_bertsimasSimWitness`, `sInf_robustObj_mono_budget`, `scaledMatrixSet`, `Fin 2` witnesses |
| Section V.A; Appendix D (`Solution_technique.tex`, `Appendices.tex`) | `Papers/arxiv_1906_01867/Decomposition.lean` | `dwSubproblemValue`, `IsMasterFixedFeasible`, `sInf_masterObjSet_eq_sInf_masterFixedValue`, `sInf_masterObjSet_eq_sInf_epigraphObjSet_of_contains`, `dualFun_eq_sum_dwSubproblemValue`, `exists_master_lp_optimal_and_dual_of_bddBelow`, `master_dw_pricing_optimality`, `dw_column_generation_step_dichotomy` |
| Section V.A; Appendix D (`Solution_technique.tex`, `Appendices.tex`) | `Papers/arxiv_1906_01867/DecompositionBenchmarks.lean` | `subproblemOpRecourse`, `subproblemTotalRecourse`, `convexOn_subproblemOpRecourse`, `bendersMasterLowerBound_le_dwSubproblemValue`, `dwSubproblem_optimal_of_benders_tight_cut`, `exists_zero_capExYear_only_feasible`, `exists_nontrivial_dwda_witness` |
| Sections II, V.B; Appendices A, C, D | `Papers/arxiv_1906_01867/Errata.lean` | Counterexamples and sharp amended formulations for the compiled-source formalization notes |
