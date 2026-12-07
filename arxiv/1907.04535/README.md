# On general position sets in Cartesian products (`arXiv:1907.04535`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source analyzed: Sandi Klavžar, Balázs Patkós, Gregor Rus, and Ismael G. Yero, *On general position sets in Cartesian products* (`arXiv:1907.04535`, dated 2019-07-10), `main.tex`.

### Summary of Statement Discrepancies

Six mathematical discrepancies were identified while formalizing the compiled LaTeX source. In every case, a counterexample satisfying all standing and local assumptions of the paper is proved in Lean 4, and the affected theorem or intermediate claim is replaced by its sharp amended form under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Note 1: Grid `gp`-set enumeration formula for `r, s ≥ 3` (`thm:grids-enumerate`, `main.tex:155, 166–189`)

- **Compiled statement**: Theorem `thm:grids-enumerate` (`main.tex:155`) asserts that for `2 ≤ r ≤ s` with `r, s ≥ 3`,
  $$\#{\rm gp}(P_r \square P_s) = \frac{rs(r-1)(r-2)(s-1)(s-2)(r(s-3)-s+7)}{144}.$$
- **Mathematical issue**: The proof (`main.tex:166–189`) counts Case 1 (`|p_{P_r}(X)| = 4, |p_{P_s}(X)| = 4`) and Case 2 (`|p_{P_r}(X)| = 3` with `|p_{P_s}(X)| ∈ {3, 4}`), omitting Case 3 (`|p_{P_r}(X)| = 4, |p_{P_s}(X)| = 3`). Because two vertices sharing a second coordinate `b` leave `(b - 1)(s - b)` choices for the remaining second coordinates and `(c - a - 1)(c - a - 2)` choices for distinct intermediate first coordinates `x ≠ z` between `a < c`, Case 3 contributes `2 * C(r, 4) * C(s, 3) = r(r-1)(r-2)(r-3)s(s-1)(s-2) / 72`, increasing the factor `r(s-3) - s + 7` by `2(r - 3)` to `(r - 1)(s - 1)`. At `r = s = 4`, the paper's formula evaluates to `28`, whereas the exact count of `gp`-sets in `P_4 □ P_4` is `36` (`28 + 8`). Note that the `r = 3` specialization (`s(s-2)(s-1)^2 / 12`, `main.tex:194`) remains accurate because `|p_{P_3}(X)| = 4` cannot occur when `r = 3`.
- **Lean counterexample & witness (`Papers/arxiv_1907_04535/GridEnumeration.lean`)**:
  - `paperGridFormula`: paper's claimed `r, s ≥ 3` formula (written `r * (s - 3) + 7 - s` to avoid `ℕ`-subtraction underflow on `r, s ≥ 3`).
  - `erratum_grid_four_four_count`: `gpSetCount (pathGraph 4 □ pathGraph 4) = 36`.
  - `erratum_paper_formula_four_four`: `paperGridFormula 4 4 = 28`.
  - `erratum_paper_formula_ne_four_four`: formal inequality `gpSetCount (pathGraph 4 □ pathGraph 4) ≠ paperGridFormula 4 4`.
  - `omittedCaseThreeSet` (`{(0, 1), (3, 1), (1, 0), (2, 3)}` in `Fin 4 × Fin 4`), with `omittedCaseThreeSet_isGeneralPositionSet`, `omittedCaseThreeSet_ncard` (`4`), `omittedCaseThreeSet_image_fst_card` (`4`), and `omittedCaseThreeSet_image_snd_card` (`3`).
- **Amended formalization**: `thm_grids_enumerate` establishes `#gp(P_r □ P_s) = r * (r - 1)^2 * (r - 2) * s * (s - 1)^2 * (s - 2) / 144` for all `r, s ≥ 3`, and `thm_grids_enumerate_three` derives the `r = 3` formula as a corollary.

---

### Note 2: Case 3 region decomposition `B₁ ∪ B₂ ∪ B₃ ∪ B₄ = A₂ - F(S₁)` (`thm:cylinders`, `main.tex:938–944`)

- **Compiled statement**: In Case 3 (`|S_1| = 3`, `a' ≤ b' ≤ c'`, `b < a`, `b < c`) of Theorem `thm:cylinders` (`main.tex:938–944`), the proof states that `B_1 ∪ B_2 ∪ B_3 ∪ B_4 = A_2 - F(S_1)`, where
  `B_1 = {a'+1,...,c'-1} × {s_d+1,...,b+s_d}`, `B_2 = {a'+1,...,c'-1} × {b+s_d+1,...,a+s_d}`, `B_3 = {0,...,a'} × {b+s_d+1,...,a+s_d}`, and `B_4 = {0,...,a'} × {a+s_d+1,...,c+s_d}`.
- **Mathematical issue**: When `a' < x' < c'` and `a + s_d < x ≤ c + s_d`, a vertex `(x', x) ∈ A_2` satisfies none of the `B_i` bounds (`x'` exceeds `a'` so it cannot be in `B_3` or `B_4`, while `x > a + s_d` places it outside `B_1` and `B_2`), yet `(x', x)` need not belong to `F(S_1)`. Theorem `thm:cylinders` itself (`gp(P_r □ C_s) ≤ 5`) remains true.
- **Lean counterexample (`Papers/arxiv_1907_04535/Cylinders.lean`)**:
  - `case3A1`, `case3A2`, `case3B1`–`case3B4`: the paper's `A_1`, `A_2`, and `B_1`–`B_4`.
  - `erratum_case3_B_counterexample`: on `P_5 □ C_9` (`r = 5, s = 9, s_d = 4`) with `S_1 = {(0, 1), (2, 0), (3, 2)} ⊆ case3A1 5 9` (`a' = 0, b' = 2, c' = 3, a = 1, b = 0, c = 2`), proves `S_1` is a general position set, `(1, 6) ∈ case3A2 5 9 \ forbiddenArea (pathGraph 5 □ cycleGraph 9) S_1` (indeed `S_1 ∪ {(1, 6)}` is in general position), yet `(1, 6) ∉ case3B1 5 9 0 3 0 ∪ case3B2 5 9 0 3 1 0 ∪ case3B3 5 9 0 1 0 ∪ case3B4 5 9 0 1 2`.
- **Amended formalization**: `ncard_le_five_of_isGeneralPositionSet_pathGraph_boxProd_cycleGraph` in `Papers/arxiv_1907_04535/CylindersUpper.lean` proves the universal upper bound `|S| ≤ 5` cleanly using cyclic-arc double counting and the Case-1 grid reduction without invoking `B_1..B_4`.

---

### Note 3: Quadrant claim in torus upper bound (`thm:torus_up`, `main.tex:988–997`)

- **Compiled statement**: In the proof of `thm:torus_up` (`main.tex:988–997`), the proof defines four subgraphs `X_1, X_2, X_3, X_4` modulo `r` and `s` containing `w = (⌊r/2⌋, ⌊s/2⌋)` and claims: *"If `|(X_1 ∪ X_3) ∩ S| = 5`, then `|(X_2 ∪ X_4) ∩ S| ≤ 2`."*
- **Mathematical issue**: Two issues affect the written claim. First, because `w ∈ X_1 ∩ X_2 ∩ X_3 ∩ X_4`, any general position set containing `w` counts `w` in both `X_1 ∪ X_3` and `X_2 ∪ X_4`. On the paper's own seven-vertex construction `S_7 = {(0,1), (1,4), (2,0), (3,3), (4,6), (5,2), (6,5)}` in `C_7 □ C_7` (, `main.tex:1042–1048`), taking `w = (3, 3)` gives `|(X_1 ∪ X_3) ∩ S_7| = 5` and `|(X_2 ∪ X_4) ∩ S_7| = 3 ≰ 2`. Second, when `r` or `s` is even, `⌊r/2⌋ + ⌊r/2⌋ = r ≡ 0 (mod r)` causes `X_2, X_3, X_4` to wrap around to coordinate `0 ∈ X_1`, introducing unintended non-`w` overlaps across quadrants.
- **Lean counterexamples (`Papers/arxiv_1907_04535/Torus.lean`)**:
  - `paperQuadrant1`–`paperQuadrant4`, `paperQuadrant2_zero_mem_of_even`: modulo-`r, s` quadrant definitions and wraparound membership of `(0, 0)` when `2 ∣ r`.
  - `sevenVertexSet`, `seven_vertex_isGeneralPositionSet`, `seven_vertex_ncard`: verifies `S_7` in `C_7 □ C_7`.
  - `erratum3_seven_vertex_union_13_ncard` (`= 5`), `erratum3_seven_vertex_union_24_ncard` (`= 3`), `erratum3_paper_claim_refuted`: formal refutation of the written claim on `C_7 □ C_7`.
- **Amended formalization**: `Torus.lean` defines non-wrapping quadrants `torusQuadrant1`–`torusQuadrant4` (`0 ≤ x ≤ r/2`, `r/2 ≤ x < r`, etc.), proves `repaired_quadrant_claim` (`|(X'_2 \ {w}) ∩ S| ≤ 1` and `|(X'_4 \ {w}) ∩ S| ≤ 1` whenever `|X'_1 ∩ S| = 3` and `|X'_3 ∩ S| = 3`), and treats the even-order coordinate-`0` wraparound symmetry separately to establish `thm_torus_up` (`gp(C_r □ C_s) ≤ 7`).
- *(Minor typographical note: `main.tex:1113` also writes `"whether gp(C_r □ C_s) = 6 or whether gp(C_r □ C_s) = 6"` instead of `= 6` or `= 7`, formalized via `torusSixProblem`.)*

---

### Note 4: Bad-triple probability `p(S_k)` for star graphs (`main.tex:1145`)

- **Compiled statement**: Section 5 (`main.tex:1145`) asserts that for the star graph `S_k` with `k` leaves (`k + 1` vertices), conditioning on whether `x` is the center gives
  $$p(S_k) = \frac{1}{k+1} + \frac{k}{k+1} \cdot \frac{2k+1}{(k+1)^2}.$$
- **Mathematical issue**: When `x = 0` is the center, a triple `(0, y, z)` fails the bad-triple condition `d(y, z) = d(y, 0) + d(0, z)` on the `k` diagonal leaf pairs `y = z ≠ 0`, where `d(y, y) = 0 ≠ 1 + 1 = 2`. Hence the conditional probability given `x = 0` is `((k+1)^2 - k) / (k+1)^2 = (k^2 + k + 1) / (k+1)^2` rather than `1`. The exact value is
  $$p(S_k) = \frac{3k^2 + 2k + 1}{(k+1)^3},$$
  whereas the paper's expression equals `(3k^2 + 3k + 1) / (k+1)^3`. Already at `k = 1` (`S_1 = K_2`), `p(S_1) = 3/4` while the paper's formula gives `7/8`.
- **Lean counterexample & repair (`Papers/arxiv_1907_04535/CartesianPowers.lean`)**:
  - `badProb_starGraph_one_ne_paper` and `not_forall_badProb_starGraph_paper`: disproofs at `k = 1` and universally.
  - `badProb_starGraph`: proves `badProb (starGraph (0 : Fin (k + 1))) = (3 * k^2 + 2 * k + 1) / (k + 1)^3` for all `k : ℕ`.

---

### Note 5: Logarithm base in star Cartesian-power lower bound (`main.tex:1145`)

- **Compiled statement**: Immediately after evaluating `p'(S_k) = (2k - 1)/k^2` on the `k` leaves of `S_k`, Section 5 (`main.tex:1145`) states
  $$\mathrm{gp}_{\square}(S_k) \ge \log_2 \bigl(p'(S_k)^{-1/2}\bigr).$$
- **Mathematical issue**: By definition (`main.tex:1135`), $\mathrm{gp}_{\square}(S_k) = \limsup_{n \to \infty} \frac{\log_{|V(S_k)|}\mathrm{gp}(S_k^{\square n})}{n}$ uses base $|V(S_k)| = k + 1$. Restricting to the $k$-clique induced on the leaves gives the lower bound $\log_{k+1}\bigl(p'(S_k)^{-1/2}\bigr)$, not base $2$. Since $\mathrm{gp}_{\square}(G) \le 1$ for every finite graph (`gpBoxLimsup_le_one`), the base-`2` right-hand side already exceeds `1 ≥ gp_□(S_k)` for all `k ≥ 8` (at `k = 8`, `log_2(((15)/64)^{-1/2}) = log_2(8 / \sqrt{15}) > log_2(2) = 1`).
- **Lean counterexample & repair (`Papers/arxiv_1907_04535/CartesianPowers.lean`)**:
  - `not_logb_two_le_gpBoxLimsup_starGraph_eight` and `not_forall_logb_two_le_gpBoxLimsup_starGraph`: disproofs at `k = 8` and universally.
  - `gpBoxLimsup_starGraph_ge`: proves `log_{k+1}(((2*k - 1)/k^2)^{-1/2}) ≤ gp_□(S_k)` for `2 ≤ k`.

---

### Note 6: Computer-checked upper bound `gp(C_8 □ C_7) ≤ 6` (`main.tex:1055`)

- **Compiled statement**: Section 4 (`main.tex:1055`) states: *"We have checked by computer that $\mathrm{gp}(C_8 \mathbin{\square} C_7) \le 6$. In fact, $6$ is also the exact lower bound in this case..."*
- **Mathematical issue**: The torus `C_8 □ C_7` actually admits a 7-vertex general position set, namely `{(0, 0), (1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)} ⊆ Fin 8 × Fin 7`. All pairwise distances between distinct vertices in this set lie in `{3, 4, 5, 6}`, and the only two pairs at distance `6` (`{(0, 0), (5, 3)}` and `{(1, 2), (6, 5)}`) have no common distance-`3` vertex in the set, so the strict triangle inequality holds for every triple of distinct vertices. Combined with `thm_torus_up` (`gp(C_r □ C_s) ≤ 7`), the exact value is `gp(C_8 □ C_7) = 7`.
- **Lean counterexample & repair (`Papers/arxiv_1907_04535/TorusCounterexample.lean`)**:
  - `sevenVertexC8C7Set`, `sevenVertexC8C7Set_ncard` (`= 7`), `sevenVertexC8C7Set_isGeneralPositionSet`: verifies the explicit 7-vertex general position set in `C_8 □ C_7`.
  - `cycleGraph_eight_boxProd_seven_generalPositionNumber`: proves `(cycleGraph 8 □ cycleGraph 7).generalPositionNumber = 7`.
  - `erratum_torus_eight_seven_not_le_six`: formal disproof `¬ ((cycleGraph 8 □ cycleGraph 7).generalPositionNumber ≤ 6)`.

## Source & Attribution

- **Title**: *On general position sets in Cartesian products*
- **Author(s)**: Sandi Klavžar, Balázs Patkós, Gregor Rus, Ismael G. Yero
- **Copyright**: Copyright © 2019 Sandi Klavžar, Balázs Patkós, Gregor Rus, Ismael G. Yero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.04535 (`arXiv:1907.04535v4`); arXiv math.CO (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, repairs, and counterexamples of `arXiv:1907.04535` (Sections 1–5; submitted 2019-07-10) are proved in Lean 4 inside `namespace Papers.arxiv_1907_04535` with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Notes on exact mathematical scope:

- **Shared simple-graph foundations**: the formalization builds on canonical `Mathlib` simple-graph structures (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.starGraph`, `SimpleGraph.boxProd`) and shared `PaperLib` modules (`PaperLib.Combinatorics.GeneralPosition.{Basic,IsometricCover,Grid}`, `PaperLib.Combinatorics.SpectralGraph.BoxProduct`, `PaperLib.Combinatorics.SimpleGraph.BoxProductMetric`, `PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers`, and `PaperLib.Combinatorics.SimpleGraph.GraphBurning`). Note that `cor:bipartite` includes the standing connectedness assumption of Section 1 (proved false for disconnected bipartite graphs via $K_2 \sqcup K_1$ in `PaperLib.Combinatorics.GeneralPosition.IsometricCoverExt`).
- **Source discrepancies repaired and disproved**: six mathematical discrepancies in `arXiv:1907.04535` (grid `gp`-set enumeration for `r, s ≥ 3`, cylinder Case-3 rectangle cover `B₁ ∪ B₂ ∪ B₃ ∪ B₄`, torus quadrant claim `|(X₂ ∪ X₄) ∩ S| ≤ 2`, star bad-triple probability `p(S_k)`, star Cartesian-power logarithm base, and the computer-checked claim `gp(C_8 □ C_7) ≤ 6`) are shown not to hold as stated by explicit formal counterexamples and replaced with sharp amended theorems; see `## Formalization Notes`.
- **Open problems and background citations**: the two open problems posed in Section 4 (`torusSixProblem`, noting the typographical repetition `"= 6 or whether gp(C_r □ C_s) = 6"` at `main.tex:1113` for `= 6` or `= 7`) and Section 5 (`cycleLimsupRatioConjecture`, stated in `EReal` to guard against an unbounded `liminf` on `ℝ`) are formalized as `Prop` definitions rather than proved claims. The remark in Section 5 asking whether `\limsup` in `gp_□(G)` can be replaced by `\lim` is likewise an unproved remark. Historical/background remarks in Section 1 and Section 5 (Dudeney's no-three-in-line problem, Körner's and Randriambololona's separating-system bounds for hypercubes, infinite lattice powers, tree products, and OEIS identifiers A002415 / A007290) are literature background rather than proved claims of this preprint, while the cited results used by the paper (`thm:grids`, `thm:isometric-cover`, `thm:gpsets`, and `eq:Hamming` with its two-factor sharpness) are formalized in full under standard Lean axioms.

## Module Map

- [`Papers/arxiv_1907_04535.lean`](Papers/arxiv_1907_04535/) — top-level package re-exporting all nine paper modules.
- [`Preliminaries.lean`](Papers/arxiv_1907_04535/Preliminaries.lean) — Section 1 theorems (`thm_grids`, `thm_isometric_cover`, `thm_gpsets`, `cor_bipartite`), Section 3 forbidden-area operator `F(X)` / `F(x, y)`, and product distance/automorphism utilities.
- [`GridEnumeration.lean`](Papers/arxiv_1907_04535/GridEnumeration.lean) — Section 2 `gpSetCount`, exact enumeration `thm_grids_enumerate` (`r, s ≥ 2`), `r = 2, 3` formulas, and Note 1 (`P_4 □ P_4` counterexample and omitted Case-3 witness).
- [`CylindersGeneral.lean`](Papers/arxiv_1907_04535/CylindersGeneral.lean) — Section 3 Lemma `lem:general` (`lem_general_i`–`lem_general_iv`).
- [`CylindersUpper.lean`](Papers/arxiv_1907_04535/CylindersUpper.lean) — universal upper bound `≤ 5` and sharp upper bounds `≤ 4` for `s ∈ {3, 4, 5, 6, 8}` on `P_r □ C_s`.
- [`Cylinders.lean`](Papers/arxiv_1907_04535/Cylinders.lean) — Section 3 Theorem `thm:cylinders` and Note 2 counterexample on `P_5 □ C_9`.
- [`Torus.lean`](Papers/arxiv_1907_04535/Torus.lean) — Section 4 (`lem_grid`, `rem_different`, `rem_isometric`, `repaired_quadrant_claim`, `thm_torus_up`, `sevenVertexSet` on `C_7 □ C_7`, Note 3 refutation, `thm_torus`, `gp(C_3 □ C_s) = 6`, and `torusSixProblem`).
- [`TorusCounterexample.lean`](Papers/arxiv_1907_04535/TorusCounterexample.lean) — Section 4 Note 6 (`sevenVertexC8C7Set`, `cycleGraph_eight_boxProd_seven_generalPositionNumber`, and `erratum_torus_eight_seven_not_le_six` refuting `gp(C_8 □ C_7) ≤ 6` at `main.tex:1055`).
- [`CartesianPowersProb.lean`](Papers/arxiv_1907_04535/CartesianPowersProb.lean) — Section 5 Hamming graph lower bound `eq_hamming` and two-factor sharpness, `badProb`, `gpBoxLimsup`, and probabilistic lower bound `thm_random` / `thm_random_sharp`.
- [`CartesianPowers.lean`](Papers/arxiv_1907_04535/CartesianPowers.lean) — Section 5 exact `badProb` formulas for `K_n`, `C_{2k}`, and `C_{2k+1}`, `lim_{k → ∞} p(C_k) = 1/4`, `cycleLimsupRatioConjecture`, and Formalization notes 4–5 star-graph repairs and disproofs.

Companion paper-independent general-position library modules:

- [`PaperLib/Combinatorics/GeneralPosition/IsometricCoverExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GeneralPosition/IsometricCover.lean) — metric characterizations, isometric-cover upper bound, clique/intransitive-partition characterization, connected bipartite independence, product/cycle isometric embeddings.
- [`PaperLib/Combinatorics/GeneralPosition/Grid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GeneralPosition/Grid.lean) — grid corner/degree-two constraints and exact general position numbers of finite grids `P_r □ P_s`.

## Theorem Mapping

| Source item (`main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
|  (Sec. 1) | `thm_grids` | Proved (`Preliminaries.lean`) |
|  (Sec. 1) | `thm_isometric_cover` | Proved (`Preliminaries.lean`) |
|  (Sec. 1) | `thm_gpsets` | Proved (`Preliminaries.lean`) |
|  (Sec. 1) | `cor_bipartite` | Proved with standing connectedness (`Preliminaries.lean`) |
|  (`r = s = 2`) | `thm_grids_enumerate_two_two` | Proved (`GridEnumeration.lean`) |
|  (`r = 2, s ≥ 3`) | `thm_grids_enumerate_two` | Proved (`GridEnumeration.lean`) |
|  (`r, s ≥ 3`) | `thm_grids_enumerate`, `thm_grids_enumerate_three` | Repaired & generalized to all `r, s ≥ 3`; Note 1 disproved (`GridEnumeration.lean`) |
| `F(X)`, `F(x, y)` (Sec. 3) | `forbiddenArea`, `forbiddenPair` | Defined + API (`Preliminaries.lean`) |
|  (Sec. 3) | `lem_general_i`–`lem_general_iv` | Proved (`CylindersGeneral.lean`) |
|  (Sec. 3) | `thm_cylinders` (+ case theorems) | Proved independently of Note 2; Note 2 disproved (`CylindersUpper.lean`, `Cylinders.lean`) |
|  (Sec. 4) | `lem_grid` | Proved (`Torus.lean`) |
|  (Sec. 4) | `rem_different` | Proved (`Torus.lean`) |
|  (Sec. 4) | `rem_isometric` | Proved (`Torus.lean`) |
|  + Claim (Sec. 4) | `repaired_quadrant_claim`, `thm_torus_up` | Repaired & proved; Note 3 disproved (`Torus.lean`) |
|  (`C_7 □ C_7`) | `sevenVertexSet`, `seven_vertex_generalPositionNumber` | Proved (`Torus.lean`) |
| `gp(C_8 □ C_7) ≤ 6` (`main.tex:1055`, Sec. 4) | `sevenVertexC8C7Set`, `cycleGraph_eight_boxProd_seven_generalPositionNumber`, `erratum_torus_eight_seven_not_le_six` | Disproved (`= 7`); Note 6 (`TorusCounterexample.lean`) |
|  +  | `thm_torus`, `fig_C6_times_C3_eq` | Proved (`Torus.lean`) |
| `gp(C_3 □ C_s) = 6` (`s ≥ 6`, Sec. 1) | `cycleGraph_three_boxProd_generalPositionNumber`, `cycleGraph_six_boxProd_three_generalPositionNumber` | Proved (`Torus.lean`) |
| Torus `Problem` (Sec. 4) | `torusSixProblem` | Open problem `Prop` (`Torus.lean`) |
|  & `K_{n₁} □ K_{n₂}` (Sec. 5) | `eq_hamming`, `eq_hamming_two`, `generalPositionNumber_completeGraph_boxProd` | Proved (`CartesianPowersProb.lean`) |
| `p(G)`, `gp_□(G)`,  (Sec. 5) | `badProb`, `gpBoxLimsup`, `thm_random`, `thm_random_sharp` | Proved (`CartesianPowersProb.lean`) |
| `p(K_n)`, `p(C_{2k})`, `p(C_{2k+1})`, `lim p(C_k)` | `badProb_completeGraph`, `badProb_cycleGraph_even`, `badProb_cycleGraph_odd`, `tendsto_badProb_cycleGraph` | Proved (`CartesianPowers.lean`) |
| `p(S_k)` and `gp_□(S_k)` (Sec. 5) | `badProb_starGraph`, `gpBoxLimsup_starGraph_ge` | Repaired & proved; Formalization notes 4–5 disproved (`CartesianPowers.lean`) |
| Cycle `Problem` (Sec. 5) | `cycleLimsupRatioConjecture` | Open problem `Prop` (`CartesianPowers.lean`) |

## Build & Verification

Run scoped verification against standard Lean axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1907_04535'
lake exe axioms --module 'Papers.arxiv_1907_04535'
```
