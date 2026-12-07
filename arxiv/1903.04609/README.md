# Formalization of `arXiv:1903.04609` (Bachmann 1950)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Five substantive discrepancies in `main.tex` are proved under standard Lean axioms via
counterexample theorems and resolved via adjusted formulations below:

1. `Papers.arxiv_1903_04609.erratum_k_omega_normal_no_fixed_point` (`Defs.lean:423`): §1.3/§2
   (`main.tex:178, 206`) omits `(ℵ_ k).IsRegular` for `k > 0`; a normal function of class `ω`
   need not have fixed points.
2. `Papers.arxiv_1903_04609.erratum_sec3_phi_le_tau` (`VeblenHierarchy.lean:1189`): §3.2
   (`main.tex:570`) states `φ_{η₀}(1) ≤ τ_{η₀}`, reversing the true inequality `τ_η ≤ φ_η(1)`.
3. `Papers.arxiv_1903_04609.erratum_sec4_E1_eq_F0_sq` (`BachmannDistSeq.lean:848`): §4.4
   (`main.tex:1484`) prints `ϕ_{F₀²(1)}(1) = E(1)` instead of `ϕ_{F₀²(1) + 1}(1) = E(1)`.
4. `Papers.arxiv_1903_04609.erratum_sec7_1to2_literal` (`Equivalences.lean:281`): §7.1 `1 → 2`
   (`main.tex:2040`) uses `ω^{x'} * (1 + n)`, giving `y₀ = Δ y₁` (repaired by `1 + 2 * n`).
5. `Papers.arxiv_1903_04609.erratum_sec7_3to2_literal` (`Equivalences.lean:837`): §7.1 `3 → 2`
   (`main.tex:2113–2118`) uses `ψ_y^n(1)`, allowing `1 = Δ y₁` (repaired by `(ψ y ∘ ψ y)^[n] 1`).

---

This document records mathematical statement discrepancies and typographical/notational slips
identified in Heinz Bachmann (1950), *Normal Functions and the Problem of the Distinguished
Sequences of Ordinal Numbers* (English translation `arXiv:1903.04609` by Martin Dowd of *Die
Normalfunktionen und das Problem der ausgezeichneten Folgen von Ordnungszahlen*,
Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich, 1950(2), 115–147), together with
the compiling counterexamples and adjusted formulations proved in `Papers.arxiv_1903_04609` under
standard Lean axioms.

---

### 1. Statement Discrepancies Proved and Repaired

### 1.1 §1.3 & §2 (`main.tex:178, 206, 256–262, 309–317`): Regularity of $\aleph_k$

- **Source statement**: Section 1.3 defines normal functions of class $k$ on $1 \le x < \omega_k$
  for any ordinal $k > 0$ (`main.tex:178`), asserts that every normal function of class $k$ has
  critical points forming a normal derivative $\phi'$ (`main.tex:206`), and uses this in §2
  Theorems 2–3 (`main.tex:256–262, 309–317`) and §2.4 (`main.tex:352–373`).
- **Note**: When $k > 0$ makes $\aleph_k$ singular (for example $k = \omega$, where
  $\mathrm{cf}(\omega_\omega) = \omega < \omega_\omega$), a strictly increasing continuous map
  from $[1, \omega_k)$ into itself need not have any fixed points, and taking derivatives or
  length-$\omega_k$ intersections need not preserve class-$k$ normality or yield $\omega$-cofinal
  fixed points.
- **Formal counterexample**: `Papers.arxiv_1903_04609.erratum_k_omega_normal_no_fixed_point`
  (`Papers/arxiv_1903_04609/Defs.lean:423`) constructs a function $f: \mathrm{Ordinal} \to
  \mathrm{Ordinal}$ satisfying `IsNormalClass ω f` and `∀ x, 1 ≤ x → x < ω_ ω → x < f x` under
  standard Lean axioms.
- **Formalization**: Add `(ℵ_ k).IsRegular` alongside `0 < k` (`Defs.lean:535–632`:
  `sec1_deriv_normal_of_regular`, `sec2_theorem2`, `sec2_theorem3`, `sec2_diag_normal`,
  `sec2_slice_not_normal`), backed by `PaperLib/SetTheory/Ordinal/NormalSegment.lean`.

### 1.2 §3.2 (`main.tex:570`): Reversed Inequality $\phi_{\eta_0}(1) \le \tau_{\eta_0}$

- **Source statement**: At the conclusion of the existence proof for ${\mathfrak F}_0$, the source
  writes: *"if $\eta_0$ is of the second kind, then $\phi_{\eta_0}(1) \le \tau_{\eta_0}$"*
  (`main.tex:570`).
- **Note**: The inequality is reversed: for every second-kind $\eta_0 \le \Omega^\Omega$,
  $\phi_{\eta_0}(1) \ge \tau_{\eta_0}$ (indeed, later in the proof of the Proposition at
  `main.tex:599`, the paper itself writes $\phi_{\Omega^{x_0}}(1) \ge \tau_{\Omega^{x_0}}$).
  In particular, at $\eta_0 = \omega$, $\tau_\omega = \omega < \phi_\omega(1)$.
- **Formal counterexample**: `Papers.arxiv_1903_04609.erratum_sec3_phi_le_tau`
  (`Papers/arxiv_1903_04609/VeblenHierarchy.lean:1189`) proves
  `IsSuccLimit ω ∧ ω ≤ ω₁ ^ ω₁ ∧ veblenLen ω < ω₁ ∧ veblenLen ω < veblenPhi ω 1`.
- **Formalization**: `Papers.arxiv_1903_04609.veblen_tau_le_phi_one`
  (`VeblenHierarchy.lean:1178`) and `Papers.arxiv_1903_04609.sec4VeblenPhi_tau_le_phi_one`
  (`BachmannHierarchy.lean:1285`) prove $\tau_\eta \le \phi_\eta(1)$.

### 1.3 §4.4 (`main.tex:1313, 1427, 1477, 1484`): Omitted `+ 1` Index in $E(1) = \phi_{F_0^2(1)}(1)$ and $H(1)$

- **Source statement**: Line 1484 concludes the comparison between $H(1)$ and $E(1)$ with
  $\dots > \phi_{F_0^2(1)}(1) = E(1)$; earlier, line 1427 prints $H(1) = \phi_{F_\Omega(1)}(1)$,
  line 1477 omits `(1)` in $\phi_{F_\Omega(1)+1}$, and line 1313 writes
  $\phi_{F_{\Omega^{(1)}+1}}(1)$ for the bound on distinguished sequences.
- **Note**: By §4.1 and `main.tex:1476`, $F_0^2(1) = F_0(\Omega) = \Omega^\Omega$, so
  $\phi_{F_0^2(1)}(1) = \phi_{\Omega^\Omega}(1)$ is strictly smaller than Veblen's bound
  $E(1) = \phi_{\Omega^\Omega + 1}(1) = \phi_{F_0^2(1) + 1}(1)$. Similarly, the §4.4
  construction (Remark 2, `main.tex:1407–1428, 1477`) builds distinguished sequences strictly below
  $H(1) = \phi_{F_\Omega(1)+1}(1) = \phi_{F_{\omega_2}(\Omega)+1}(1)$, rather than the literal
  larger expression $\phi_{F_{\Omega^{(1)}+1}}(1)$ at line 1313 or the smaller value
  $\phi_{F_\Omega(1)}(1)$ at line 1427.
- **Formal counterexample**: `Papers.arxiv_1903_04609.erratum_sec4_E1_eq_F0_sq`
  (`Papers/arxiv_1903_04609/BachmannDistSeq.lean:848`) proves
  `sec4VeblenPhi ((sec4F 0)^[2] 1) 1 < veblenE1 ∧ sec4VeblenPhi ((sec4F 0)^[2] 1) 1 ≠ veblenE1`.
- **Formalization**: `sec4_E1_eq_F0_omega1`, `sec4_H1_eq`, `sec4_H1_gt_chain`, and `sec4_H1_lt_top`
  (`BachmannDistSeq.lean:624–736`) establish
  `veblenE1 = sec4VeblenPhi ((sec4F 0)^[2] 1 + 1) 1`,
  `bachmannH1 = sec4VeblenPhi (sec4F ω₁ 1 + 1) 1`, and the strict inequality chain
  $\phi_{F_0^2(1)}(1) < E(1) < \phi_{F_1(1)}(1) < \phi_{F_2(1)}(1) = \phi_{F_\Omega(1)}(1) < H(1) < \phi_{F_{\omega_2+1}(1)}(1)$.

### 1.4 §7.1 (`1 → 2`, `main.tex:2040`): Literal Formula $y_n = \omega^{x'} \cdot (1 + n)$

- **Source statement**: To transform a solution of Problem 1 into Problem 2 when
  $y = \omega^x$ with $x = x' + 1$, the source sets $y_n = \omega^{x'} \cdot (1 + n)$
  (`main.tex:2040`).
- **Note**: For this choice, $y_0 = \omega^{x'}$ and $y_1 = \omega^{x'} \cdot 2$, so
  $\Delta y_1 = y_1 - y_0 = \omega^{x'} = y_0$, violating Condition (2)(a) ($y_0 < \Delta y_1$).
- **Formal counterexample**: `Papers.arxiv_1903_04609.erratum_sec7_1to2_literal`
  (`Papers/arxiv_1903_04609/Equivalences.lean:281`) proves at $y = \omega = \omega^{0+1}$ that
  `s n = ω ^ 0 * (1 + n)` satisfies `0 < s 0` and `IsAscendingSeq ω s`, yet
  `¬ (s 0 < diffSeq s 1)`.
- **Formalization**: `prob1ToProb2` and `prob1ToProb2_spec` (`Equivalences.lean:353, 375`) replace
  `1 + n` with `1 + 2 * n`, giving $y_0 = \omega^{x'} < \omega^{x'} \cdot 2 = \Delta y_1$ and
  nondecreasing differences $\Delta y_n = \omega^{x'} \cdot 2$.

### 1.5 §7.1 (`3 → 2`, `main.tex:2113–2118`): Literal Iteration $y_n = \psi_y^n(1)$

- **Source statement**: Given a solution $\psi_y$ to Problem 3 for $y \in V\phi_0$, the source
  defines $y_n = \psi_y^n(1)$, writing $1 \le \psi_y(1) - 1 \le \psi_y^2(1) - \psi_y(1) \le \dots$
  (`main.tex:2117`).
- **Note**: Allowing equality $y_0 = 1 \le \psi_y(1) - 1 = \Delta y_1$ does not satisfy the
  strict Condition (2)(a) ($y_0 < \Delta y_1$) whenever $\psi_y(1) = 2$. In particular, for
  $y = \omega$, the class-1 normal function $\psi(x) = x + 1$ ($1 \le x < \omega$) and
  $\psi(x) = x$ ($\omega \le x < \omega_1$) has first critical point $\omega$ yet gives
  $\Delta y_1 = \psi(1) - 1 = 1 = y_0$.
- **Formal counterexample**: `Papers.arxiv_1903_04609.erratum_sec7_3to2_literal`
  (`Papers/arxiv_1903_04609/Equivalences.lean:837`) exhibits such a normal function `ψ` of class
  `1` with `Ordinal.segDeriv ω₁ ψ 1 = ω` and
  `¬ (ψ^[0] 1 < diffSeq (fun n ↦ ψ^[n] 1) 1)`.
- **Formalization**: `prob3ToProb2` and `prob3ToProb2_spec` (`Equivalences.lean:914, 931`)
  iterate the double composition `(ψ y ∘ ψ y)^[n] 1` (i.e., $y_n = \psi_y^{2n}(1)$), guaranteeing
  $y_0 = 1 < \psi_y^2(1) - 1 = \Delta y_1$ as well as $\Delta y_n \le \Delta y_{n+1}$.

---

### 2. Domain, Boundary, and Typographical Formalization Notes

- **§1.3 (`main.tex:177, 202`) & §2 (`main.tex:260, 313, 315`)**: Domain condition
  `$1 < x < \omega_k$` stands for `$1 \le x < \omega_k$` (cf. `main.tex:196`); line 202 omits $\phi$
  in $\Lim_{x < \omega_k} \phi(1 + x) = \omega_k$; line 313 prints $\psi_{\lambda_\nu}$ for
  $\phi_{\lambda_\nu}$ (`Defs.lean`).
- **§3.1 (`main.tex:434, 439, 453`)**: Case $\gamma$ (`main.tex:434`) states "$x_n$ is of the
  second kind", while `main.tex:409` uses the same rule for $\eta = \Omega^\Omega$ ($x_n = \Omega$,
  third kind); formalized uniformly under `IsSuccLimit` (`VeblenHierarchy.lean`). Line 439 prints
  $x_n \ge 0$ for $x_n' \ge 0$, and line 453 prints $\phi_n$ for $\phi_\eta$.
- **§3.2–§3.4 (`main.tex:581, 599–600, 604, 614, 632, 658, 662, 672, 690, 698, 774, 782, 789, 793`)**:
  Line 672 writes "$\eta_{x'+1}$ is again third kind", whereas the finite strictly decreasing chain
  $\zeta_0 > \dots > \zeta_n \ge 1$ simply terminates at the first non-third-kind ordinal $\zeta_n$
  (`VeblenDistSeq.lean`). Line 774 writes $\omega < \alpha < \Omega$; `sec3_opow_deriv_eq` holds
  for all $\omega \le \alpha < \Omega$. Minor notation slips (`1 + η` for `1 + n`, `x_1` for
  `x_1'`, `τ_n` for `τ_η`, `y' > y` for `η' > η`, `τ_{η_n}` for `τ_{ζ_n}`, `ω^ω + 1` for
  `Ω^Ω + 1`, `φ(1+ν)` for `φ_1(1+ν)`, `η_ν = φ_1(η+1)` for `φ_1(η+ν)`, `ψ_2(2)` for `φ_2(2)`) are
  resolved in `VeblenHierarchy.lean` and `VeblenDistSeq.lean`.
- **§4.2 (`main.tex:860, 906, 926, 932`)**:
  - Line 860 prints $\eta \notin VF_\omega$ instead of $\eta \notin VF_0$ (`BachmannSeq.lean`).
  - Line 906 states Case F for *"a limit ordinal of the third number class"*, whereas §4.4 requires
    Case F for arbitrary limit ordinals $\zeta < \omega_2$ (including countable limits $\zeta < \Omega$);
    formalized for all limit $\zeta < \omega_2$ (`BachmannSeq.lean`, `BachmannProp4.lean`).
  - Lines 926 and 932 print $1 \le \xi < \xi_\eta$ with $\xi_\eta = \omega$; `sec4Phi` uses
    $F_{\zeta'}^\xi(1)$ for $1 \le \xi < \omega$ and $\Phi_\eta(\omega) = \eta$.
- **§4.4 (`main.tex:1344, 1381, 1390, 1398–1400, 1459–1464`)**: Typographical slips (`τ_ξ` for
  `τ_{ξ_η}`, `ξ_η = Ω` / `F_{ξ_η(1)}(1)` for `ζ < Ω` / `F_ζ(1)`, `ρ + ξ_η` for `ρ + \tilde{ξ}_η`,
  `F_{ζ_1}(μ+1)` for `F_{ζ+1}(μ+1)`, `\tilde{ξ}` for `\tilde{ξ}_η`, `Vφ_{η+1}` for
  `Vφ_{\tilde{η}+1}`) are handled accurately in `BachmannProp4.lean` and `BachmannDistSeq.lean`.
- **§5.1–§5.2 (`main.tex:1525, 1537, 1549–1550, 1596, 1605, 1656–1667, 1695–1697`)**:
  - Line 1525 specifies $1 \le x < \tau_\eta$ for Condition 2), whereas Condition 2(b) applies from
    $x = 0$ ($0 \le x < \tau_\eta$, matching §3.2 and §4.3 line 997); `LimitAnalysis.lean` uses
    `0 ≤ x < tau η`.
  - Lines 1537, 1549–1550, 1596, 1605, 1656–1667, 1695–1697 contain minor index/symbol typos
    corrected in `LimitAnalysis.lean` (`x₁' = x₁ - 1` from §3.3).
- **§6.1–§6.3 (`main.tex:1892` and `1816, 1842, 1844, 1864, 1875, 1909, 1929, 1936, 1967–1979`)**:
  Line 1892 prints $\tau_\eta < \Omega$ whereas §3.2/§5 third-kind sequences have $\tau_\eta = \Omega$;
  `NumberTheoreticAnalog.lean` proves the sharp impossibility for $\tau_\eta \le \Omega$
  (`sec6_no_class3_seq_assignment`) together with its $\tau_\eta < \Omega$ corollary
  (`sec6_no_class3_seq_assignment_lt`), and fixes the remaining subscript slips.
- **§7.1 (`3 → 4`, `main.tex:2128–2130`) & §7.2 (`main.tex:2072, 2160, 2190`)**:
  Lines 2128–2130 specify $F(f(x)) = f(x)$ and $F(f(x) + y) = f(x) + \psi_{f(x+1)}(y)$ for
  $1 \le x < \Omega$ and $1 \le y < f(x+1)$ (with parentheses misprints `F(f(x)=f(x)` and
  `F(f(x+y)`), omitting the base interval $1 \le z < f(1)$; `prob3ToProb4`
  (`EquivalenceComments.lean:158`) assigns $F(z) = \psi_{f(1)}(z)$ on $[1, f(1))$ so that $f$ is
  the full derivative $F'$. Line 2072 prints `1 ≤ x < Δ y_0` and `ψ_n` for `1 ≤ x < Δ y_{n+1}` and
  `ψ_y`; line 2160 prints `\{Delta y_{n_0+1}`; and line 2190 omits $x_2 > 0$ (covered in the
  subsequent $x_2 = 0$ case at line 2193).

## Source & Attribution

- **Title**: *A Translation of "Die Normalfunktionen und das Problem der ausgezeichneten Folgen von Ordnungszahlen" by Heinz Bachmann*
- **Author(s)**: Heinz Bachmann
- **Translator**: Martin Dowd
- **Copyright**: Original German article by Heinz Bachmann (1950); 2019 English translation by Martin Dowd posted with permission of the editors of *Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich* under CC BY 4.0.
- **Source**: https://arxiv.org/abs/1903.04609 (`arXiv:1903.04609v1`); Vierteljahrsschrift der Naturforschenden Gesellschaft in Zurich, 1950, 115-147
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author, translator, or copyright holders is implied.

---

## Scope

This directory formalizes the compiled LaTeX contents of `main.tex`
(Heinz Bachmann's 1950 paper on normal functions and distinguished sequences of ordinal numbers,
in the English translation by Martin Dowd, `arXiv:1903.04609`) across all sections (§1–§7).

- **Axioms**: Every definition, construction, theorem, adjusted formulation, and counterexample in
  `Papers.arxiv_1903_04609` and `PaperLib/SetTheory/Ordinal/NormalSegment.lean` is proved **under
  standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
  axioms or open-conjecture assumptions.
- **Discrepancies and repairs**: Where the source omits a cardinal regularity hypothesis (`k = ω`),
  reverses an inequality (`φ_{η₀}(1) ≤ τ_{η₀}`), omits a `+ 1` index in `E(1) = ϕ_{F₀²(1)}(1)`, or
  uses literal §7.1 maps failing `y₀ < Δ y₁`, we prove explicit counterexample theorems under
  standard Lean axioms and prove the corresponding adjusted formulations; see [Formalization Notes](#formalization-notes).

---

## Shared Foundations

- `PaperLib/SetTheory/Ordinal/NormalSegment.lean`: universe-polymorphic theory of normal
  functions on initial ordinal segments `[1, κ)` (`Ordinal.IsNormalOn`), value sets
  (`Ordinal.segVal`), normal extensions (`Ordinal.segExtend`), fixed-point derivatives
  (`Ordinal.segDeriv`), club enumerators (`Ordinal.segEnum`), common-value intersections
  (`Ordinal.segInter`), and diagonalization theorems (`Ordinal.isNormalOn_diag_one`,
  `Ordinal.not_isNormalOn_diag_of_one_lt`) for regular uncountable cardinals `c`.

---

## Module Map

- `Papers/arxiv_1903_04609/Defs.lean`: §1–§2 definitions (`IsSecondKind`, `IsThirdKind`,
  `IsAscendingSeq`, `hardySeqFn`, `IsNormalClass`, `IsNormalClassZero`, `arrowRel`), regular-class
  Theorems 1–3 (`sec2_theorem1`, `sec2_theorem2`, `sec2_theorem3`), diagonalization
  (`sec2_diag_normal`, `sec2_slice_not_normal`), and counterexample
  `erratum_k_omega_normal_no_fixed_point`.
- `Papers/arxiv_1903_04609/VeblenHierarchy.lean`: §3.1–§3.2 fundamental sequences (`veblenLen`,
  `veblenSeq`), Veblen hierarchy (`veblenPhi`), `τ_η ≤ φ_η(1)` repair (`veblen_tau_le_phi_one`)
  and counterexample (`erratum_sec3_phi_le_tau`), and embedding proposition (`veblen_prop_tilde`).
- `Papers/arxiv_1903_04609/VeblenDistSeq.lean`: §3.3–§3.4 maximal Veblen index (`maxVeblenIdx`),
  distinguished sequences up to `E(1)` (`veblenDistSeq`, `sec3_distSeq_valid`), and comparison
  with Cantor's `ε`-numbers (`sec3_opow_deriv_eq`, `veblenPhi_one_eq_epsilon`, `cantorEps`,
  `cantorEta`, `cantorZeta`, `cantorTower`, `cantorLambda_eq`).
- `Papers/arxiv_1903_04609/BachmannClassTwo.lean`: §4.1–§4.2 second-class normal hierarchy
  `sec4F` (`ζ ≤ ω_ 2 + 1`), Condition II (`sec4F_condII`), maximal index existence
  (`sec4F_exists_last`), and canonical decomposition (`sec4LastIndex`, `sec4Arg`, `sec4Rho`).
- `Papers/arxiv_1903_04609/BachmannSeq.lean`: §4.2–§4.3 Cases A–G segment maps (`sec4Xi`,
  `sec4Phi`, `sec4_cases_spec`, `sec4Phi_isNormal_seg`) and fundamental sequences (`sec4Len`,
  `sec4Seq`, `sec4Seq_iSup`, `sec4_seq_init_seg`).
- `Papers/arxiv_1903_04609/BachmannHierarchy.lean`: §4.3 Bachmann hierarchy `sec4VeblenPhi`
  (`𝔉₁`) up to `sec4F (ω_ 2 + 1) 1`, agreement with `veblenPhi` (`sec4VeblenPhi_eq_veblenPhi`),
  Propositions 1–3 (`sec4_prop1`, `sec4_prop2`, `sec4_prop3`), and `sec4VeblenPhi_spec`.
- `Papers/arxiv_1903_04609/BachmannProp4.lean`: §4.4 order/monotonicity lemmas and Proposition 4
  (`sec4_prop4`).
- `Papers/arxiv_1903_04609/BachmannDistSeq.lean`: §4.4 maximal index (`sec4MaxIdx`),
  distinguished sequences up to `H(1)` (`sec4DistSeq`, `sec4_distSeq_valid`), comparison chain
  (`sec4_E1_eq_F0_omega1`, `sec4_H1_eq`, `sec4_H1_gt_chain`, `sec4_H1_lt_top`), and counterexample
  `erratum_sec4_E1_eq_F0_sq`.
- `Papers/arxiv_1903_04609/LimitAnalysis.lean`: §5 structural analysis of length-`Λ` hierarchies
  (`BachmannCoreSystem`, `BachmannSystem`, `sec5_theorem1_restricted`, `sec5_theorem1`,
  `sec5_theorem2`, `sec5_theorem2'`, `BachmannSystem.distSeq`, `sec5_theorem3`).
- `Papers/arxiv_1903_04609/NumberTheoreticAnalog.lean`: §6 number-theoretic hierarchy
  (`NumberTheoreticSystem`, `sec6_theorem1`, `sec6_theorem2`), non-existence of third-class
  systems (`sec6_no_class3_seq_assignment`, `sec6_no_class3_seq_assignment_lt`), and constrained
  sequences on `ω₁` (`sec6_constrained_initial_segment`, `sec6_no_constrained_all_omega1`).
- `Papers/arxiv_1903_04609/Equivalences.lean`: §7.1 difference sequences (`diffSeq`), Problems 1–4
  (`Problem1`, `Problem2`, `Problem3`, `Problem4`), constructive equivalences `1 ↔ 2`
  (`sec7_equiv_1_2`) and `2 ↔ 3` (`sec7_equiv_2_3`), and literal counterexamples
  (`erratum_sec7_1to2_literal`, `erratum_sec7_3to2_literal`).
- `Papers/arxiv_1903_04609/EquivalenceComments.lean`: §7.1 equivalence `3 ↔ 4` (`sec7_equiv_3_4`),
  §7.2 Comment 1 (`sec7_comment1_counterexample`, `not_exists_fullDiffDistSeqProblem`,
  `sec7_comment1_equiv_2b`), §7.2 Comment 2 (`cnfExtend`, `sec7_comment2_equiv`), non-vacuity
  (`exists_fullDistSeqProblem`), and full equivalence (`sec7_problems_tfae`).

---

## Fidelity Matrix

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| §1.1 (main.tex:59–122) | `IsSecondKind`, `IsThirdKind`, `sec1_limit_length_bounds`, `sec1_thirdClass_limit_classification` | Limit ordinal `x`, length `lam`; Lean takes `IsSuccLimit x`, `IsSuccLimit lam` matching §1.1.5 | Limit length bounds `ω ≤ lam ≤ x`, sequence characterizations, disjoint classification of `< ω_ 2` limits | `Ordinal.IsSuccLimit`, `ω₁`, `ω_ 2`, `IsSecondKind`, `IsThirdKind` | Canonical `Ordinal`, no surrogate types; explicit strict monotonicity & supremum match `Lim` | FAITHFUL |
| §1.2 (main.tex:124–140) | `IsAscendingSeq`, `hardySeqFn`, `hardySeqFn_zero`, `hardySeqFn_add_one`, `hardySeqFn_limit` | Limit `y < ω₁` (and ascending `ω`-seq assignment `seq`) | Strictly increasing `ω`-sequence converging to `y`; Hardy function transfinite equations on `0`, `y' + 1`, and limit `y` | `IsAscendingSeq`, `hardySeqFn`, `Ordinal.IsSuccLimit` | Standard `ℕ → Ordinal` sequences and `Ordinal.limitRecOn`; totalized `seq` guarded on limit ordinals | FAITHFUL |
| §1.3 (main.tex:171–215) | `IsNormalClass`, `IsNormalClassZero`, `sec1_le_apply`, `sec1_sub_le_sub`, `sec1_deriv_normal_of_regular`, `erratum_k_omega_normal_no_fixed_point` | Source assumes any `k > 0`; Lean adds `(ℵ_ k).IsRegular` (`hreg`) and fixes `1 < x` typo (`main.tex:177`) to `1 ≤ x` | `x ≤ f x`, `x₂ - x₁ ≤ f x₂ - f x₁`, normality of `segDeriv (ω_ k) φ`; counterexample at `k = ω` proves regularity necessity | `PaperLib.Ordinal.IsNormalOn`, `PaperLib.Ordinal.segDeriv`, `Cardinal.IsRegular`, `ω_ k` | `IsNormalClass k f` is `PaperLib.Ordinal.IsNormalOn (ω_ k) f`; `IsRegular` repair justified by `erratum_k_omega_normal_no_fixed_point` | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §2 Thm 1 (main.tex:235–242) | `sec2_theorem1` | `k > 0` implicit via `hφ : IsNormalClass k φ`, `x < ω_ k`, limit `lam`, strictly increasing `g` with `0 < g 0` (matching `1 ≤ g ν` implicitly or `g 0 > 0`) | `φ x = ⨆ ν < lam, φ (g ν)` and strict monotonicity of `ν ↦ φ (g ν)` | `IsNormalClass`, `Set.Iio` | Works for any `k` without regularity; handles non-`0`-based ascending sequences faithfully | FAITHFUL |
| §2 Thm 2 (main.tex:256–290) | `sec2_theorem2` | Source omits regularity of `ℵ_ k` and prints `1 < x`; Lean requires `hk : 0 < k`, `hreg : (ℵ_ k).IsRegular`, `hφ`, `hlim` (limit values), and `1 ≤ x` | Iteration formulas `φ' 1 = ⨆ n, φ^[n] 1` and `φ' (x + 1) = ⨆ n, φ^[n] (φ' x + 1)` with strict monotonicity | `PaperLib.Ordinal.segDeriv`, `Function.iterate`, `Cardinal.IsRegular` | `hreg` resolves singular-cardinal gap (`k = ω`); uses `PaperLib.Ordinal.segDeriv` on `[1, ω_ k)` | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §2 Thm 3 (main.tex:291–350) | `sec2_theorem3` | Source assumes length `lam < ω_ k` family under condition I) without regularity; Lean requires `hk : 0 < k`, `hreg : (ℵ_ k).IsRegular`, `hφ`, `hlim`, `hcond` | Common-value intersection `ψ = segInter (ω_ k) φ` is normal of class `k`, has `segVal = ⋂`, and satisfies cofinal `σ`-limit formulas | `PaperLib.Ordinal.segInter`, `PaperLib.Ordinal.segDeriv`, `PaperLib.Ordinal.segVal` | Resolves `1 < x` typo (`main.tex:315`) and singular-cardinal gap; faithful to Veblen's cofinal-sequence formula | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §2.4 (main.tex:352–374) | `sec2_diag_normal`, `sec2_slice_not_normal` | Length-`ω_ k` family satisfying IIa)–IIb), with `hk : 0 < k`, `hreg : (ℵ_ k).IsRegular` | Diagonal `x ↦ φ x 1` is normal of class `k`; each fixed `a` (`1 < a < ω_ k`) slice `μ ↦ φ μ a` fails normality | `PaperLib.Ordinal.segVal`, `PaperLib.Ordinal.segDeriv`, `IsNormalClass` | Regularity added via `hreg` as in Thms 2–3; proves non-normality directly from `φ μ a > μ` | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §3.1 (main.tex:380–449) | `veblenLen`, `veblenSeq`, `veblenSeq_iSup`, `veblenSeq_limit_subseq`, `veblenSeq_zero_le_of_between` | Limit ordinal `η ≤ ω₁ ^ ω₁` (`hη_lim`, `hη_le`); Case γ generalized from second-kind `x_n` to `IsSuccLimit` matching `η = Ω^Ω` | Cofinal ascending sequence `veblenSeq η` of length `veblenLen η ≤ ω₁`, subsequence coherence 2)(a), and between-terms lower bound 2)(b) | `Ordinal.log`, `Ordinal.div`, `Ordinal.mod`, `ω₁` | Faithful CNF decomposition in base `ω₁`; Cases α–δ and recursive remainder exact | FAITHFUL |
| §3.2 Def & Thm (main.tex:451–574) | `veblenPhi`, `veblenPhi_normal`, `veblenPhi_arrow`, `veblen_tau_le_phi_one`, `erratum_sec3_phi_le_tau` | `η ≤ ω₁ ^ ω₁ + 1`; for `veblen_tau_le_phi_one`, second-kind `η ≤ ω₁ ^ ω₁` | Existence and specification of `𝔉₀`: class-1 normality, limit values, arrow relation `3)`, and amended inequality `veblenLen η ≤ veblenPhi η 1` (`erratum_sec3_phi_le_tau` refutes reversed source claim at `η = ω`) | `PaperLib.Ordinal.segDeriv`, `PaperLib.Ordinal.segInter`, `arrowRel` | Reversed inequality at `main.tex:570` refuted under standard axioms and amended | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §3.2 Prop (main.tex:577–605) | `veblen_prop_tilde` | Limit `η < ω₁ ^ ω₁`, `veblenLen η < ω₁`, `veblenPhi η 1 = veblenLen η` | Existence of third-kind `ηt ≤ ω₁ ^ ω₁` extending `veblenSeq η` with `veblenSeq ηt (veblenLen η) = η` and `veblenLen η ∈ segVal ω₁ (veblenPhi (ηt + 1))` | `veblenLen`, `veblenSeq`, `veblenPhi`, `PaperLib.Ordinal.segVal` | Direct constructive case split across CNF cases α–γ; zero missing hypotheses | FAITHFUL |
| §3.3 (main.tex:607–704) | `maxVeblenIdx`, `exists_maxVeblenIdx`, `veblenDistSeq`, `sec3_distSeq_valid` | Limit ordinal `y < veblenPhi (ω₁ ^ ω₁ + 1) 1` | Maximal index `maxVeblenIdx y ≤ ω₁ ^ ω₁` on `Vφ₀` and distinguished `ω`-sequence `veblenDistSeq y` with `0 < veblenDistSeq y 0` and `IsAscendingSeq y` | `maxVeblenIdx`, `veblenDistSeq`, `IsAscendingSeq` | Uniquely determines sequences by well-founded ordinal descent (`main.tex:672` finite-descent slip faithfully resolved) | FAITHFUL |
| §3.4 (main.tex:705–802) | `sec3_opow_deriv_eq`, `veblenPhi_one_eq_epsilon`, `cantorEps`, `cantorEta`, `cantorZeta`, `cantorTower`, `cantorLambda_eq`, `cantorEps_eq`, `cantorEta_eq`, `cantorZeta_eq` | Source states `ω < α < ω₁` for `α ^ ·` and `1 ≤ ν < ω₁` for `ε_ν, η_ν, ζ_ν`; Lean relaxes to `ω ≤ α < ω₁` and all `ν < ω₁` | Derivative of `(α ^ ·)` equals `veblenPhi 1 (β + (x - 1))`; identifies `cantorEps`, `cantorEta`, `cantorZeta`, and `cantorLambda = veblenPhi 2 ω` | `Ordinal.epsilon`, `veblenPhi`, `PaperLib.Ordinal.segDeriv` | Connects directly to Mathlib's `Ordinal.epsilon`; generalizes `ω < α` to `ω ≤ α` and `1 ≤ ν` to `ν < ω₁` | GENERALIZES |
| §4.1 (main.tex:804–832) | `sec4F`, `sec4F_isNormalClass`, `sec4F_values_limit`, `sec4F_condII`, `sec4F_exists_last` | Index `ζ ≤ ω_ 2 + 1` (and `η ∈ segVal (ω_ 2) (sec4F 0)` for maximal index) | Class-2 normal hierarchy `F_ζ` up to `ω_ 2 + 1`, limit values, derivative/intersection Condition II, and unique maximal index `sec4LastIndex η` | `IsNormalClass 2`, `PaperLib.Ordinal.segDeriv`, `PaperLib.Ordinal.segInter`, `ω_ 2` | Faithful transfinite definition using `NormalSegment` on `[1, ω_ 2)`; non-trivial diagonal `F_{ω_ 2}(ξ) = F_ξ(1)` | FAITHFUL |
| §4.2 (main.tex:833–971) | `sec4Xi`, `sec4Phi`, `sec4_cases_spec`, `sec4Phi_isNormal_seg`, `sec4Len`, `sec4Seq`, `sec4_seq_init_seg` | Limit `ω₁ < η ≤ sec4F (ω_ 2 + 1) 1`; fixes `VF_ω` (`main.tex:860`) to `VF_0` and generalizes Case F (`main.tex:906`) to all limit `ζ < ω_ 2` | Exhaustive Cases A–G, normality of `sec4Phi η` on `[1, sec4Xi η]`, fundamental sequences `sec4Seq η` of length `sec4Len η ≤ ω₁`, and Property 2)(a) | `sec4LastIndex`, `sec4Arg`, `sec4Rho`, `PaperLib.Ordinal.IsNormalOn` | Generalizes Case F to countable limit `ζ < ω₁` needed in §4.4 and handles Case E' endpoint `Φ_η(ω) = η` (`main.tex:926, 932`) | GENERALIZES |
| §4.3 (main.tex:972–1309) | `sec4VeblenPhi`, `sec4VeblenPhi_eq_veblenPhi`, `sec4_prop1`, `sec4_prop2`, `sec4_prop3`, `sec4VeblenPhi_spec`, `sec4VeblenPhi_tau_le_phi_one` | `η ≤ sec4F (ω_ 2 + 1) 1`; `sec4_prop1` relaxes `IsNormalClass 2 F` on `[1, ω_ 2)` (and redundant `β < ω_ 2`) to segment properties on `[1, β]` | Agreement of `𝔉₁` with `𝔉₀` up to `ω₁ ^ ω₁ + 1`, lifting Proposition 1, Hausdorff additive-principal Proposition 2, Case A–G step arrows Proposition 3, and Properties 1)–2) for `𝔉₁` | `sec4Phi`, `sec4Seq`, `arrowRel`, `Ordinal.IsPrincipal` | Generalizes Prop 1 to segment maps `Φ_η` (`main.tex:1303`) while matching §4.3 induction and Hausdorff's lemma | GENERALIZES |
| §4.4 Prop 4 (main.tex:1319–1406) | `sec4_prop4`, `sec4VeblenPhi_le_of_phi`, `sec4VeblenPhi_caseF_mono` | Second-kind `η < sec4F ω₁ 1` with `sec4VeblenPhi η 1 = sec4Len η` | Existence of third-kind `ηt ≤ sec4F ω₁ 1` extending `sec4Seq η` with `sec4Seq ηt (sec4Len η) = η` and `sec4Len η ∈ segVal ω₁ (sec4VeblenPhi (ηt + 1))` | `sec4VeblenPhi`, `sec4Seq`, `sec4Len`, `sec4F` | Faithful across Cases A–F (using extended Case F for countable limit `ζ < ω₁`) | FAITHFUL |
| §4.4 `H(1)` & `E(1)` (main.tex:1407–1485) | `veblenE1`, `bachmannH1`, `sec4MaxIdx`, `sec4DistSeq`, `sec4_distSeq_valid`, `sec4_E1_eq_F0_omega1`, `sec4_H1_eq`, `sec4_H1_gt_chain`, `sec4_H1_lt_top`, `erratum_sec4_E1_eq_F0_sq` | Limit `y < bachmannH1 := sec4VeblenPhi (sec4F ω₁ 1 + 1) 1` | Maximal index `≤ sec4F ω₁ 1`, ascending sequences for all limit `y < H(1)`, `E(1) = ϕ_{F₀²(1)+1}(1)`, strict chain to `H(1) < ϕ_{F_{ω_2+1}(1)}(1)`, and counterexample at `main.tex:1484` | `sec4MaxIdx`, `sec4DistSeq`, `veblenE1`, `bachmannH1` | Refutes misprinted `ϕ_{F₀²(1)}(1) = E(1)` and clarifies Remark 2 bound `H(1)` (`main.tex:1313, 1427, 1477`) | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §5.1–§5.2 Thm 1–3 (main.tex:1487–1789) | `BachmannCoreSystem`, `BachmannSystem`, `sec5_theorem1_restricted`, `sec5_theorem1`, `sec5_theorem2`, `sec5_theorem2'`, `sec5_theorem3` | `BachmannCoreSystem Λ` (`1)–2)`, fixing `1 ≤ x` to `0 ≤ x < τ_η` at line 1525) and `BachmannSystem Λ` (`1)–4)`) | Empty `⋂` for ascending `ω₁`-sequences (restricted & full), `Λ < ω_ 2`, `IsThirdKind Λ` (`ω₁ ≤ Λ`), and distinguished `ω`-sequences for all limit `y < ω₁` | `BachmannCoreSystem`, `BachmannSystem`, `IsThirdKind`, `IsAscendingSeq` | Faithful bundle capturing §5.1 1)–4) with zero omitted conditions; both `sec5_theorem1_restricted` and `sec5_theorem1` proved | FAITHFUL |
| §6.1–§6.2 (main.tex:1791–1888) | `NumberTheoreticSystem`, `sec6_theorem1`, `sec6_theorem2` | Length `lam ≤ ω₁` system of strictly monotone class-`0` functions with self-iteration and diagonalization | Empty `⋂ n, segVal ω (f (η'_n))` when `⨆ η'_n < lam`, and strict ordinal length bound `lam < ω₁` | `NumberTheoreticSystem`, `IsNormalClassZero`, `segVal ω` | Faithful axiomatization of `𝔉'`; constructive `sInf` argument for `lam < ω₁` | FAITHFUL |
| §6.3 (main.tex:1889–1985) | `sec6_no_class3_seq_assignment`, `sec6_no_class3_seq_assignment_lt`, `IsConstrainedSeqOn`, `sec6_constrained_initial_segment`, `sec6_no_constrained_all_omega1` | Statement at `main.tex:1892` prints `τ_η < Ω`; Lean proves both sharp `τ_η ≤ ω₁` and `< ω₁` impossibilities, plus second-class constrained existence vs. impossibility | No coherent §3.2(2a)–(2b) assignment exists on `< ω_ 2`; second-class constrained sequences exist on every initial segment `≤ x < ω₁` (`sec6_constrained_initial_segment`) but not on all `< ω₁` (`sec6_no_constrained_all_omega1`) | `NumberTheoreticSystem`, `IsConstrainedSeqOn`, `arrowRel` | Proves both sharp `≤ ω₁` and literal `< ω₁` non-existence; explicitly builds initial-segment assignment up to `x` | FAITHFUL |
| §7.1 `1 ↔ 2` & `2 ↔ 3` (main.tex:1987–2120) | `diffSeq`, `Problem1`, `Problem2`, `Problem3`, `erratum_sec7_1to2_literal`, `prob1ToProb2`, `sec7_equiv_1_2`, `erratum_sec7_3to2_literal`, `prob3ToProb2`, `sec7_equiv_2_3` | Formulations on `Vφ₀`; source maps at `main.tex:2040` and `2113–2118` fail `y₀ < Δ y₁` | Explicit constructive bi-implications `1 ↔ 2` and `2 ↔ 3`, plus counterexamples refuting the literal `1 → 2` and `3 → 2` maps | `Problem1`, `Problem2`, `Problem3`, `diffSeq`, `PaperLib.Ordinal.segVal` | Repairs `1 → 2` via `1 + 2 * n` and `3 → 2` via `(ψ y ∘ ψ y)^[n] 1`; refutes literal constructions under standard axioms | SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes) |
| §7.1 `3 ↔ 4` (main.tex:2121–2145) | `Problem4`, `prob3ToProb4`, `prob4ToProb3`, `sec7_equiv_3_4` | Source omits initial segment `1 ≤ z < f 1` in defining `F` (`main.tex:2128–2130`) | Constructive equivalence `3 ↔ 4`, setting `F z = ψ (f 1) z` on `1 ≤ z < f 1` so `F' = f` | `Problem3`, `Problem4`, `PaperLib.Ordinal.segDeriv`, `IsNormalClass 1` | Faithfully handles piecewise continuity via additive-principal decomposition on `Vφ₀` | FAITHFUL |
| §7.2 Comments 1–2 & TFAE (main.tex:2147–2218) | `sec7_comment1_counterexample`, `not_exists_fullDiffDistSeqProblem`, `sec7_comment1_equiv_2b`, `cnfExtend`, `sec7_comment2_equiv`, `exists_fullDistSeqProblem`, `sec7_problems_tfae` | Countable limit ordinals `< ω₁` and Cantor normal form | Refutes `(2a) ∧ (2b)` globally at `Ordinal.epsilon 0 + ω`, equates `FullDistSeqProblem` with `WeakDiffDistSeqProblem` and `Problem1`, constructs a real witness (`exists_fullDistSeqProblem`), and proves `List.TFAE` across all six formulations | `FullDistSeqProblem`, `WeakDiffDistSeqProblem`, `FullDiffDistSeqProblem`, `Ordinal.CNF` | Jointly witnesses non-vacuity of all six equivalent problems under standard axioms | FAITHFUL |
