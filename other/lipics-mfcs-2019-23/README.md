# Recursion Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations (`lipics-mfcs-2019-23`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2019.23`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Olivier Bournez and Arnaud Durand, *"Recursion Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations"* (LIPIcs MFCS 2019, `doi:10.4230/LIPIcs.MFCS.2019.23`).

Every definition and theorem in this formalization is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems. Alongside faithful formalizations of all sections (discrete calculus, Kalmár elementary functions, computable functions, `L`-ODEs, the algebra `DL`, polynomial-time characterizations, and nondeterministic parametric length-ODEs), this development records literal wording discrepancies in six source statements (Theorem 19, Lemma 26, Lemma 28, Example 37, Theorem 40, and Theorem 43), proving explicit Lean counterexamples to the literal formulations alongside the corresponding repaired theorems under **Formalization Notes** below.

## Source & Attribution

- **Title**: *Recursion Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations*
- **Author(s)**: Olivier Bournez and Arnaud Durand
- **Copyright**: Copyright © 2019 Olivier Bournez and Arnaud Durand (retained under CC BY 3.0).
- **Source**: `lipics-mfcs-2019-23`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23; LIPIcs MFCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Results

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (Discrete calculus, Theorem 4, Lemma 9) | `DiscreteCalculus` | `Papers.lipics_mfcs_2019_23.discreteDeriv`, `Papers.lipics_mfcs_2019_23.discreteIntegral_discreteDeriv`, `Papers.lipics_mfcs_2019_23.linearODESol_eq`, `Papers.lipics_mfcs_2019_23.vecSupNorm_linearODE_le` |
| Section 3–4 (Kalmár elementary functions, Theorem 18) | `Elementary` | `Papers.lipics_mfcs_2019_23.IsElementary`, `Papers.lipics_mfcs_2019_23.ScalarLiClass`, `Papers.lipics_mfcs_2019_23.LiClass`, `Papers.lipics_mfcs_2019_23.elementary_iff_scalarLiClass`, `Papers.lipics_mfcs_2019_23.elementary_iff_liClass` |
| Section 4 (Discrete ODEs & computability, Theorem 19) | `Computability` | `Papers.lipics_mfcs_2019_23.not_totalRecursive_of_odeClassNoSub`, `Papers.lipics_mfcs_2019_23.computable_iff_odeClass_rfind` |
| Section 5.1 (`L`-ODEs, Lemmas 24 & 26) | `LengthODE` | `Papers.lipics_mfcs_2019_23.lodeSol`, `Papers.lipics_mfcs_2019_23.lode_eq_add_jumpIntegral`, `Papers.lipics_mfcs_2019_23.not_alternativeView_literal`, `Papers.lipics_mfcs_2019_23.alternativeView_jumpIndex` |
| Section 5.2 (Linear ODEs & `sg`-polynomials, Lemmas 28 & 33) | `LengthODE` | `Papers.lipics_mfcs_2019_23.not_polyTime_of_linearODE_selfLength`, `Papers.lipics_mfcs_2019_23.computableInPolyTime_linearODE`, `Papers.lipics_mfcs_2019_23.SgPoly`, `Papers.lipics_mfcs_2019_23.EssentiallyLinearODEData`, `Papers.lipics_mfcs_2019_23.computableInPolyTime_linearLODE` |
| Section 6 (`DL` algebra & `DL ⊆ FPTIME`, Example 37, Theorem 38) | `DL` | `Papers.lipics_mfcs_2019_23.InDL`, `Papers.lipics_mfcs_2019_23.NatInDL`, `Papers.lipics_mfcs_2019_23.computableInPolyTime_linearLengthODE`, `Papers.lipics_mfcs_2019_23.inDL_subset_computableInPolyTime` |
| Section 6 (Register machines & multi-tape TM compiler) | `RegisterMachine`, `TMTapeRM`, `TMWorkRM`, `TMSimulation` | `Papers.lipics_mfcs_2019_23.RMProgram`, `Papers.lipics_mfcs_2019_23.RMComputableInPolyTime`, `Papers.lipics_mfcs_2019_23.rmComputableInPolyTime_of_computableInPolyTime` |
| Section 6 (`DL = FPTIME` & Example 37 completion) | `Characterizations` | `Papers.lipics_mfcs_2019_23.natInDL_iff_computableInPolyTime`, `Papers.lipics_mfcs_2019_23.inDL1_iff_computableInPolyTime`, `Papers.lipics_mfcs_2019_23.inDL_iff_computableInPolyTime`, `Papers.lipics_mfcs_2019_23.not_natInDL_twoPowSqrt`, `Papers.lipics_mfcs_2019_23.inDL_twoPowSqrtBitLen` |
| Section 6 (Normal linear length-ODEs, Theorem 40) | `NormalODE`, `NormalODELowerBound` | `Papers.lipics_mfcs_2019_23.not_fptime_iff_normalLinearLengthODE_literal`, `Papers.lipics_mfcs_2019_23.fptime_iff_normalLinearLengthODE_exp` |
| Section 7 (`FNP` / `NP` via parametric length-ODEs, Theorem 43) | `FNPCompiler`, `FNP` | `Papers.lipics_mfcs_2019_23.not_fnp_iff_normalLinearLengthODEWithParam_literal`, `Papers.lipics_mfcs_2019_23.odeTraceRel_mem_FNP`, `Papers.lipics_mfcs_2019_23.exists_odeTraceRel_of_mem_FNP`, `Papers.lipics_mfcs_2019_23.mem_np_iff_normalLinearLengthODEWithParam` |

## Formalization Notes

Six results in the source paper (LIPIcs MFCS 2019, #23) admit concrete counterexamples under their literal text while holding cleanly under the intended mathematical formulations:

1. **Theorem 19 (Section 4, subtraction `-` omitted from the basis):**
   The literal statement lists only `{0, π_i^p, s}` closed under composition and discrete ODE schemata, omitting subtraction `-` (and addition `+`). Because discrete ODE solutions starting from nonnegative inputs and derivatives remain monotone, every function generated without `-` is componentwise monotone (`Papers.lipics_mfcs_2019_23.odeClassNoSub_mono`), so even the total computable parity function `y ↦ y 0 % 2` cannot be represented via minimization over that class (`Papers.lipics_mfcs_2019_23.not_totalRecursive_of_odeClassNoSub`). Including `-` in the basis (`Papers.lipics_mfcs_2019_23.OdeClass`) yields the full equivalence (`Papers.lipics_mfcs_2019_23.computable_iff_odeClass_rfind`).

2. **Lemma 26 (Section 5.1, `F(L(x, y), y)` reindexing):**
   The literal equation `f(x, y) = F(L(x, y), y)` where `F` solves the paper's literal IVP `∂F/∂t = ΔL(t, y) · h(F(t, y), t, y)` with `F(0, y) = f(L(0, y), y)` fails because `F` is stepped along `L(t, y)` at `t` rather than along the jump points `α(u)` (for instance, taking `L(x) = x.size`, `h(v, x, y) = x`, and `f(0) = 0` gives `L(0) = 0`, `L(1) = 1`, `L(2) = L(3) = 2`, `L(4) = 3`, so `f(4) = 4` while `F(L(4)) = F(3) = 1`, missing the jump at `t = 3`: `Papers.lipics_mfcs_2019_23.not_alternativeView_literal`). Indexing `F` instead by the jump count `J_L(x, y)` using the increasing jump enumeration `α` (`jumpEnum`) gives the exact identity (`Papers.lipics_mfcs_2019_23.alternativeView_jumpIndex`; only the forward direction of Lemma 26 is formalized).

3. **Lemma 28 (Section 5.2, extra `ℓ(‖f‖)` term in Condition 2):**
   Literal Condition 2 allows `ℓ(‖A(f, x, y)‖) ≤ ℓ(‖f‖) + p_A(x, ℓ(y))`, which permits `A(v) = v` and hence the quadratic system `f(0) = 2`, `f'(x) = f(x) · f(x)`, whose solution satisfies `2^(2^x) ≤ f(x)` and is not computable in polynomial time (`Papers.lipics_mfcs_2019_23.not_polyTime_of_linearODE_selfLength`). Removing the `ℓ(‖f‖)` term from the `A` bound (`ℓ(‖A(v, x, y)‖) ≤ p_A(x + ℓ(y))`) while keeping `ℓ(‖B(v, x, y)‖) ≤ ℓ(‖v‖) + p_B(x + ℓ(y))` restores polynomial-time computability (`Papers.lipics_mfcs_2019_23.computableInPolyTime_linearODE`).

4. **Example 37 (Section 6, `2^{⌊√x⌋}` vs `2^{⌊√ℓ(x)⌋}`):**
   The literal function `x ↦ 2^{⌊√x⌋}` has binary length `⌊√x⌋ + 1`, which is exponential in `ℓ(x)` and therefore lies outside `FPTIME` and `DL` (`Papers.lipics_mfcs_2019_23.not_natInDL_twoPowSqrt`). Replacing `⌊√x⌋` with `⌊√ℓ(x)⌋` keeps the output size polynomial and lies in `DL` (`Papers.lipics_mfcs_2019_23.inDL_twoPowSqrtBitLen`); all remaining functions of Example 37 (`2^{ℓ(x)}`, `2^{ℓ(x)·ℓ(y)}`, `if`, `suffix`, `⌊√x⌋`, `⌊x/y⌋`) lie in `DL` as stated (`DL.lean`, `Characterizations.lean`).

5. **Theorem 40 (Section 6, `ℓ(y)^c` clock vs `2^{ℓ(y)^c}` clock):**
   Since a length-ODE updates only at the `bitLen T - 1` powers of two below `T`, evaluating at `T = ℓ(y)^c` permits only `O(log ℓ(y))` state updates and cannot compute `y ↦ (y 0 % 2 : ℤ)` (`Papers.lipics_mfcs_2019_23.not_fptime_iff_normalLinearLengthODE_literal`). Evaluating instead at `2^{ℓ(y)^c}` yields `ℓ(y)^c` updates and gives the exact `FPTIME` characterization (`Papers.lipics_mfcs_2019_23.fptime_iff_normalLinearLengthODE_exp`).

6. **Theorem 43 (Section 7, existential parameter `w` and `FNP` / `NP`):**
   An unconstrained existential bounded function `w : ℕ^{p+1} → ℕ` (even with `g : ℕ^{p+1} → ℕ^k` and `w` both `{0, 1}`-valued and nonnegative at the literal clock `2^{ℓ(y)^c}`) in `∀ y, f(y) = g(2^{ℓ(y)^c}, y)` makes the right-hand side capable of representing arbitrary Boolean predicates, including the uncomputable halting predicate (`Papers.lipics_mfcs_2019_23.not_fnp_iff_normalLinearLengthODEWithParam_literal`), rather than capturing polynomial-time checkable witnesses (`FNP`). Defining the jump-trace witness relation `Papers.lipics_mfcs_2019_23.odeTraceRel` yields soundness in `FNP` (`Papers.lipics_mfcs_2019_23.odeTraceRel_mem_FNP`), completeness via search reduction (`Papers.lipics_mfcs_2019_23.exists_odeTraceRel_of_mem_FNP`), and the `NP` characterization via existential bounded parameter (`Papers.lipics_mfcs_2019_23.mem_np_iff_normalLinearLengthODEWithParam`).

### Domain and Clock Conventions

- **Nonnegative inputs with signed outputs (`InDL`, `ScalarLiClass`, `LiClass`, `OdeClass`):** Following Remark 34 and Definitions 15, 17, and 35 of the source paper, functions in these classes take nonnegative inputs `(Fin p → ℕ)` and return signed integer outputs `(Fin k → ℤ)`, with composition guarded by nonnegativity (`∀ j y, 0 ≤ g j y` in `Papers.lipics_mfcs_2019_23.InDL.comp`, and `Fin p → ℕ` codomain on inner arguments in `OdeClass.comp`) to model partial composition when defined. Likewise, `Papers.lipics_mfcs_2019_23.OdeClass.ode` guards the ODE trajectory by nonnegativity (`∀ x y' i, 0 ≤ f x y' i`), so `(acc i).toNat` is an exact `ℕ`-valued state coercion with no negative clamping. In `ScalarLiClass` and `LiClass` (Theorem 18), `addFn` and `subFn` reflect Section 3's convention that `+` and `-` operate on `ℤ`-valued functions.
- **Exponential clock base (`+ 2`):** In Theorems 40 and 43 (`Papers.lipics_mfcs_2019_23.fptime_iff_normalLinearLengthODE_exp`, `Papers.lipics_mfcs_2019_23.odeTraceRel`, `Papers.lipics_mfcs_2019_23.mem_np_iff_normalLinearLengthODEWithParam`), the polynomial exponent is written `(∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c` so the base is at least `2` even when `p = 0` or `y = 0` (where `∑ j, bitLen (y j : ℤ) ≤ 1` would otherwise keep `1 ^ c = 1` constant in `c`).
- **Binary suffix (`Example 37`):** `Papers.lipics_mfcs_2019_23.inDL_suffix` proves `v 0 % 2 ^ v 1` lies in `NatInDL`; the `ℓ(y)`-bit suffix `x % 2 ^ bitLen (y : ℤ)` from Example 14 follows immediately by composing with `Papers.lipics_mfcs_2019_23.inDL_natLen`.
