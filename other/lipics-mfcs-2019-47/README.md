# P-Optimal Proof Systems for Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2019.47`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Titus Dose's MFCS 2019 oracle separation proving **Theorem 6** and all
supporting definitions, propositions, corollaries, lemmas, and claims under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, or
extra axioms.

## Source & Attribution

- **Title**: *P-Optimal Proof Systems for Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle*
- **Author(s)**: Titus Dose
- **Copyright**: Copyright © Titus Dose (retained under CC BY 3.0).
- **Source**: `lipics-mfcs-2019-47`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47; LIPIcs MFCS 2019
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All public declarations live in `namespace Papers.lipics_mfcs_2019_47`, exported by
`Papers/lipics-mfcs-2019-47.lean`, built directly on the relativized complexity classes
`Cslib.Complexity.ComputableInPolyTimeWithOracle`, `Cslib.Complexity.NPWithOracle`, and
`Cslib.Complexity.UPWithOracle`.

| Paper item (`paper.md`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`paper.md:73–82`): standard enumerations `(M_i)`, `(F_i)` and `K^D` | `evalF`, `queriesF`, `MAccepts`, `MLang`, `acceptCountM`, `exists_index_evalF`, `exists_index_M_of_verifier`, `K_lang`, `K_lang_mem_NPWithOracle`, `K_lang_npCompleteWithOracle` | `StandardEnumeration.lean` |
| Definition 2 (`paper.md:87`): relativized Cook–Reckhow proof systems, `(P^O-)`simulation, `(P^O-)`optimality | `ProofSystemWithOracle`, `ProofSystemWithOracle.Simulates`, `ProofSystemWithOracle.PSimulates`, `ProofSystemWithOracle.IsOptimal`, `ProofSystemWithOracle.IsPOptimal`, `HasOptimalProofSystemWithOracle`, `HasPOptimalProofSystemWithOracle` | `RelativizedProofSystem.lean` |
| Proposition 3 (`paper.md:91`): closure of `(P^O-)`optimal proof systems under `≤_m^{p,O}` | `proposition3_pOptimal`, `proposition3_optimal` | `RelativizedProofSystem.lean` |
| Corollary 4 (`paper.md:92`): `NP^O`-complete set with `(P^O-)`optimal proof system implies all nonempty `NP^O` sets have one | `corollary4_pOptimal`, `corollary4_optimal` | `RelativizedProofSystem.lean` |
| Lemma 5 (`paper.md:102`): oracle-locality of `K^O` | `lemma5_mem_K_iff_of_agree_lt`, `lemma5_mem_K_iff_partial` | `StandardEnumeration.lean` |
| Theorem 6 (`paper.md:103–108`) + immediate corollaries (`DisjNP^O`, `NP^O ∩ coNP^O`) | `oracleO`, `theorem6`, `theorem6_with_corollaries`, `theorem6_no_disjNP_hard`, `theorem6_no_disjNP_complete`, `theorem6_no_NPInterCoNP_complete`, `theorem6_K_has_pOptimal`, `theorem6_all_NP_have_pOptimal`, `theorem6_no_UP_complete` | `MainTheorem.lean` |
| Claim 7 (`paper.md:128–130`): codeword injectivity, length bounds, odd prime-power avoidance, and `F_i^w(x)` locality | `codeword`, `claim7_codeword_inj`, `claim7_codeword_bounds`, `claim7_codeword_ne_prime_pow`, `dyad_query_lt_codeword`, `dyad_target_lt_codeword` | `StandardEnumeration.lean` |
| Claim 8 (`paper.md:160`): monotonicity of validity under table restriction | `IsValid.of_reqExtends` | `OracleValidity.lean` |
| Claim 9 (`paper.md:161`): sandwich property `u ⊑ v ⊑ w` for `t`-validity | `IsValid.of_between` | `OracleValidity.lean` |
| Claim 10 (`paper.md:178–187`): Claim 10.1 (`K`-soundness of positive `F_i` requirements) and Claim 10.2(a)–(f) (1-bit and multi-bit valid extensions) | `StagePrefix.soundPosF` (`StageHistory.lean`); `oneBitExt_a`–`oneBitExt_f`, `exists_oneBitExt`, `exists_valid_ext_of_len` (`OracleValidity.lean`) | `StageHistory.lean`, `OracleValidity.lean` |
| Claim 11 (`paper.md:206–218`): structure of `u_z ∩ Σ^{>n}` and `u_z ∩ Σ^{p'^κ} = {1^{p'^κ}}` | `claim11_1`, `claim11_2` | `QueryClosure.lean` |
| Claim 12 (`paper.md:232–246`): `ℓ(Q(U_z)) ≤ 2 ℓ(U_z) ≤ 2 γ(n)` and `|q| ≤ γ(n)` | `claim12_general` | `QueryClosure.lean` |
| Claim 13 (`paper.md:248–253`): conflicting `F`-closed query sets conflict at length `n` | `claim13_conflict_at_n` | `QueryClosure.lean` |
| Claim 14 (`paper.md:255–272`): counterexample to literal `t' = t_s \ {(i, j)}` statement and repaired extension lemma on `(t_s, Q_orig)` and `(t_{s'-1}, Q_full)` | `claim14_literal_counterexample` (`Claim14Counterexample.lean`), `claim14_extend` (`QueryClosure.lean`) | `Claim14Counterexample.lean`, `QueryClosure.lean` |
| Claim 15 (`paper.md:273–291`) and Hartmanis–Hemachandra double counting (`paper.md:293–308`) | `base_ne_of_queryClosureOrig_ne`, `double_count_contradiction`, `StagePrefix.step_triple_exists` | `DiagonalizationStep.lean` |
| Non-vacuity witnesses on `oracleO` | `theorem6_nonvacuity` | `Claim14Counterexample.lean` |

## Module Architecture

- `Papers/lipics-mfcs-2019-47/RelativizedProofSystem.lean` — Definition 2, Proposition 3, Corollary 4, `coNPWithOracle`, `DisjNPWithOracle`, and pair reducibilities.
- `Papers/lipics-mfcs-2019-47/Encoding.lean` — Dyadic bijection `dyad`/`dyadInv`, `wordsOfLength`/`oddWordsOfLength`/`evenWordsOfLength`, exact-length tuple encoding `tupleEncode`/`tupleDecode`, `cappedPow`, `isPrimePow`, and primes `ℙ₁`/`ℙ₃`.
- `Papers/lipics-mfcs-2019-47/UniversalOracleMachine.lean` — Explicit clocked universal multi-tape oracle Turing machine `BitOracleDesc`, `oRunOutput`, `oRunQueries`, and compiler `ofMultiTapePTM`.
- `Papers/lipics-mfcs-2019-47/StandardEnumeration.lean` — Definition 1 standard enumerations `evalF`/`queriesF` and `MAccepts`/`MLang`/`acceptCountM`, `K_lang`, partial oracles, Lemma 5, and Claim 7.
- `Papers/lipics-mfcs-2019-47/OracleValidity.lean` — Test languages `langA`, `langB`, `langC`, partial-oracle definiteness, `ReqTable`, `IsValid` (V1–V7), Claims 8, 9, and 10.2.
- `Papers/lipics-mfcs-2019-47/StageHistory.lean` — Task enumeration `taskEnum`/`taskIdx`, stage history `StagePrefix`, Claim 10.1 (`StagePrefix.soundPosF`), and feasibility of `f` and `pair` stages.
- `Papers/lipics-mfcs-2019-47/QueryClosure.lean` — Runtime bound `gamma`, lex-minimal extensions, `extendLevel`, Claim 11, query closures `stepOrig`/`stepFull`, Claim 12, Claim 13, and repaired Claim 14 (`claim14_extend`).
- `Papers/lipics-mfcs-2019-47/DiagonalizationStep.lean` — Claim 15, minimal-`κ` separation for `i = j`, Hartmanis–Hemachandra double counting, and triple-stage feasibility `StagePrefix.step_triple_exists`.
- `Papers/lipics-mfcs-2019-47/MainTheorem.lean` — Coherent sequence `(tStage s, wStage s)`, limit oracle `oracleO`, and full proof of Theorem 6 and its corollaries.
- `Papers/lipics-mfcs-2019-47/Claim14Counterexample.lean` — Compiling counterexample to literal Claim 14 (`claim14_literal_counterexample`) and non-vacuity witnesses (`theorem6_nonvacuity`).

## Formalization Notes

### 1. Literal Claim 14 and Its Repair (`paper.md:255–272`)

In the proof of Theorem 6, Claim 14 (`paper.md`, lines 255–272)
sets `t' = t_s \ {(i, j)}` and applies Claim 10.1 / 10.2(e) to `t'`-valid extensions of
`v = u ∪ {z, z'}` (which contains two words of length `p^k`, where `t_s(i, j) = -p`). However,
`t'` still retains positive requirements `t_s(i') > 0` that were introduced at stages
`s₂ = taskIdx (.f i')` *after* `s' = taskIdx (.pair i j)`. Such a transducer `F_{i'}` can exploit
the `V3` invariant `|Σ^{p^k} ∩ w| ≤ 1` enforced by `t_{s₂}(i, j) = -p` so that every `t_{s₂}`-valid
oracle forces `F_{i'}^w(x) ∈ K^w`, causing stage `s₂` to assign `t_s(i') > 0`; yet on the `t'`-valid
oracle `v = u ∪ {z, z'}` (where `V3` for `p` has been dropped), `V5` for `i'` forces a codeword
`c(i', ⟨z, z'⟩, y)` into every `t'`-valid extension `v' ⊒ v` while `y ∉ K^{v'}`, violating `V1`.

- **Compiling counterexample**: `Papers.lipics_mfcs_2019_47.claim14_literal_counterexample`
  constructs an explicit triple stage `s = taskIdx (.triple i j r)` (`i ≠ j`), prime `p ∈ ℙ₃`,
  length `n = p^k`, `t_s`-valid `u`, odd `z` and even `z'`, lex-minimal `u_z, u_{z'}`, and
  `t'`-valid `v = extendLevel u n {z, z'}` with empty (hence non-conflicting) `Q_orig(U_z)` and
  `Q_orig(U_{z'})` for which **no** `t'`-valid extension `v' ⊒ v` of length `2^(γ(n) + 1) - 1`
  exists, proved strictly under standard Lean axioms.
- **Repair (preserving Theorem 6 in full)**: In Claim 15 (`paper.md:283–291`), the constructed
  extension `v'` is only ever needed to be `t_{s'-1}`-valid (where `s' = taskIdx (.pair i j) < s`
  is the earlier stage at which `(i, j)` was processed), and `t_{s'-1}` contains no positive
  requirement introduced after `s'` and genuinely satisfies Claim 10.1 (`SoundPosF t_{s'-1} w_{s'-1}`).
  Two companion adjustments make the argument completely airtight:
  1. Include the `≥ n`-length queries of `F_r^{u_z}(0^n)` alongside those of the accepting path of
     `M_i^{u_z}(F_r^{u_z}(0^n))` in `U_z`, so agreeing on `Q(U_z)` preserves `F_r(0^n)` as well.
  2. Close `Q_full(U_z)` under both `F_{i'}` queries and an accepting `K`-computation path of `y'`
     whenever a codeword `c(i', x', y') ∈ Q_full(U_z) ∩ u_z` (still obeying the halving bound
     `2 · ℓ(Q_{m+1}) ≤ ℓ(Q_m)` by `claim7_codeword_bounds`, since `(|x'|^{i'} + i') + |y'| < |c(i', x', y')| / 2`),
     ensuring that any `u_z`-codeword with `i' ∈ dom(t_s) \ dom(t_{s'-1})` preserves `y' ∈ K^w`
     and thus `V1` when copied into `v'`.

  This repair is formalized in `QueryClosure.lean` (`claim12_general`, `claim14_extend`) and
  `DiagonalizationStep.lean` (`StagePrefix.step_triple_exists`), yielding an unconditional proof
  of Theorem 6 under standard Lean axioms.

### 2. Nonempty-Language Convention for Total Cook–Reckhow Proof Systems

Under Definition 2 (`paper.md:87`), a proof system for `L` is a total function `f ∈ FP^O` with
`ran(f) = L`. Since `List Bool` is nonempty, any set admitting a total proof system is necessarily
nonempty (`ProofSystemWithOracle.nonempty`). Accordingly, `proposition3_pOptimal`,
`proposition3_optimal`, `corollary4_pOptimal`, `corollary4_optimal`, `theorem6_all_NP_have_pOptimal`,
and `theorem6` explicitly include the standard hypothesis `L.Nonempty` (following the paper's
implicit `L ≠ ∅` convention for total Cook–Reckhow proof systems).
