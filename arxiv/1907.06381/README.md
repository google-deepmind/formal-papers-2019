# Lean 4 Formalization of *A Survey on Zero Knowledge Range Proofs and Applications* (`arXiv:1907.06381`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the cryptographic definitions, algebraic constructions, and all 26 protocol
algorithms of Eduardo Morais, Tommy Koens, Cees van Wijk, and Aleksei Koren, *"A Survey on Zero
Knowledge Range Proofs and Applications"* (`arXiv:1907.06381`), in Lean 4 (`v4.36.0`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Survey on Zero Knowledge Range Proofs and Applications*
- **Author(s)**: Eduardo Morais, Tommy Koens, Cees van Wijk, Aleksei Koren
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1907.06381 (`arXiv:1907.06381v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All formalizable cryptographic definitions (Definitions 1–5), algebraic equations (Equations 1–6),
and algorithms (Algorithms 1–26) from Sections 3 and 4 of `main.tex`
(plus the concrete parameter validity check from Section 5, `main.tex:946`) are proved
unconditionally under standard Lean axioms. Sections 1, 2, 5, 6, and 7 contain motivational prose,
software implementation timings (Table 1), and empirical benchmark plots (Figures 1–3), which carry
no theorem statements beyond the verified CCS08 interval check.

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_1907_06381.Fundamentals` | Section 3 (`main.tex:197-297`) | Definitions 1–5: Strong RSA (with PPT reduction to RSA), Discrete Logarithm, `q`-SDH, prime-order bilinear pairings, Commitment schemes, Pedersen & Fujisaki–Okamoto commitments, NIZK & Fiat–Shamir |
| `Papers.arxiv_1907_06381.SquareDecomposition` | Section 4.1 (`main.tex:316-489`) | Boudot's square-decomposition ZKRP (Algorithms 1–10: `PK_SS`, `PK_S`, `PK_LI`, `PK_WT`, `PK_SD`), completeness, soundness, zero-tolerance scaling reduction, Lagrange four-squares recall |
| `Papers.arxiv_1907_06381.SignatureRangeProof` | Section 4.2 (`main.tex:491-608`) | Boneh–Boyen signatures, Camenisch–Chaabouni–shelat `ZKSM` & base-`u` `ZKRP` (Algorithms 11–16), completeness, special soundness, perfect special HVZK, Fiat–Shamir ROM completeness, arbitrary-interval `[a, b)` reduction |
| `Papers.arxiv_1907_06381.BulletproofsIPA` | Sections 4.3.1–4.3.2 & 4.3.4 (`main.tex:610-794, 911-940`) | Vector/polynomial inner products (Eq. 1), `secp256k1` `MapToGroup` & setup (Algorithms 17–20), inner-product argument (Algorithms 21–24) completeness, multi-round 4-fork extraction soundness, multi-exponentiation equivalence |
| `Papers.arxiv_1907_06381.BulletproofsRangeProof` | Section 4.3.3 (`main.tex:795-910`) | Bit-decomposition encoding (Eqs. 2–4), polynomial-identity converse soundness, blinded polynomials (Eqs. 5–6), end-to-end Bulletproofs `Prove_RP` / `Verify_RP` completeness (Algorithms 25–26) |

## Source-to-Lean Correspondence

### Section 3: Fundamentals (`main.tex:197-297`)

- **Definition 1 (Strong RSA assumption, `main.tex:215-217`) & RSA implication (`main.tex:213`)**:
  `StrongRSAAssumption`, `strongRSAGame`, `rsaUnitGUOSetup`, `rsaToStrongRSA`,
  `isPPT_rsaToStrongRSA`, `succProbability_rsaUnitInversionGame_le_strongRSA`,
  `strongRSA_implies_rsaUnitOneWay`, `strongRSA_implies_rsaOneWay`.
- **Definition 2 (Discrete Logarithm assumption, `main.tex:219-221`)**:
  `DiscreteLogAssumption`, `discreteLogGame`.
- **Definition 3 (`q`-SDH assumption, `main.tex:223-226`) & Section 3.4 (Bilinear Pairings, `main.tex:294-296`)**:
  `BilinearPairing`, `SymmetricPairing`, `SymmetricPairing.zmodMul`, `qSDHTuple`,
  `IsQSDHSolution`, `isQSDHSolution_iff_pairing`, `qSDHGame`, `QSDHAssumption`,
  `fundamentals_nonvacuity_qsdh`.
- **Definition 4 (Commitment scheme, `main.tex:235-250`), Pedersen (`main.tex:252-260`), & Fujisaki–Okamoto (`main.tex:262`)**:
  `CommitmentScheme`, `CommitmentPerfectlyHiding`, `CommitmentStatisticallyHiding`,
  `CommitmentPerfectlyBinding`, `pedersenCommit`, `pedersenCommit_homomorphic`,
  `pedersen_perfectlyHiding`, `pedersen_binding_le_dl`, `pedersen_equivocate_of_known_dl`,
  `IsSafePrime`, `foCommit`, `foCommit_add`, `foCommit_sub`, `foCommit_zpow`.
- **Definition 5 (NIZK scheme & Fiat–Shamir, `main.tex:270-292`)**:
  `NIZKScheme`, `NIZKScheme.Complete`, `NIZKScheme.SoundWithBound`,
  `NIZKScheme.PerfectZeroKnowledge`, `NIZKScheme.StatisticalZeroKnowledge`, `SigmaProtocol`,
  `fiatShamirNIZKProve`, `fiatShamirNIZKVerify`, `fiatShamirNIZK_complete_recall`.

### Section 4.1: Square Decomposition Construction (`main.tex:316-489`)

- **Lagrange four-squares mention (`main.tex:306`)**: `lagrange_four_squares`.
- **Algorithms 1–2 (`pssalg`, `vssalg`, `main.tex:323-350`)**:
  `proveSS`, `verifySS`, `verifySS_proveSS`, `ss_fork_relation`.
- **Algorithms 3–4 (`psalg`, `vsalg`, `main.tex:354-376`)**:
  `square_commitment_reparam`, `proveSquare`, `verifySquare`, `verifySquare_proveSquare`.
- **Algorithms 5–6 (`plialg`, `vlialg`, `main.tex:380-407`)**:
  `proveLI`, `verifyLI`, `verifyLI_proveLI`, `li_good_omega_count`,
  `li_extracted_secret_in_larger_interval`.
- **Algorithms 7–8 (`pnlialg`, `vnlialg`, `main.tex:410-458`)**:
  `sqrt_rem_le_two_mul_sqrt`, `wt_commitment_split`, `proveWT`, `verifyWT`,
  `verifyWT_proveWT`, `wt_range_of_components`.
- **Algorithms 9–10 (`psdalg`, `vsdalg`, `main.tex:460-488`)**:
  `sdScaleExponent`, `proveSD`, `verifySD`, `verifySD_proveSD`,
  `sdScaleExponent_satisfies_bound`, `sdRawExponent_satisfies_bound`,
  `sd_exact_range_of_real_tolerance`, `sd_exact_range_of_tolerance`, `sd_nonvacuity_zmod35`.

### Section 4.2: Signature-Based Construction (`main.tex:491-608`)

- **Boneh–Boyen signatures (`main.tex:496-498`)**:
  `bbSign`, `bbVerify`, `bbVerify_bbSign`, `bbVerify_eq_true_iff_qsdh`,
  `bbVerify_eq_true_iff_eq_bbSign`, `bbVerify_false_of_add_eq_zero`.
- **Algorithms 11–13 (`ssmalg`, `psmalg`, `vsmalg`, `main.tex:500-543`)**:
  `setupZKSM`, `ZKSMRel`, `zksmRel_of_bbSign`, `zksm_extract_signature_or_key`, `zksmSigma`,
  `zksmSigma_complete`, `zksmSigma_specialSoundness`, `zksmSigma_specialHVZK`,
  `zksm_fiatShamir_complete`, `proveZKSM`, `verifyZKSM`, `verifyZKSM_proveZKSM`.
- **Algorithms 14–16 (`srpsmalg`, `prpsmalg`, `vrpsmalg`, `main.tex:546-605`)**:
  `baseUDigit`, `baseUVal`, `baseUVal_baseUDigit`, `baseUVal_lt_pow`, `setupZKRP`, `ZKRPRel`,
  `zkrpRel_of_lt_pow`, `zkrpSigma`, `zkrpSigma_complete`, `zkrpSigma_specialSoundness`,
  `zkrpSigma_specialHVZK`, `zkrp_fiatShamir_complete`, `proveZKRP`, `verifyZKRP`,
  `verifyZKRP_proveZKRP`, `zkrp_nonvacuity_zmod11`.
- **Arbitrary range `[a, b)` reduction (`main.tex:607`) & Section 5 check (`main.tex:946`)**:
  `mem_Ico_iff_shifted_mem_Ico`, `not_shifted_at_left_of_width_gt`,
  `not_exists_shifted_of_width_ge_two_mul`, `shifted_pedersen_openings`,
  `section5_ccs08_interval_valid`.

### Section 4.3: Bulletproofs Construction (`main.tex:610-940`)

- **Vector & polynomial inner products (`main.tex:615-635`, Eq. 1 `ipdef`)**:
  `halfLeft`, `halfRight`, `powersVec`, `onesVec`, `hadamard`, `innerProd`, `multiExp`,
  `VecPoly`, `vecPolyInnerProd`, `eval_vecPolyInnerProd`.
- **Algorithms 17–20 (`setupalg`, `compgenalg`, `setupipalg`, `setuprpalg`, `main.tex:637-711`)**:
  `secp256k1Curve`, `secp256k1Curve_nonsingular`, `mapToGroup`, `mapToGroup_mem_curve`,
  `computeGenerators`, `setupIP`, `setupRP`.
- **Algorithms 21–24 (`calg`, `bp1alg`, `bp2alg`, `vbp2alg`, `main.tex:713-794`)**:
  `commitIP`, `commitIPWithU`, `ipaStep_invariant`, `computeIPAProof`, `proveIP`,
  `verifyIPACore`, `verifyIP`, `verifyIPACore_computeIPAProof`, `verifyIP_proveIP`,
  `ipa_tree_extraction`, `ipa_nonvacuity_zmod17`.
- **Section 4.3.4 Multi-exponentiation (`main.tex:916-935`)**:
  `bpBitSign`, `multiExpScalars`, `foldGeneratorsG_eq_multiExp`, `foldGeneratorsH_eq_multiExp`,
  `foldCommitmentP_eq`, `verifyIPMultiExp`, `verifyIPACore_eq_verifyIPMultiExp`.
- **Section 4.3.3 Range Proof Argument (Eqs. 2–6, Algorithms 25–26, `main.tex:795-909`)**:
  `bitVec`, `bitComplement`, `hadamard_bitVec_complement`, `innerProd_bitVec_powersTwo`,
  `bpDelta`, `range_innerProd_eq`, `bit_conditions_of_range_innerProd`, `bpPolyL`, `bpPolyR`,
  `bpT0`, `bpT1`, `bpT2`, `bpPolyT_eval_eq`, `scaledH`, `multiExp_scaledH_hadamard`, `proveRP`,
  `verifyRP`, `verifyRP_out1_proveRP`, `verifyRP_out2_proveRP`, `verifyRP_proveRP`,
  `rp_nonvacuity_zmod17`.

## Upstream Library Reuse

- **`Cslib`**: `Cslib.Crypto.Protocols.Commitment.Scheme`,
  `Cslib.Crypto.Protocols.Commitment.Scheme.{PerfectlyHiding,StatisticallyHiding,PerfectlyBinding}`,
  `Cslib.Crypto.Negligible`, `Cslib.Probability.PMF.StatisticallyClose`.
- **`CslibFrontier`**: `Cslib.Crypto.StrongRSA`, `Cslib.Crypto.GUOParams`,
  `Cslib.Crypto.strongRSAGame`, `Cslib.Crypto.not_strongRSA_of_knownOrder`,
  `Cslib.Crypto.RSAOneWay`, `Cslib.Crypto.RSAUnitOneWay`, `Cslib.Crypto.RSAUnitOneWay.rsaOneWay`,
  `Cslib.Crypto.PrimeOrderGroupFamily`, `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit_add`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersen_perfectlyHidingAt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_pedersen_bindingExperiment_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol`, `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKProve`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKVerify`,
  `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZK_complete`.
- **`Mathlib`**: `WeierstrassCurve`, `WeierstrassCurve.Affine.Equation`,
  `WeierstrassCurve.Affine.Nonsingular`, `Nat.sum_four_squares`, `Polynomial`, `ZMod`,
  `LinearMap.mul`.

## Formalization Notes

During formalization of `main.tex` (`arXiv:1907.06381`), several
printed typographical discrepancies in the survey's formulas and pseudocode were identified and
repaired to match the underlying cryptographic constructions (Boudot 2001, CCS08, Bulletproofs).
Each discrepancy is accompanied by a compiling Lean counterexample theorem under standard Lean
axioms:

1. **Swapped randomness arguments in Algorithm 3 (`psalg`, `main.tex:363`)**: Algorithm 3 sets
   `E = g^{x^2} h^{r₁} = F^x h^{r₃}` and `F = g^x h^{r₂}`, but invokes `Prove_SS(x, r₂, r₃, E, F)`
   with `r₂` and `r₃` transposed. `proveSquare` aligns `(r₃, r₂)` with `(E, F)`;
   `Papers.arxiv_1907_06381.proveSquareLiteralSwapped_fails` witnesses that the literal order
   fails `Verify_S` in `(ZMod 35)ˣ`.
2. **Response `D₂` typo in Algorithm 5 (`plialg`, `main.tex:393`)**: Algorithm 5 prints
   `D₂ = η + x c` instead of `D₂ = η + r c`. `proveLI` uses `η + r c`;
   `Papers.arxiv_1907_06381.proveLILiteralXC_fails` witnesses that `η + x c` fails `Verify_LI`
   in `(ZMod 35)ˣ`. (Also noted: `main.tex:262` prints `[2^{-s} n + 1, 2^s n - 1]` for the
   symmetric interval `[-2^s n + 1, 2^s n - 1]` used in `main.tex:360, 429`, and `main.tex:378`
   prints completeness probability `1 - 2^ℓ` instead of `1 - 2^{-ℓ}`, proved in
   `li_good_omega_count`.)
3. **Inclusive upper index in base-`u` sum (`main.tex:548`)**: The display equation prints
   `∑_{0 ≤ j ≤ ℓ} δ_j u^j`, which ranges up to `u^{ℓ+1} - 1` rather than `[0, u^ℓ)`, whereas
   Algorithms 15–16 correctly index `j ∈ Z_ℓ = {0, ..., ℓ - 1}`.
   `Papers.arxiv_1907_06381.baseU_inclusive_bound_exceeds` witnesses this off-by-one boundary.
4. **Missing generator base `g` in Algorithm 16 (`vrpsmalg`, `main.tex:603`)**: Line 603 prints
   `D ?= C^c h^{z_γ} ∏_j (u^j z_{δ_j})` instead of `∏_j g^{u^j z_{δ_j}} = g^{∑_j u^j z_{δ_j}}`
   (and Algorithm 15 lines 581/588 aggregate `m = ∑_j m_j` while omitting `[V_j], [a_j], D` from
   the return tuple). `verifyZKRP` uses the group exponentiation `(∑_j u^j z_{δ_j}) • g`;
   `Papers.arxiv_1907_06381.verifyZKRP_literal_prod_fails` witnesses that a scalar product
   exponent fails verification. In addition, the arbitrary-range reduction (`main.tex:607`)
   implicitly requires `b - a ≤ u^ℓ` (`mem_Ico_iff_shifted_mem_Ico`,
   `not_shifted_at_left_of_width_gt`, `not_exists_shifted_of_width_ge_two_mul`).
5. **Triangular sum bound in Equation (1) (`ipdef`, `main.tex:633`)**: Equation (1) prints
   `∑_{i=0}^d ∑_{j=0}^i ⟨l_i, r_j⟩ X^{i+j}` instead of `∑_{j=0}^d`, dropping terms with `j > i`.
   `vecPolyInnerProd` uses the full square sum;
   `Papers.arxiv_1907_06381.ipdef_literal_triangular_ne` witnesses the mismatch at `d = 1`.
6. **Folded generator `h'` typo in Algorithms 23–24 (`bp2alg`, `vbp2alg`, `main.tex:764, 784`)**:
   Both algorithms print `h' = g_{[:n']}^x g_{[n':]}^{x⁻¹}` using `g` in place of `h` (and
   Algorithm 23 repeats Algorithm 22's `P' = u^{xc} P` lines 751–752 inside the recursive loop).
   `ipaFoldH` uses `h`; `Papers.arxiv_1907_06381.ipaStep_literal_gg_fails` witnesses that using
   `g` breaks the IPA folding invariant.
7. **Complement convention in Section 4.3.3 prose (`main.tex:804, 813`)**: The prose describes
   `a_R` as the mod-2 bit flip (`0 ↦ 1, 1 ↦ 0`), whereas Equation (4) (`main.tex:826`) and
   Algorithm 25 (`main.tex:863`) require `a_R = a_L - 1^n ∈ (ZMod p)^n` (`0 ↦ -1, 1 ↦ 0`).
   `Papers.arxiv_1907_06381.compl2_bitflip_fails_eq1` witnesses that `a_R = 1 - a_L` violates
   Equation (4).
8. **Omitted `z^2 · 2^n` term in Equation (5) (`eqt1`, `main.tex:847`)**: Equation (5) prints
   `t₁ = ⟨a_L - z·1^n, y^n ∘ s_R⟩ + ⟨s_L, y^n ∘ (a_R + z·1^n)⟩`, omitting `+ z^2 · 2^n` in the
   second inner product. `bpT1` includes `+ z^2 · 2^n`;
   `Papers.arxiv_1907_06381.eqt1_literal_missing_z2_fails` witnesses the resulting mismatch with
   `⟨l(x), r(x)⟩`.
9. **Unscaled generators `h⃗` in Algorithm 25 (`prpalg`, `main.tex:880-881`)**: Algorithm 25 passes
   unscaled `params_IP` (with `h⃗`) to `Commit_IP` and `Prove_IP`, whereas Algorithm 26
   (`main.tex:896-898`) checks `P_l = P · h^μ = P_r` against the rescaled generators
   `h'_i = h_i^{y^{-i}}`. `proveRP` passes the rescaled `h⃗'`;
   `Papers.arxiv_1907_06381.verifyRP_literal_unscaled_H_fails` witnesses that unscaled `h⃗` fails
   `out₁`.
