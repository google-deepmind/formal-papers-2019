# Formalization of `arXiv:1906.08139`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations and cryptographic handshake
protocol from *Secure Handshake Mechanism for Autonomous Flying Agents Using Robust Cryptosystem*
(`arXiv:1906.08139`, DOI `10.1109/CSITSS.2017.8447729`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Secure Handshake Mechanism for Autonomous Flying Agents Using Robust Cryptosystem*
- **Author(s)**: Chandra Kanth Nagesh, K N Hemanth Rao, Anjan K Koundinya
- **Copyright**: Copyright © 2019 Chandra Kanth Nagesh, K N Hemanth Rao, Anjan K Koundinya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1906.08139 (`arXiv:1906.08139v1`); DOI: https://doi.org/10.1109/CSITSS.2017.8447729
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, theorems, examples, and protocol equations in
the source paper (`arXiv:1906.08139`):

- **Section 3.1 (Finite Field Cryptography, `arXiv:1906.08139`)**: existence and cardinality
  characterization of finite fields (`|K| = p ^ m`), the concrete examples `GF(11)`, `GF(2^8)`,
  and non-existence of a 12-element finite field, prime-field arithmetic in `ZMod p`, and
  Extended Euclidean modular inversion.
- **Section 3.2 (Homomorphic Encryption, `arXiv:1906.08139`)**: group homomorphisms (`MonoidHom`)
  and the multiplicative homomorphic structure of textbook RSA on `ZMod N` and `(ZMod N)ˣ`.
- **Section 4.2 (Digital Signature Handshake Protocol, `arXiv:1906.08139`)**: abstract and
  concrete RSA Encrypt-then-Sign protocol (`M₁ = D_A(E_B(M))`, verification `E_A(M₁) = E_B(M)`,
  decryption `D_B(E_A(M₁)) = M`), exact RSA modulus compatibility boundary `N_B ≤ N_A`,
  polynomial-time computability of the RSA handshake steps, positive one-way target-inversion and
  key-exchange security characterizations, and formal counterexamples delineating the limits of
  the unqualified authenticity claim in Section 4.2.

Non-mathematical sections of the source — Sections 1–2 (network-centric warfare motivation and
literature review), Sections 4.1–4.2 prose on IEEE 802.11s/OODA/stand-alone OS administration,
Section 5 (empirical Visual Studio timing and memory measurements in Table 1 and Figs. 6–7), and
Section 6 (experimental summary) — contain no mathematical theorems and are outside formal proof
scope.

## Module Structure

All declarations live under `namespace Papers.arxiv_1906_08139` and are re-exported by
[`Papers/arxiv_1906_08139.lean`](Papers/arxiv_1906_08139/):

- [`FiniteFields.lean`](Papers/arxiv_1906_08139/FiniteFields.lean) — Section 3.1 Galois field existence, concrete examples,
  prime-field arithmetic, and Extended Euclidean modular inverse.
- [`Homomorphic.lean`](Papers/arxiv_1906_08139/Homomorphic.lean) — Section 3.2 group homomorphisms and multiplicative
  homomorphic isomorphisms for textbook RSA.
- [`Handshake.lean`](Papers/arxiv_1906_08139/Handshake.lean) — Section 4.2 abstract and RSA Encrypt-then-Sign protocol
  correctness, modulus-mismatch sharpness, polynomial-time computability, and RSA key-exchange
  link.
- [`SecurityAnalysis.lean`](Papers/arxiv_1906_08139/SecurityAnalysis.lean) — positive random-target inversion security,
  compiling counterexamples to unqualified authenticity (Section 4.2), and concrete
  non-degenerate RSA witnesses.

## Main Results

| Source reference (`arXiv:1906.08139`) | Lean declaration (`Papers.arxiv_1906_08139.*`) | Summary |
| :--- | :--- | :--- |
| §3.1 Theorem (Finite field order) | `finiteField_card_prime_pow`, `exists_finiteField_iff_isPrimePow`, `exists_finiteField_iff_exists_prime_pow` | Finite field exists of order `n` iff `n = p ^ m` (`p` prime, `m > 0`) |
| §3.1 Examples (`GF(11)`, `GF(2^8)`, order `12`) | `exists_finiteField_eleven`, `exists_finiteField_256`, `not_exists_finiteField_twelve` | `GF(11)` and `GF(2^8)` exist; no field of order `12` exists |
| §3.1 Prime field `G(p)` arithmetic | `primeField_card`, `primeField_val_lt`, `primeField_add_val`, `primeField_sub_val`, `primeField_mul_val`, `primeField_mul_inv` | Prime field `ZMod p` operations on `{0, ..., p - 1}` |
| §3.1 Extended Euclidean Algorithm | `extendedEuclid_mul_eq_one`, `primeField_inv_eq_gcdA`, `binaryGcd_modInv_spec`, `binaryGcd_modInv_eq_zmod_inv_val`, `binaryGcd_modInv_computableInPolyTime` | Modular inverse via Bézout coefficients and polytime `BinaryGcd.modInv` |
| §3.2 Homomorphic Encryption law | `groupHomOfMul`, `groupHom_map_mul`, `rsaPowHom`, `rsaMulEquiv`, `rsaUnitsMulEquiv`, `rsaEval_homomorphic`, `rsaInvert_rsaEval_homomorphic` | Group homomorphisms and multiplicative homomorphic RSA |
| §4.2 Digital Signature Protocol | `handshake_verify_eq`, `handshake_decrypt_eq`, `handshakeVerify_eq_iff`, `handshakeReceive_eq_iff`, `handshake_raw_correct`, `handshakeSend_homomorphic` | Abstract verification `E_A(D_A(E_B(M))) = E_B(M)` and decryption to `M` |
| §4.2 Concrete RSA Protocol | `rsaHandshake_verify_eq`, `rsaHandshake_decrypt_eq`, `rsaHandshake_fails_of_modulus_lt`, `computableInPolyTime_rsaHandshakeSend`, `computableInPolyTime_rsaHandshakeVerify`, `computableInPolyTime_rsaHandshakeReceive` | RSA handshake correctness for `N_B ≤ N_A`, failure for `N_A < N_B`, and polytime computability |
| §4.2 Authenticity claim (positive boundary) | `rsaHandshake_target_inversion_unique`, `rsaHandshake_oneWay_iff_rsaOneWay`, `rsaKeyExchange_handshake_confidentiality_iff_rsaOneWay` | Exact target uniqueness and one-wayness equivalence (`RSAOneWay`) |
| §4.2 Authenticity claim (counterexamples) | `rsaHandshake_zero_forgery`, `rsaHandshake_one_forgery`, `rsaHandshake_existential_forgery_of_lt`, `rsaSignature_existential_forgery_zero_queries`, `rsaHandshake_universal_blinding_forgery`, `rsaSignature_universal_forgery_one_query`, `rsaHandshake_multiplicative_forgery`, `rsaSignature_multiplicative_forgery_two_queries`, `handshake_surreptitious_forwarding`, `rsaHandshake_surreptitious_forwarding`, `handshake_mitm_unauthenticated_key_delivery` | Forgery, surreptitious forwarding, and MITM counterexamples without `D_A` |
| Concrete witnesses | `primeField_eleven_inv_witness`, `nonvacuity_rsa_handshake_witness`, `nonvacuity_modulus_mismatch_witness`, `nonvacuity_multiplicative_forgery_witness` | Non-degenerate finite-field and RSA instantiations (`N = 77, 143, 221`) |

## Upstream Declarations Reused

- **Mathlib**: `FiniteField.card'`, `FiniteField.isPrimePow_card`, `GaloisField`,
  `GaloisField.card`, `IsPrimePow`, `isPrimePow_nat_iff`, `ZMod`, `Nat.gcdA`,
  `Nat.gcd_eq_gcd_ab`, `MonoidHom`, `MulEquiv`, `Equiv`.
- **CslibFrontier**: `Turing.MultiTapeTM.BinaryGcd.modInv`,
  `Turing.MultiTapeTM.BinaryGcd.mul_modInv_modEq_one`,
  `Turing.MultiTapeTM.BinaryGcd.modInv_eq_zmod_inv_val`,
  `Turing.MultiTapeTM.ComputableInPolyTime.binary_modInv`, `Cslib.Crypto.RSADesc`,
  `Cslib.Crypto.RSAPublicKey`, `Cslib.Crypto.rsaEval`, `Cslib.Crypto.rsaInvert`,
  `Cslib.Crypto.rsa_pow_mul_modEq`, `Cslib.Crypto.rsaInvert_rsaEval`,
  `Cslib.Crypto.rsaEval_rsaInvert`, `Cslib.Crypto.rsaEval_rsaInvert_mod`,
  `Cslib.Crypto.computableInPolyTime_rsaEval`, `Cslib.Crypto.computableInPolyTime_rsaInvert`,
  `Cslib.Crypto.rsaEval_mul`, `Cslib.Crypto.rsaInvert_rsaEval_mul`, `Cslib.Crypto.rsaTrapdoor`,
  `Cslib.Crypto.oneWay_rsaTrapdoor_iff`, `Cslib.Crypto.rsaKeyExchange`,
  `Cslib.Crypto.rsaKeyExchange_correct`, `Cslib.Crypto.rsaKeyExchange_anonKESecure_iff_rsaOneWay`,
  `Cslib.Crypto.unhashedRSASignature`, `Cslib.Crypto.unhashedRSAExistentialForger`,
  `Cslib.Crypto.eval_eufCmaExperiment_unhashedRSAExistentialForger`,
  `Cslib.Crypto.unhashedRSAUniversalForger`, `Cslib.Crypto.rsaBlind`, `Cslib.Crypto.rsaUnblind`,
  `Cslib.Crypto.rsaEval_rsaUnblind`,
  `Cslib.Crypto.eval_eufCmaExperiment_unhashedRSAUniversalForger_sub_one`,
  `Cslib.Crypto.rsaMultiplicativeForger`,
  `Cslib.Crypto.eval_eufCmaExperiment_rsaMultiplicativeForger`.

## Formalization Notes

1. **Source transcription clarifications (Section 3.1 & Section 3.2, `arXiv:1906.08139`)**:
   - Section 3.1 (Prime Field arithmetic) prints `MULTIPLICATION: a b = e mod p^{-1}` alongside
     `a a^{-1} = 1 mod p`; the modulus in the prime field `G(p)` is `p`, formalized as `ZMod p`
     in `primeField_mul_val`.
   - Section 3.2 (Homomorphic Encryption) prints `(x * y) = x * y \forall x, y \in G and x \in H`,
     omitting the map symbol `f` from the standard group homomorphism law `f(x * y) = f(x) * f(y)`
     for `f : G → H`; this is formalized via `MonoidHom` in `groupHomOfMul` and `groupHom_map_mul`.

2. **RSA modulus-size compatibility (Section 4.2, `arXiv:1906.08139`)**:
   - In the concrete RSA instantiation of `M₁ = D_A(E_B(M))`, applying Alice's modulus `N_A` after
     Bob's encryption modulo `N_B` preserves `E_B(M)` for all `M < N_B` when `N_B ≤ N_A`
     (`rsaHandshake_verify_eq`, `rsaHandshake_decrypt_eq`).
   - When `N_A < N_B`, unblocked composition fails on at least one valid message `m < N_B`, as
     proved in `rsaHandshake_fails_of_modulus_lt` and witnessed concretely for `N_A = 77 < 143 = N_B`
     in `nonvacuity_modulus_mismatch_witness`.

3. **Authenticity boundaries for unhashed Encrypt-then-Sign (Section 4.2, `arXiv:1906.08139`)**:
   - Section 4.2 states: *"Now, it's impossible for Eve to act as Alice unless he somehow gets
     Alice's decryption key. Hence by using this Alice and Bob can authenticate each other."*
   - What holds mathematically is exact packet uniqueness (`handshakeVerify_eq_iff`,
     `rsaHandshake_target_inversion_unique`) and computational hardness of inverting Alice's RSA
     public map on an independent uniform target without signing queries
     (`rsaHandshake_oneWay_iff_rsaOneWay`, equivalent to `Cslib.Crypto.RSAOneWay`).
   - Without message hashing/padding, freshness nonces, authenticated key distribution, and
     explicit sender-identity binding inside the encrypted layer, the unqualified authenticity
     statement does not hold. This formalization proves compiling counterexamples under standard
     Lean axioms requiring no access to `D_A`:
     - fixed-point impersonation on `0` and `1` (`rsaHandshake_zero_forgery`,
       `rsaHandshake_one_forgery`);
     - zero-query existential forgery (`rsaHandshake_existential_forgery_of_lt`,
       `rsaSignature_existential_forgery_zero_queries`);
     - one-query universal blinding forgery (`rsaHandshake_universal_blinding_forgery`,
       `rsaSignature_universal_forgery_one_query`);
     - two-query multiplicative homomorphic forgery (`rsaHandshake_multiplicative_forgery`,
       `rsaSignature_multiplicative_forgery_two_queries`, witnessed by
       `nonvacuity_multiplicative_forgery_witness`);
     - Encrypt-then-Sign surreptitious forwarding (`handshake_surreptitious_forwarding`,
       `rsaHandshake_surreptitious_forwarding`, witnessed by `nonvacuity_rsa_handshake_witness`),
       which applies to any bijective cryptosystem; and
     - active man-in-the-middle interception when Bob's encryption key is fetched over an
       unauthenticated channel (`handshake_mitm_unauthenticated_key_delivery`).
   - No subsequent mathematical theorem in the paper depends on the prose authenticity claim in
     Section 4.2.
