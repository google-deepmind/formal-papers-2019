# Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın (`arXiv:1907.00513`)

> This formalization is of v10 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 (`v4.36.0`, `module` system) of Matthé van der Lee's article *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513v10`, file version `3.2` dated `30 August 2019` in `main.tex`, updated `2019-09-11` on arXiv). All theorems are proved unconditionally in Lean under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Source & Attribution

- **Title**: *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın*
- **Author**: Matthé van der Lee
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/1907.00513v10](https://arxiv.org/abs/1907.00513v10) (`arXiv:1907.00513v10`; source file `main.tex` file version `3.2`, `30 August 2019`; `math.GR`, submitted `2019-06-30`, updated `2019-09-11`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legalcode: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)). The original author has dedicated the source preprint to the public domain under CC0 1.0.
- **Disclaimer of Warranties**: Per Section 4(b) of CC0 1.0 ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), the work is offered as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_1907_00513.lean` and `Papers/arxiv_1907_00513/*.lean`) and `README.md` are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or affiliation with the original author is implied.

## Scope

- **Coverage**: Covers every definition, proposition, theorem, corollary, remark, and coset/arithmetic example in the compiled source `main.tex` (Sections 2–6), using canonical Mathlib, `TauCeti`, and `PaperLib` types (`Subgroup G`, `IncidenceAlgebra`, `ArithmeticFunction (ZMod n)`, `Subgroup.IsMulCoset`, `TauCeti.virtualCharacters`, `TauCeti.irreducibleCharacter`, `Group.eulerianRank`).
- **Conventions**: Throughout the paper $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{>0}$ (specifically $m, d > 0$ in Section 2's definition of $b_m(d)$, $m \in \mathbb{N}$ in Section 3's Proposition 3.3 and Corollary 3.4, and $k$ for $\sigma_k$ in Section 6). Because Lean's `ℕ` starts at $0$, the positivity assumptions `0 < m` and `0 < k` are stated explicitly ($I_0(a) = 1 \notin R_n$ for $n > 1$, so $\sigma_0 = E * I_0$ does not lie in $E * R_n^* = \varphi^{-1} * R_n^*$ and the divisor-sum equivalence fails at $k = 0, n = 2$; likewise `wielandtBinom` uses saturating `ℕ` subtraction at `m = 0`, where `wielandtBinomArith n 0 * totient ∉ specialSubring n` for $n > 1$).

## Formalization Notes

None.

## Module Map

| Source section & label | Lean module | Key declarations (`Papers.arxiv_1907_00513.*`) |
| :--- | :--- | :--- |
| §2 (lines 70–111), Proposition 2.1 | `GroupAction.lean` | `wielandtBinom`, `CardSubset`, `natCard_fixedPoints_cardSubset`, `natCard_fixedBy_cardSubset`, `elementOrderCount`, `sum_wielandtBinom_mul_elementOrderCount_modEq_zero`, `dvd_sum_wielandtBinom_mul_elementOrderCount`, `dvd_sum_elementOrderCount_mul_wielandtBinom` |
| §3 (lines 115–202), Equation (1), Proposition 3.1, Corollary 3.2, Proposition 3.3, Corollary 3.4 | `ArithmeticMod.lean` | `specialSubring`, `inv_mem_specialSubring`, `isUnit_specialSubring_iff`, `mul_moebius_mem_specialSubring_iff`, `mul_zeta_mem_specialSubring_iff_isUnit`, `wielandtBinomArith`, `mul_zeta_mem_specialSubring_iff_mul_wielandtBinomArith`, `forall_castHom_sum_divisors_eq_zero_iff_exists_wielandtBinom`, `forall_dvd_sum_divisors_iff_exists_wielandtBinom` |
| §6 (lines 409–420; coset $\varphi^{-1} * R_n^* = E * R_n^*$) | `ArithmeticCoset.lean` | `isUnit_and_mul_totient_mem_specialSubring_iff_exists_zeta_mul`, `totient_mul_prodPrimeFactors_one_sub_eq_one`, `isUnit_coe_sigma_one_and_mul_totient_mem`, `isUnit_coe_sigma_and_mul_totient_mem`, `expArith`, `sum_divisors_pow_mul_totient_eq_zero`, `isUnit_expArith_and_mul_totient_mem` |
| §4 (lines 206–282), Equation (2), Remark 4.1; §5 (lines 287–290, 321); §6 (line 391) | `SubgroupMobius.lean` | `zeta_sq_apply`, `strictZeta_pow_apply_eq_natCard_strictChainTuple`, `strictZeta_pow_card_eq_zero`, `mu_eq_sum_range_card_neg_strictZeta_pow`, `mu_eq_alternating_sum_strictChains`, `mu_eq_even_sub_odd_strictChains`, `subgroupMu`, `subgroupMu_eq_mu`, `subgroupMu_of_covBy`, `mu_subtype_eq_subgroupMu_of_ordConnected` |
| §6 (lines 421–449 & 474–478; $i$, $\varphi$, $\gamma$, Equations (7)–(8), $\gamma^n(1,G)=\varphi_G(n)$) | `SubgroupTotient.lean` | `subgroupIndexElem`, `subgroupTotientElem`, `singleGenCountElem`, `singleGenCountElem_eq_card_mul_subgroupTotientElem`, `singleGenCountElem_pow_bot_top`, `subgroupEulerPhi`, `subgroupEulerPhi_of_isCyclic`, `subgroupEulerPhi_of_not_isCyclic`, `subgroupTotientElem_pow_pos_iff`, `sInf_subgroupTotientElem_pow_bot_top_pos_eq_rank` |
| §6 (lines 479–500 & 518–553; $i^{-1}$, $\varphi^{-1}$, $\varphi_{-1}$, Equations (9)–(12), Proposition 6.3) | `BrownInverseTotient.lean` | `subgroupIndexInvElem`, `subgroupTotientInvElem`, `brownPhiInv`, `finsum_brownPhiInv_eq_zero`, `subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top`, `sum_Icc_subgroupMu_mul_index_eq_sum_filter_sup_eq_top`, `perm_fin_three_nonvacuity` |
| §5 (lines 291–345; $\Lambda(K)$, Equations (3)–(4), $\mathcal{F}$) | `ExactStabilizers.lean` | `subgroupConjClassFinset`, `exactStabilizerSet`, `exactStabilizerCard`, `dvd_sum_exactStabilizerCard`, `wielandtBinom_mul_eq_sum_filter_exactStabilizerCard`, `superConjSet`, `superConjAlpha`, `superConjBeta`, `superConjAlpha_eq_smul_mu_mul_superConjBeta`, `exactStabilizerCard_eq_mul_sum_subgroupMu_mul_wielandtBinom` |
| §5 (lines 346–384), Theorem 5.1, Equation (5); §6 (lines 387–407; Equation (6), Frobenius) | `HawkesIsaacsOzaydin.lean` | `dvd_sum_subgroupConjClassFinset_subgroupMu`, `sum_subgroupConjClassFinset_subgroupMu_modEq_zero`, `dvd_sum_filter_natCard_eq_subgroupMu`, `subgroupOrderCount`, `subgroupOrderCount_div_prime_modEq`, `subgroupOrderCount_pow_prime_modEq_one`, `dvd_sum_divisors_elementOrderCount`, `dvd_natCard_pow_eq_one` |
| §6 (lines 450–472), Theorem 6.1 | `GeneralizedFrobenius.lean` | `dvd_sum_subgroupConjClassFinset_singleGenCountElem`, `sum_subgroupConjClassFinset_singleGenCountElem_eq`, `dvd_card_conjClass_mul_natCard_sup_zpowers_dvd`, `dvd_natCard_orderOf_dvd_of_bot`, `perm_fin_three_hawkes_isaacs_ozaydin_nonvacuity` |
| §6 (lines 505–512; $\mathcal{K}$, $G$-action, $\mathcal{K}^g$ convexity) | `CosetPoset.lean` | `CosetPoset`, `CosetPoset.leftSubgroup`, `CosetPoset.rightCosetFiberEquiv`, `CosetPoset.smul_eq_self_iff`, `CosetPoset.ordConnected_fixedBy`, `CosetPoset.iccOfSubgroupTopOrderIso` |
| §6 (lines 508–514; S. Bouc identity, HIO Lemma 2.8 chain permutation difference) | `CosetPosetBouc.lean` | `cosetMu`, `fixedCosetMu`, `index_mul_subgroupMu_top_eq_sum_rightCosetFinset_cosetMu`, `brownPhiInv_eq_finsum_fixedBy_fixedCosetMu`, `finsum_fixedBy_mu_bot_eq_sub_natCard_fixedPoints`, `brownPhiInv_cast_eq_char_ofMulAction_sub`, `exists_mulAction_char_sub_eq_brownPhiInv` |
| §6 (lines 502–504 & 515–517), Proposition 6.2 | `CosetPosetCharacter.lean` | `brownPhiInvClassFunction`, `brownPhiInv_mem_virtualCharacters`, `exists_int_sum_irreducibleCharacter_eq_brownPhiInv`, `brownPhiInvIrredCoeff`, `brownPhiInvIrredCoeff_eq_zero_of_one_lt_card`, `perm_fin_three_cosetPoset_nonvacuity` |
| Umbrella module | `Papers/arxiv_1907_00513.lean` | Re-exports all twelve submodules as `Papers.arxiv_1907_00513` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_1907_00513
```
