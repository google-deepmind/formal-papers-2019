# Formalization of `arXiv:1905.01225v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Abdelmalek Azizi, Mohamed Mahmoud Chems-Eddin, and Abdelkader Zekhnini,
*"On the rank of the $2$-class group of some imaginary triquadratic number fields"*
(`arXiv:1905.01225v4`, dated `2019-05-03`; published in *Rendiconti del Circolo Matematico di
Palermo Series 2*, 2021, DOI `10.1007/s12215-020-00589-0`), strictly inside
`namespace Papers.arxiv_1905_01225`.

## Source & Attribution

- **Title**: *On the rank of the $2$-class group of some imaginary triquadratic number fields*
- **Author(s)**: Abdelmalek Azizi, Mohamed Mahmoud Chems-Eddin, Abdelkader Zekhnini
- **Copyright**: Copyright © 2019 Abdelmalek Azizi, Mohamed Mahmoud Chems-Eddin, Abdelkader Zekhnini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.01225 (`arXiv:1905.01225v4`); DOI: https://doi.org/10.1007/s12215-020-00589-0; Rendiconti del Circolo Matematico di Palermo Series 2 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage (`arXiv:1905.01225v4`)**: Covers all mathematical definitions, propositions, lemmas,
  theorems, corollaries, and numerical examples in `main.tex`
  (Sections 1–5, excluding only the informal open-direction remark `Remark 5.18` on future
  generalizations to $\mathbb{Q}(\zeta_{2^m}, \sqrt{d})$).

## Formalization Notes

No mathematical divergences or source errors were found. To eliminate degenerate edge cases where
field extensions collapse or index exponents are ill-typed, several Lean statements carry
explicit benign domain guards:

- **`1 < d.natAbs` (`Defs.lean`, `Discriminant.lean`, `Ambiguous.lean`, `UnitGroup.lean`,
  `ClassNumberFormulas.lean`, `RelativeKurodaQi.lean`):** In Section 2 (`Proposition 2.1`,
  `Corollary 2.2`, `Theorem 2.3`, `Corollary 2.4`, and Equations `(1)`–`(2)`), `main.tex` assumes
  $d$ is an odd squarefree integer; the formalization adds `(hgt : 1 < d.natAbs)` (i.e.,
  $\lvert d \rvert > 1$) to exclude $d = \pm 1$, for which $L_{\pm 1} = \mathbb{Q}(\zeta_8) = K$
  has $[L_{\pm 1} : \mathbb{Q}] = 4$, $\delta_{L_{\pm 1}} = 2^8$, and $t_{\pm 1} = 0$.
- **`2 < d` (`TwoRankSameCoset.lean`, `MixedCosetTwoRank.lean`, `TwoRankClassification.lean`,
  `ElementaryTwoClassGroup.lean`):** Following Section 4's standing reduction ($L_d = L_{-d} =
  L_{2d}$, *"without loss of generality, we suppose that $d$ is an odd positive square-free
  integer"*), Theorems 4.5, 4.10, 4.12, and 5.7 explicitly assume $d > 2$ in `main.tex`, and
  Theorems 5.4–5.6 (`TwoRankClassification.lean`) also include `(hd2 : 2 < d)` to exclude the
  degenerate case $d = 1$ ($L_1 = K$).
- **`3 < d` (`TwoRankClassification.lean`) and `d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1`
  (`ImagBiquadraticTwoRank.lean`):** Helper CM unit-index results
  (`indexRealUnits_biquadraticSqrtTwo_neg_eq_one`, `four_mul_twoClassNumber_triquadraticField`,
  etc.) carry `(hd3 : 3 < d)` following Azizi (1999) to exclude $d = 3$ (where
  $\mathbb{Q}(\sqrt{2}, \sqrt{-3})$ contains sixth roots of unity; $d = 3$ is already settled by
  Theorem 5.4, and all Section 5.3–5.4 results have $d \ge 15 > 3$). Similarly,
  `twoRank_imagBiquadraticI` (`Lemma 5.3`) carries `(hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1)` so
  $\mathbb{Q}(\sqrt{d}, i)$ is genuinely biquadratic.
- **`1 ≤ n` (`WadaFormula.lean`):** Proposition 5.2 states Wada's class
  number formula for multiquadratic fields of degree $2^n$ with $n \in \mathbb{N}$; the Lean
  statements include `(hn : 1 ≤ n)` to exclude $n = 0$ ($k = \mathbb{Q}$, degree $1$), where
  there are no quadratic subfields and the imaginary exponent
  $(n - 1)(2^{n - 2} - 1) + 2^{n - 1} - 1$ would involve negative powers of $2$.
- **Scoped typeclass instances:** All typeclass instances on the reducible
  `IntermediateField ℚ ℂ` abbreviations (`cyclotomicEightField`, `quadraticSubfield`,
  `imagBiquadraticI`, `biquadraticSqrtTwo`, `triquadraticField`) are declared `scoped` inside
  `namespace Papers.arxiv_1905_01225`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_1905_01225.lean](Papers/arxiv_1905_01225/) | Top-level module importing all 21 submodules |
| [Defs.lean](Papers/arxiv_1905_01225/Defs.lean) | Base fields $K = \mathbb{Q}(\zeta_8)$, $L_d = K(\sqrt{d})$, generators $\zeta_8, \varepsilon_2$, $E_K \cap N(L_d)$, $\mathrm{Cl}_2$, $r_2(d)$, $h_2$, biquadratic symbols |
| [UnitGroup.lean](Papers/arxiv_1905_01225/UnitGroup.lean) | Lemma 2.5 ($E_K = \langle \zeta_8, \varepsilon_2 \rangle$) and $2$-class group structure equivalences |
| [Discriminant.lean](Papers/arxiv_1905_01225/Discriminant.lean) | Proposition 2.1, Corollary 2.2, and Theorem 2.3 (relative/absolute discriminants, $\mathcal{O}_{L_d}$, ramified primes) |
| [Ambiguous.lean](Papers/arxiv_1905_01225/Ambiguous.lean) | Section 2 ambiguous class number formula $r_2(d) = t_d - 1 - e_d$ and Corollary 2.4 ($2 \mid h(L_d)$) |
| [RelativeChevalley.lean](Papers/arxiv_1905_01225/RelativeChevalley.lean) | Relative quadratic ramification and local-norm criteria |
| [NormResidue.lean](Papers/arxiv_1905_01225/NormResidue.lean) | Section 3 quadratic norm residue symbols (Properties 1–6) and Section 4 Lemmas 4.1–4.3 and Remark 4.7 |
| [TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean) | Section 4.1 Theorems 4.4, 4.5, 4.10, Lemmas 4.6, 4.8, 4.9, and Examples 4.11 |
| [MixedCosetTwoRank.lean](Papers/arxiv_1905_01225/MixedCosetTwoRank.lean) | Section 4.2 Theorem 4.12 (all four mixed-coset cases) and Example 4.13 |
| [WadaFormula.lean](Papers/arxiv_1905_01225/WadaFormula.lean) | Proposition 5.2 (Wada's class number formula for real/complex multiquadratic fields) |
| [ClassNumberFormulas.lean](Papers/arxiv_1905_01225/ClassNumberFormulas.lean) | Lemma 5.1 (Kuroda's CM biquadratic formula) and universal triquadratic class number identity |
| [RelativeKurodaQi.lean](Papers/arxiv_1905_01225/RelativeKurodaQi.lean) | Relative Kuroda formula for $L_d / \mathbb{Q}(i)$ (used in Propositions 5.9–5.10) |
| [BrownScholz.lean](Papers/arxiv_1905_01225/BrownScholz.lean) | Brown's and Scholz's $2$-class number characterizations for $\mathbb{Q}(\sqrt{-p})$ and $\mathbb{Q}(\sqrt{-2p})$ ($p \equiv 1 \pmod 8$) |
| [QuadraticTwoPart.lean](Papers/arxiv_1905_01225/QuadraticTwoPart.lean) | Conner–Hurrelbrink and Kaplan $2$-part class numbers for $\mathbb{Q}(\sqrt{\pm d}), \mathbb{Q}(\sqrt{\pm 2d})$ |
| [ImagBiquadraticTwoRank.lean](Papers/arxiv_1905_01225/ImagBiquadraticTwoRank.lean) | Lemma 5.3 (McCall–Parry–Ranalli $2$-rank of $\mathbb{Q}(\sqrt{d}, i)$) |
| [RealSqrtTwoBiquadraticTwoRank.lean](Papers/arxiv_1905_01225/RealSqrtTwoBiquadraticTwoRank.lean) | Kučera's odd class number theorem for $L_p^+$ and $2$-rank of $\mathbb{Q}(\sqrt{2}, \sqrt{-d})$ |
| [QuadraticFundUnit.lean](Papers/arxiv_1905_01225/QuadraticFundUnit.lean) | Fundamental units $\varepsilon_m$, norms, and square classes for real quadratic subfields |
| [BiquadraticUnits.lean](Papers/arxiv_1905_01225/BiquadraticUnits.lean) | Fundamental unit systems and indices for $L_{pq}^+$ and $L_{q_1 q_2}^+$ |
| [TriquadraticUnits.lean](Papers/arxiv_1905_01225/TriquadraticUnits.lean) | Lemmas 5.11 and 5.12 ($E_{L_d}$, $Q_{L_d} = 1$, $q(L_d) = 4$ for $d = pq, q_1 q_2$) |
| [TwoRankClassification.lean](Papers/arxiv_1905_01225/TwoRankClassification.lean) | Theorems 5.4–5.6 ($r_2(d) \in \{0, 1, 2\}$), $Q_{K'} = q(K') = 1$, $Q_{L_d} = 1$ ($d \equiv 1 \pmod 4$), $4 h_2(L_d)$ |
| [NonElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/NonElementaryTwoClassGroup.lean) | Propositions 5.8, 5.9, and 5.10 |
| [ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean) | Theorem 5.7, Propositions 5.13–5.14, Examples 5.15, and Theorems 5.16–5.17 |

## Theorem Correspondence (`main.tex`)

- **Ambiguous class number formula** (Section 2, Eqs. `(1)`–`(2)`, , L153–164): `card_ambiguousTwoClasses_triquadraticField`, `twoRankTriquadratic_eq` ([Ambiguous.lean](Papers/arxiv_1905_01225/Ambiguous.lean))
- **Proposition 2.1** (, L171–173): `relDiscr_triquadraticField` ([Discriminant.lean](Papers/arxiv_1905_01225/Discriminant.lean))
- **Corollary 2.2** (L182–194): `discr_triquadraticField`, `ramifiedPrimes_triquadraticField`, `ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_one`, `ringOfIntegers_triquadraticField_eq_adjoin_of_mod_four_eq_three` ([Discriminant.lean](Papers/arxiv_1905_01225/Discriminant.lean))
- **Theorem 2.3** (, L196–198): `card_ramifiedSupport_triquadraticField` ([Discriminant.lean](Papers/arxiv_1905_01225/Discriminant.lean))
- **Corollary 2.4** (L212–219): `even_classNumber_triquadraticField_of_composite`, `even_classNumber_triquadraticField_of_prime_mod_eight_eq_one` ([Ambiguous.lean](Papers/arxiv_1905_01225/Ambiguous.lean))
- **Lemma 2.5** (, L221–224): `units_cyclotomicEightField_eq_closure`, `unitIndex_cyclotomicEightField` ([UnitGroup.lean](Papers/arxiv_1905_01225/UnitGroup.lean), [Defs.lean](Papers/arxiv_1905_01225/Defs.lean))
- **Section 3 Properties 1–6** (, L230–264): `quadNormResidue`, `quadNormResidueReal`, `quadNormResidue_mul_left`, `quadNormResidue_mul_right`, `quadNormResidue_comm`, `quadNormResidueReal_mul_left`, `quadNormResidueReal_mul_right`, `quadNormResidueReal_comm`, `quadNormResidue_of_unramified`, `quadNormResidue_eq_one_of_unramified_of_val_eq_one`, `quadNormResidue_of_valuation_two_eq_one`, `quadNormResidue_eq_one_of_valuation_two_eq_one`, `prod_quadNormResidue_eq_one`, `prod_primesOver_quadNormResidue_eq_norm` ([NormResidue.lean](Papers/arxiv_1905_01225/NormResidue.lean))
- **Lemma 4.1** (Azizi–Mouhib, L269–272): `mem_unitNormSubgroup_iff_forall_ramifiedSupport` ([NormResidue.lean](Papers/arxiv_1905_01225/NormResidue.lean))
- **Lemma 4.2** (, L282–287): `quadNormResidue_unit_d_eq_prime`, `prod_ramifiedSupport_quadNormResidue_unit_eq_one` ([NormResidue.lean](Papers/arxiv_1905_01225/NormResidue.lean))
- **Lemma 4.3** (, L299–310): `quadNormResidue_of_mod_eight_eq_three`, `quadNormResidue_of_mod_eight_eq_five`, `quadNormResidue_of_mod_eight_eq_seven` ([NormResidue.lean](Papers/arxiv_1905_01225/NormResidue.lean))
- **Theorem 4.4** (, L328–336): `twoClassGroup_and_twoRank_prime_of_mod_eight_ne_one` ([TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Theorem 4.5** (, L344–351): `twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_three`, `twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_five`, `twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_seven` ([TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Lemma 4.6 & Remark 4.7** (, , L363–406): `coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo`, `coe_quadNormResidue_eps2_prime_of_mod_eight_eq_one`, `unitNormIndex_prime_mod_eight_eq_one_eq_zero_iff`, `unitNormIndex_prime_mod_eight_eq_one_eq_one_iff` ([NormResidue.lean](Papers/arxiv_1905_01225/NormResidue.lean), [TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Lemma 4.8** (, L408–417): `exists_primeFactors_notMem_unitNormSubgroup_iff_quotient_ne` ([TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Lemma 4.9** (, L441–456): `unitNormIndex_composite_mod_eight_eq_one_eq_zero_iff`, `unitNormIndex_composite_mod_eight_eq_one_eq_one_iff`, `unitNormIndex_composite_mod_eight_eq_one_eq_two_iff` ([TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Theorem 4.10** (, L466–470): `twoRankTriquadratic_of_forall_primeFactors_mod_eight_eq_one`, `twoRankTriquadratic_prime_of_mod_eight_eq_one` ([TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Examples 4.11** (L480–487): `twoRankTriquadratic_73_mul_89_mul_97`, `twoRankTriquadratic_73_mul_89_mul_113`, `twoRankTriquadratic_73_mul_113`, `twoRankTriquadratic_353_mul_257_mul_113`, `twoRankTriquadratic_257_mul_113` ([TwoRankSameCoset.lean](Papers/arxiv_1905_01225/TwoRankSameCoset.lean))
- **Theorem 4.12** (, L494–509): `twoRankTriquadratic_of_exists_five_and_three_mod_eight`, `twoRankTriquadratic_of_exists_three_mod_eight`, `twoRankTriquadratic_of_exists_five_mod_eight`, `twoRankTriquadratic_of_forall_one_or_seven_mod_eight` ([MixedCosetTwoRank.lean](Papers/arxiv_1905_01225/MixedCosetTwoRank.lean))
- **Example 4.13** (L539–545): `twoRankTriquadratic_seven_mul_three_mul_113`, `twoRankTriquadratic_seven_mul_three_mul_17`, `twoRankTriquadratic_seven_mul_five_mul_17`, `twoRankTriquadratic_seven_mul_five_mul_113`, `twoRankTriquadratic_seven_mul_17`, `twoRankTriquadratic_seven_mul_113` ([MixedCosetTwoRank.lean](Papers/arxiv_1905_01225/MixedCosetTwoRank.lean))
- **Lemma 5.1** (, L550–554): `cm_biquadratic_classNumber` ([ClassNumberFormulas.lean](Papers/arxiv_1905_01225/ClassNumberFormulas.lean))
- **Proposition 5.2** (, L557–564): `wada_classNumber_of_isTotallyReal`, `wada_classNumber_of_isTotallyComplex` ([WadaFormula.lean](Papers/arxiv_1905_01225/WadaFormula.lean))
- **Lemma 5.3** (, L567–578): `twoRank_imagBiquadraticI` ([ImagBiquadraticTwoRank.lean](Papers/arxiv_1905_01225/ImagBiquadraticTwoRank.lean))
- **Theorem 5.4** (L583–585): `twoRankTriquadratic_eq_zero_iff`, `subsingleton_twoClassGroup_triquadraticField_iff` ([TwoRankClassification.lean](Papers/arxiv_1905_01225/TwoRankClassification.lean))
- **Theorem 5.5** (L586–592): `twoRankTriquadratic_eq_one_iff`, `isCyclic_nontrivial_twoClassGroup_triquadraticField_iff` ([TwoRankClassification.lean](Papers/arxiv_1905_01225/TwoRankClassification.lean))
- **Theorem 5.6** (, L597–608): `twoRankTriquadratic_eq_two_iff` ([TwoRankClassification.lean](Papers/arxiv_1905_01225/TwoRankClassification.lean))
- **Theorem 5.7** (Section 5.3 Main Theorem, L611–620): `nonempty_twoClassGroup_mulEquiv_zmod2_prod_triquadraticField_iff` ([ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean))
- **Proposition 5.8** (, L629–635): `twoClassNumber_triquadraticField_prime_mod_eight_eq_one_eq_iff`, `nonempty_twoClassGroup_mulEquiv_zmod2_prod_prime_mod_eight_eq_one_iff` ([NonElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/NonElementaryTwoClassGroup.lean))
- **Proposition 5.9** (, L733–735): `eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_five` ([NonElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/NonElementaryTwoClassGroup.lean))
- **Proposition 5.10** (, L771–773): `eight_dvd_twoClassNumber_and_not_zmod2_prod_of_mod_eight_eq_three` ([NonElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/NonElementaryTwoClassGroup.lean))
- **Lemma 5.11** (, L793–799): `units_triquadraticField_of_mod_eight_five_seven`, `indexRealUnits_triquadraticField_of_mod_eight_five_seven`, `fullUnitIndex_triquadraticField_of_mod_eight_five_seven` ([TriquadraticUnits.lean](Papers/arxiv_1905_01225/TriquadraticUnits.lean))
- **Lemma 5.12** (, L816–822): `units_triquadraticField_of_mod_eight_three_seven`, `indexRealUnits_triquadraticField_of_mod_eight_three_seven`, `fullUnitIndex_triquadraticField_of_mod_eight_three_seven` ([TriquadraticUnits.lean](Papers/arxiv_1905_01225/TriquadraticUnits.lean))
- **Proposition 5.13** (, L834–838): `sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_five_seven`, `nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_five_seven` ([ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean))
- **Proposition 5.14** (, L888–892): `sixteen_dvd_twoClassNumber_triquadratic_of_mod_eight_three_seven`, `nonempty_twoClassGroup_mulEquiv_zmod2_prod_of_mod_eight_three_seven` ([ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean))
- **Examples 5.15** (L900–906): `nonempty_twoClassGroup_mulEquiv_zmod2_prod_17`, `nonempty_twoClassGroup_mulEquiv_zmod2_prod_21`, `nonempty_twoClassGroup_mulEquiv_zmod2_prod_35`, `nonempty_twoClassGroup_mulEquiv_zmod2_prod_19_mul_23`, `sixteen_dvd_twoClassNumber_triquadratic_19_mul_31` ([ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean))
- **Theorem 5.16** (, L958–965): `twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_neg_5_7`, `nonempty_twoClassGroup_biquadraticSqrtTwo_neg_5_7_iff` ([ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean))
- **Theorem 5.17** (L989–994): `two_mul_twoClassNumber_triquadraticField_eq_biquadraticSqrtTwo_3_7`, `nonempty_twoClassGroup_biquadraticSqrtTwo_neg_3_7_iff` ([ElementaryTwoClassGroup.lean](Papers/arxiv_1905_01225/ElementaryTwoClassGroup.lean))
