# Formalization of `arXiv:1904.02264v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source examined: `ManuscriptFile.tex` (`arXiv:1904.02264v5`, Mohsen Soltanifar, *Some Results on the Additivity and Multiplication Order Preserving Properties of Stochastic Orders*, published in *Mathematics* 2022, 10(22), 4362; manuscript frontmatter title *"Some Results On the Primary Order Preserving Properties of Stochastic Orders"*).

### 1. Section 4 (`ManuscriptFile.tex:166`) and Definition 2.4(i) (`ManuscriptFile.tex:96–97`): Moment-order antisymmetry requires moment determinacy

- **Source location**: Section 4 opening paragraph (`ManuscriptFile.tex:166`): *"First of all, for the case of reflexivity, anti-symmetry and transitivity, it is easy to show that all of these orders are preserving these properties."* Here the moment order `X ≤_m Y` is defined in Definition 2.4(i) (`ManuscriptFile.tex:96–97`) on nonnegative real-valued random variables `0 ≤ X, Y` by `E(X^m) ≤ E(Y^m)` for all `m ∈ ℕ`.
- **Note**: On nonnegative real-valued random variables (even strictly positive continuous random variables with finite moments of every order `m ∈ ℕ`), equality of all moments `E(X^m) = E(Y^m)` (`m ∈ ℕ`) does not uniquely determine the probability distribution (Stieltjes moment indeterminacy). As shown by C. C. Heyde, *On a property of the lognormal distribution*, J. R. Stat. Soc. Ser. B **25** (1963), no. 2, 392–393, pushing forward the standard normal law `N(0, 1)` and the tilted law `(1 + sin(2π u)) · N(0, 1)` under `u ↦ exp u` yields two distinct probability distributions on `(0, ∞)` with identical moments `exp(m^2 / 2)` for every `m ∈ ℕ`. Consequently, `X ≤_m Y` and `Y ≤_m X` hold simultaneously while `X` and `Y` do not have the same distribution.
- **Lean counterexample**: `Papers.arxiv_1904_02264.not_antisymm_momentOrder` and `Papers.arxiv_1904_02264.not_antisymm_momentOrder_map` (built from `heydeLogNormalMeasure` and `heydePerturbedMeasure` in `Papers/arxiv_1904_02264/MomentIndeterminacy.lean`) exhibit two distinct Borel probability measures supported strictly on `(0, ∞)` with integrable moments of every order `m : ℕ` satisfying both `MomentOrder μ ν` and `MomentOrder ν μ` with `μ ≠ ν`.
- **Formalized statement**: Antisymmetry of `MomentOrder` holds among distributions determined by their moments, in particular whenever `0` lies in the interior of the exponential-integrability domain `integrableExpSet id` (equivalently, when `∫ x, exp (a * |x|)` is finite for some `a > 0`); this is proved in `Papers.arxiv_1904_02264.momentOrder_antisymm_of_mem_interior_integrableExpSet`, `Papers.arxiv_1904_02264.momentOrder_antisymm_of_exists_integrable_exp`, and `Papers.arxiv_1904_02264.momentOrder_map_antisymm_of_mem_interior_integrableExpSet` in `Papers/arxiv_1904_02264/OrderAxioms.lean`.

### 2. Definition 2.4(v) (`ManuscriptFile.tex:101`) vs. Lemma 2.6(iv) (`ManuscriptFile.tex:124`): Sign convention for the moment generating function order `≤_mgf`

- **Source location**: Definition 2.4(v) (`ManuscriptFile.tex:101`) writes *"if with assumption `0 ≤ X, Y` we have: `M_X(s) ≤ M_Y(s)` for all `s ∈ ℝ⁺`"*, whereas Lemma 2.6(iv) (`ManuscriptFile.tex:124`) states *"`X ≤_mgf Y` if and only if `-Y ≤_Lt -X`"* with `≤_Lt` defined in Definition 2.4(ii) (`ManuscriptFile.tex:98`) on nonnegative random variables `0 ≤ A, B` (and the proofs of Theorem 4.1(i)–(ii) for `≤_mgf` proceed by applying Lemma 2.6(iv) to reduce `≤_mgf` to `≤_Lt`).
- **Note**: Under Definition 2.4(ii), `-Y ≤_Lt -X` requires `0 ≤ -Y` and `0 ≤ -X`, i.e., nonpositive random variables `X, Y ≤ 0` (for which `M_X(s) = E[exp(s X)] = L_{-X}(s)` is finite for all `s > 0` without additional exponential-tail assumptions). Thus the `0 ≤ X, Y` side condition printed in Definition 2.4(v) conflicts with Lemma 2.6(iv) and the Section 4 proof route.
- **Formalized statement**: Both readings of Definition 2.4(v) are formalized:
  - `Papers.arxiv_1904_02264.MgfOrder` in `Papers/arxiv_1904_02264/Defs.lean` is defined on nonpositive probability laws (`μ (Ioi 0) = 0`, `ν (Ioi 0) = 0`, and `∀ s > 0, mgf id μ s ≤ mgf id ν s`). This restores Lemma 2.6(iv) verbatim (`mgfOrder_iff_laplaceOrder_neg`, `mgfOrder_map_iff_laplaceOrder_neg`), yields `mgfOrder_dirac_iff` (`Defs.lean`), reflexivity/antisymmetry/transitivity (`OrderAxioms.lean`), and carries through Theorem 4.1(i)–(ii) for independent `Z ≤ 0` (additivity, `mgfOrder_add_of_indepFun`) and `0 ≤ Z` (multiplicativity, `mgfOrder_mul_of_indepFun`).
  - `Papers.arxiv_1904_02264.NonnegMgfOrder` in `Papers/arxiv_1904_02264/NonnegMgfOrder.lean` formalizes the literal `0 ≤ X, Y` side condition printed in Definition 2.4(v) (via `lintegral` so divergent positive exponential moments do not collapse to `0`), together with `nonnegMgfOrder_iff_mgf_le`, `nonnegMgfOrder_dirac_iff`, partial-order axioms (`nonnegMgfOrder_{refl,antisymm,trans}`, with antisymmetry under a finite positive exponential moment), additivity under independent `0 ≤ Z` (`nonnegMgfOrder_add_of_indepFun`), multiplicativity under independent `0 ≤_st Z` (`nonnegMgfOrder_mul_of_indepFun`), `nonnegMgfOrder_expMeasure`, and the formal counterexample `not_nonnegMgfOrder_iff_laplaceOrder_neg` proving that Lemma 2.6(iv) fails under `0 ≤ X, Y`.

### 3. Theorem 4.1(i) (`ManuscriptFile.tex:168–171, 195–215`): The starshaped order `≤_ss` is not closed under independent addition

- **Source location**: Section 4, Theorem 4.1(i) (`ManuscriptFile.tex:168–171`) claims that all six orders (`≤_m`, `≤_Lt`, `≤_icx`, `≤_ss`, `≤_mgf`, `≤_conv`) are additive; lines 195–215 attempt to prove `X + Z ≤_ss Y + Z` for independent `Z ≥ 0` using Lemma 2.6(ii) (`∫_x^∞ t dF_X(t) ≤ ∫_x^∞ t dF_Y(t)` for all `x ≥ 0`).
- **Note**: The change of variables in lines 195–215 mishandles the shifted integrand `t dF_X(t - z) = (u + z) dF_X(u)`: while `X ≤_ss Y` controls `∫_{x-z}^∞ u dF_X(u)` (for `x ≥ z`), it does **not** control the added survival term `z · P(X ≥ x - z)`. Even for deterministic `Z ≡ 1`, taking `X ≡ 1` and `Y ~ (1/2) δ_0 + (1/2) δ_2` gives `X ≤_ss Y` (for every `x ≥ 0`, `∫_[x,∞) t dμ_X(t) ≤ ∫_[x,∞) t dμ_Y(t)` since both equal `1` for `0 ≤ x ≤ 1`, and for `1 < x ≤ 2` the left-hand side is `0` while the right-hand side is `1`), yet at `x = 2`:
  `∫_[2,∞) t dμ_{X+1}(t) = 2 > 3/2 = ∫_[2,∞) t dμ_{Y+1}(t)`,
  so `X + 1 ≰_ss Y + 1`.
- **Lean counterexample**: `Papers.arxiv_1904_02264.not_starshapedOrder_conv_dirac_one` and `Papers.arxiv_1904_02264.not_starshapedOrder_add_of_indepFun` (with witness `starshapedCounterexampleLawY` in `Papers/arxiv_1904_02264/Additivity.lean`) formally refute Theorem 4.1(i) for `≤_ss`.
- **Formalized statement**: By contrast, Theorem 4.1(ii) (multiplicativity of `≤_ss` under independent nonnegative `Z`) holds unconditionally (scaling `t ↦ z · t` preserves the starshaped class `g(z · t)` without adding a survival shift) and is proved in `Papers.arxiv_1904_02264.starshapedOrder_mul_of_indepFun` in `Papers/arxiv_1904_02264/Multiplicativity.lean`.

### 4. Counterexample 4.8 (`ManuscriptFile.tex:259–262`): Infinite-mean witness `Z = exp(Z_0)` and integrable replacement witness

- **Source location**: Section 4, Counterexample 4.8 (`ManuscriptFile.tex:259–262`) aims to show that the mean residual life order `≤_mrl` is not multiplicative by taking independent `X ~ N(0, 1)`, `Y ~ N(1, 2)`, and `Z = exp(Z_0)` with `Z_0 ~ LogNormal(0.25, 1)`, reporting numerical ratios `g_ratio(t)` computed in Appendix E by truncating the tail integral at `u = 1000`.
- **Note**: Because `Z_0 ~ LogNormal(1/4, 1)` is super-exponentially heavy-tailed, `E[exp(Z_0)] = +∞`; consequently `X * Z` has infinite expectation and `∫_t^∞ (1 - F_{XZ}(u)) du = +∞` for every `t ∈ ℝ`, so the mean residual life function `m_{XZ}(t)` of Definition 2.4(ix) and the ratio `g_ratio(t)` of Lemma 2.6(v) are not finitely defined for the paper's stated `Z = exp(Z_0)` witness. Nevertheless, the underlying mathematical claim of Counterexample 4.8—that `≤_mrl` is not closed under independent multiplication by a strictly positive random variable—is **true**.
- **Lean proofs**: In `Papers/arxiv_1904_02264/MrlMulCounterexample.lean`:
  - `Papers.arxiv_1904_02264.counterexample4_8_source_witness_not_integrable` formally proves that `Z = exp(Z_0)` with `Z_0 ~ LogNormal(1/4, 1)` is non-integrable, `X * Z` is non-integrable for independent `X ~ N(0, 1)`, and `u ↦ 1 - F_{XZ}(u)` is not integrable on `(t, ∞)` for any `t : ℝ`.
  - `Papers.arxiv_1904_02264.not_mrlOrder_mul_of_indepFun` proves the non-multiplicativity of `≤_mrl` via a clean integrable strictly positive independent witness (`X ~ Exp(2)`, `Y ~ Exp(1)`, `Z ~ (39/40) δ_1 + (1/40) δ_40`), where `X ≤_mrl Y` (constant MRLs `1/2 ≤ 1`) while `m_{XZ}(0) = 79/80 < 79/40 = m_{YZ}(0)` and `m_{XZ}(2) > m_{YZ}(2)` (proved directly via `mrlOrder_iff` at `t = 2`; correspondingly, `mrlTailRatio` increases between `t = 1` and `t = 3`, violating antitonicity).

## Source & Attribution

- **Title**: *Some Results on the Additivity and Multiplication Order Preserving Properties of Stochastic Orders*
- **Author(s)**: Mohsen Soltanifar
- **Copyright**: Copyright © 2019–2022 Mohsen Soltanifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.02264 (`arXiv:1904.02264v5`); DOI: https://doi.org/10.3390/math10224362; *Mathematics* 2022, 10(22), 4362
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: The staged LaTeX source `ManuscriptFile.tex` carries the frontmatter title "Some Results On the Primary Order Preserving Properties of Stochastic Orders".)*

## Overview & Scope

This formalization covers all definitions, examples, lemmas, theorems, remarks, and counterexamples in `ManuscriptFile.tex` (`arXiv:1904.02264v5`) inside `namespace Papers.arxiv_1904_02264`, proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms.

- Three of the ten stochastic orders are modeled directly by canonical upstream probability carriers: usual stochastic order (`ProbabilityTheory.StochOrderLe` / `IsStochasticallyDominated`), convolution order (`ProbabilityTheory.IsConvolutionDominated`), and increasing convex order (`ProbabilityTheory.IsIncreasingConvexOrder`).
- The remaining seven orders — moment order (`MomentOrder`), Laplace transform order (`LaplaceOrder`, bridged to `TauCeti.laplaceTransform`), starshaped order (`StarshapedOrder`), moment generating function order (`MgfOrder`), full-line hazard rate order (`HazardRateOrder`, bridged to `ProbabilityTheory.HazardRateLe` and pointwise `ProbabilityTheory.hazardRate`), likelihood ratio order (`LikelihoodRatioOrder`, with continuous-density ratio bridge `likelihoodRatioOrder_withDensity_iff_antitone_div`), and full-line mean residual life order (`MrlOrder`, with tail-integral `mrlTailIntegral` and ratio `mrlTailRatio`) — are defined on Borel measures `Measure ℝ` with full equivalence bridges.
- **Formalization Notes highlights**: Four findings in `ManuscriptFile.tex` are documented in `## Formalization Notes` above and formally addressed in Lean: (1) Heyde's (1963) disproof of unrestricted moment-order antisymmetry alongside repaired antisymmetry under finite exponential moments near `0`; (2) reconciliation of the `MgfOrder` nonpositive-support convention with Lemma 2.6(iv); (3) refutation of Theorem 4.1(i) for `≤_ss` alongside the proof of Theorem 4.1(ii) for `≤_ss`; and (4) proof of the infinite-mean defect in Counterexample 4.8's `Z = exp(Z_0)` witness alongside an integrable strictly positive witness proving non-multiplicativity of `≤_mrl`.
- **Bonus resolution on `≤_icx` multiplicativity**: In addition to proving Theorem 4.1(ii) (`X * Z ≤_icx Y * Z` when `0 ≤_st Z`), `Multiplicativity.lean` shows that weakening `0 ≤_st Z` to `0 ≤_icx Z` fails (`not_isIncreasingConvexOrder_mul_of_icx_nonneg`).
- **Cited literature background**: Background remarks citing Shaked–Shanthikumar and Belzunce et al. for IFR / log-concave special cases of `≤_hr`, `≤_lr`, and `≤_mrl` are cited literature context rather than numbered theorems of the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1904_02264/Defs.lean` | Section 2 definitions (`MomentOrder`, `LaplaceOrder`, `StarshapedOrder`, `MgfOrder`, `HazardRateOrder`, `LikelihoodRatioOrder`, `MrlOrder`, `laplaceRatio`, `mrlTailIntegral`, `mrlTailRatio`), upstream bridges, Lemma 2.6(iv), Remark 2.7, constant-RV characterizations (`*_dirac_iff` for all ten orders), and exponential witnesses |
| `Papers/arxiv_1904_02264/NonnegMgfOrder.lean` | Literal `0 ≤ X, Y` reading of Definition 2.4(v) (`NonnegMgfOrder`), conflict refutation with Lemma 2.6(iv) (`not_nonnegMgfOrder_iff_laplaceOrder_neg`), constant-RV & exponential witnesses, partial-order axioms, and additivity/multiplicativity for independent `0 ≤ Z` |
| `Papers/arxiv_1904_02264/UsualOrder.lean` | Section 2 Example 2.3 and Theorem 2.5 (`≤_st`, `≤_hr`, `≤_lr`), and Section 3 Theorem 3.1, Example 3.2 (Ex-Gaussian), and Counterexamples 3.3, 3.4, and 3.5 |
| `Papers/arxiv_1904_02264/Characterizations.lean` | Section 2 Lemma 2.6(i) (`≤_icx`), Lemma 2.6(ii) (`≤_ss`), Lemma 2.6(iii) (`≤_conv` complete monotonicity via Hausdorff–Bernstein–Widder), and Lemma 2.6(v) (`≤_mrl` decreasing tail ratio) |
| `Papers/arxiv_1904_02264/MomentIndeterminacy.lean` | Heyde (1963) log-normal counterexample refuting unrestricted antisymmetry of `MomentOrder` (Section 4 prose line 166) |
| `Papers/arxiv_1904_02264/OrderAxioms.lean` | Section 4 reflexivity, antisymmetry, and transitivity for all nine non-usual orders (`≤_m` under moment determinacy, `≤_Lt`, `≤_icx`, `≤_ss`, `≤_mgf`, `≤_conv`, `≤_hr`, `≤_lr`, `≤_mrl`) |
| `Papers/arxiv_1904_02264/Additivity.lean` | Section 4 Theorem 4.1(i): additivity proofs for `≤_m`, `≤_Lt`, `≤_icx`, `≤_mgf`, `≤_conv`, and formal refutation of additivity for `≤_ss` |
| `Papers/arxiv_1904_02264/Multiplicativity.lean` | Section 4 Theorem 4.1(ii) (multiplicativity of `≤_m`, `≤_Lt`, `≤_icx`, `≤_ss`, `≤_mgf`), Remark 4.2, and Counterexample 4.3 (`≤_conv` non-multiplicativity) |
| `Papers/arxiv_1904_02264/SurvivalCounterexamples.lean` | Section 4 Counterexample 4.4 (`≤_hr` non-additivity), Counterexample 4.5 (`≤_hr` non-multiplicativity), and Counterexample 4.6 & line 252 (`≤_lr` non-additivity and non-multiplicativity) |
| `Papers/arxiv_1904_02264/MrlCounterexamples.lean` | Gaussian MRL ordering (`mrlOrder_gaussianReal`) and Section 4 Counterexample 4.7 (`≤_mrl` non-additivity with `N(0, 1)`, `N(1, 2)`, `LogNormal(1/4, 1)`) |
| `Papers/arxiv_1904_02264/MrlMulCounterexample.lean` | Section 4 Counterexample 4.8: proof of source-witness non-integrability (`counterexample4_8_source_witness_not_integrable`) and integrable witness proof of `≤_mrl` non-multiplicativity (`not_mrlOrder_mul_of_indepFun`) |

## Result Correspondence (`ManuscriptFile.tex`)

| Compiled source item | Primary Lean declaration(s) |
|:--- |:--- |
| Section 2, Definition 2.1 (`ManuscriptFile.tex:79–83`) | `Monotone`, `real_add_monotone`, `real_mul_monotone` |
| Section 2, Definition 2.2 (`ManuscriptFile.tex:84–86`) | `ProbabilityTheory.StochOrderLe`, `stochOrderLe_map_{refl,antisymm,trans}` |
| Section 2, Example 2.3 (`ManuscriptFile.tex:88–91`) | `stochOrderLe_gaussianReal_iff` |
| Section 2, Definition 2.4 (`ManuscriptFile.tex:93–108`) | `MomentOrder` (i), `LaplaceOrder` (ii), `IsIncreasingConvexOrder` (iii), `StarshapedOrder` (iv), `MgfOrder` & `NonnegMgfOrder` (v), `IsConvolutionDominated` (vi), `HazardRateOrder` (vii), `LikelihoodRatioOrder` (viii), `MrlOrder` (ix) |
| Section 2, Theorem 2.5 (`ManuscriptFile.tex:110–113`) | `stochOrderLe_{map,comp}_of_monotone`, `stochOrderLe_map_of_monotoneOn_Ioi`, `hazardRateOrder_{map,comp}_of_monotone`, `hazardRateOrder_map_of_monotoneOn_Ioi`, `likelihoodRatioOrder_{map,comp}_of_monotone`, `likelihoodRatioOrder_map_of_monotoneOn_Ioi` |
| Section 2, Constant RVs (`ManuscriptFile.tex:114–115`) | `*_dirac_iff` across all orders (`Defs.lean`) and `nonnegMgfOrder_dirac_iff` (`NonnegMgfOrder.lean`) |
| Section 2, Lemma 2.6(i) (`ManuscriptFile.tex:120–121`) | `isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf`, `isIncreasingConvexOrder_map_iff_forall_setIntegral_one_sub_cdf` |
| Section 2, Lemma 2.6(ii) (`ManuscriptFile.tex:122–123`) | `starshapedOrder_iff_forall_setLIntegral_Ici`, `starshapedOrder_iff_forall_setIntegral_Ici`, `starshapedOrder_map_iff_forall_setIntegral_Ici` |
| Section 2, Lemma 2.6(iii) (`ManuscriptFile.tex:123`) | `isConvolutionDominated_iff_isCompletelyMonotoneOnIoi`, `isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio`, `isConvolutionDominated_map_iff_forall_iteratedDeriv_laplaceRatio` |
| Section 2, Lemma 2.6(iv) (`ManuscriptFile.tex:124`) | `mgfOrder_iff_laplaceOrder_neg`, `mgfOrder_map_iff_laplaceOrder_neg`; conflict refutation under `0 ≤ X, Y`: `not_nonnegMgfOrder_iff_laplaceOrder_neg` |
| Section 2, Lemma 2.6(v) (`ManuscriptFile.tex:125`) | `mrlOrder_iff_antitoneOn_mrlTailRatio`, `mrlOrder_iff_antitone_mrlTailRatio`, `mrlOrder_map_iff_antitoneOn_mrlTailRatio` |
| Section 2, Remark 2.7 (`ManuscriptFile.tex:130–133`) | `indepFun_const_rv` |
| Section 3, Theorem 3.1 (`ManuscriptFile.tex:139–142`) | `stochOrderLe_conv_right`, `stochOrderLe_add_of_indepFun`, `stochOrderLe_mul_of_indepFun` |
| Section 3, Example 3.2 (`ManuscriptFile.tex:144–147`) | `exGaussianMeasure`, `stochOrderLe_exGaussianMeasure`, `stochOrderLe_exGaussian_of_indepFun` |
| Section 3, Counterexample 3.3 & Fig. 1(a) (`ManuscriptFile.tex:149–152`) | `gaussian_counterexample_stochOrderLe`, `gaussian_counterexample_cdf_crossing`, `not_stochOrderLe_add_without_indep` |
| Section 3, Counterexample 3.4 (`ManuscriptFile.tex:154–157`) | `logNormal_counterexample_laws`, `logNormal_counterexample_stochOrderLe`, `not_stochOrderLe_mul_without_indep` |
| Section 3, Counterexample 3.5 & Fig. 1(b) (`ManuscriptFile.tex:159–162`) | `rademacherMeasure`, `gaussian_rademacher_cdf_crossing`, `not_stochOrderLe_mul_without_pos` |
| Section 4 prose (`ManuscriptFile.tex:166`) — Moment order | `not_antisymm_momentOrder`, `not_antisymm_momentOrder_map`, `momentOrder_antisymm_of_mem_interior_integrableExpSet`, `momentOrder_{refl,trans}` |
| Section 4 prose (`ManuscriptFile.tex:166`) — Other eight orders | `laplaceOrder_{refl,antisymm,trans}`, `isIncreasingConvexOrder_{refl,antisymm,trans}`, `starshapedOrder_{refl,antisymm,trans}`, `mgfOrder_{refl,antisymm,trans}`, `nonnegMgfOrder_{refl,antisymm,trans}`, `isConvolutionDominated_{refl,antisymm,trans}`, `hazardRateOrder_{refl,antisymm,trans}`, `likelihoodRatioOrder_{refl,antisymm,trans}`, `mrlOrder_{refl,antisymm,trans}` |
| Section 4, Theorem 4.1(i) (`ManuscriptFile.tex:168–171, 173–215`) | `momentOrder_add_of_indepFun`, `laplaceOrder_add_of_indepFun`, `isIncreasingConvexOrder_add_of_indepFun`, `mgfOrder_add_of_indepFun`, `nonnegMgfOrder_add_of_indepFun`, `isConvolutionDominated_add_of_indepFun`; refutation for `≤_ss`: `not_starshapedOrder_conv_dirac_one`, `not_starshapedOrder_add_of_indepFun` |
| Section 4, Theorem 4.1(ii) (`ManuscriptFile.tex:168–171, 216–226`) | `momentOrder_mul_of_indepFun`, `laplaceOrder_mul_of_indepFun`, `isIncreasingConvexOrder_mul_of_indepFun`, `starshapedOrder_mul_of_indepFun`, `mgfOrder_mul_of_indepFun`, `nonnegMgfOrder_mul_of_indepFun` |
| Section 4, Remark 4.2 (`ManuscriptFile.tex:227–230`) | `isIncreasingConvexOrder_add_of_indepFun`, `isIncreasingConvexOrder_mul_of_indepFun`, `not_isIncreasingConvexOrder_mul_of_icx_nonneg` |
| Section 4, Counterexample 4.3 (`ManuscriptFile.tex:234–237`) | `convMulCounterexample_isConvolutionDominated_XY`, `convMulCounterexample_laplaceRatio_{XY,XZ_YZ}`, `convMulCounterexample_deriv_laplaceRatio_XZ_YZ`, `not_isConvolutionDominated_mul_of_indepFun` |
| Section 4, Counterexample 4.4 & Fig. 1(c) (`ManuscriptFile.tex:239–242`) | `not_hazardRateOrder_conv_exp_logLogistic`, `not_hazardRateOrder_add_of_indepFun` |
| Section 4, Counterexample 4.5 (`ManuscriptFile.tex:244–246`) | `not_hazardRateOrder_mul_of_indepFun` |
| Section 4, Counterexample 4.6 & line 252, Fig. 1(d) (`ManuscriptFile.tex:248–252`) | `gaussianCauchyConvPDF`, `not_likelihoodRatioOrder_conv_gaussian_cauchy`, `not_likelihoodRatioOrder_add_of_indepFun`, `not_likelihoodRatioOrder_mul_of_indepFun` |
| Section 4, Counterexample 4.7 & Fig. 1(e) (`ManuscriptFile.tex:254–257`) | `mrlOrder_gaussianReal`, `not_mrlOrder_conv_gaussian_logNormal`, `not_mrlOrder_add_of_indepFun` |
| Section 4, Counterexample 4.8 & Fig. 1(f) (`ManuscriptFile.tex:259–262`) | `counterexample4_8_source_witness_not_integrable`, `not_mrlOrder_mul_of_indepFun` |
