# Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials (`arXiv:1909.01510v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*
- **Author(s)**: Zhuohui Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.01510 (`arXiv:1909.01510v1`, version formalized: `arXiv:1909.01510v1`); arXiv math.RT (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical results in `Sp4.tex` (`arXiv:1909.01510v1`) are formalized and proved in Lean 4 inside `namespace Papers.arxiv_1909_01510` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

## Formalization Notes

Three local sign/index discrepancies in `Sp4.tex` (`arXiv:1909.01510v1`) are verified by explicit Lean counterexamples and proved in their exact repaired forms (all downstream theorems, including Theorem 1.1 , hold as stated):

1. **Section 5.2, equation `(\ref{Sp4RightAction:3})` (`Sp4.tex` line 931, `arXiv:1909.01510v1`)**:
   - *Source discrepancy*: Equation `(\ref{Sp4RightAction:3})` writes
     $$\mathrm{d}r(u_{\pm(\beta_1+\beta_2)}) W^{(j,n)}_{m_1, m_2} = -i \sqrt{(j \pm m_2)(j \mp m_2 + 1)}\, W^{(j,n)}_{m_1, m_2 \mp 1},$$
     whereas combining `(\ref{IwasawaSp4:3})` ($u_{\pm(\beta_1+\beta_2)} = -(U_1 \mp i U_2) + X_{\alpha_1+\alpha_2} \mp i X_{\alpha_1}$) with `(\ref{CompactAction:2})` ($\mathrm{d}r(U_1 \mp i U_2) W^{(j,n)}_{m_1, m_2} = i \sqrt{(j \mp m_2)(j \pm m_2 + 1)}\, W^{(j,n)}_{m_1, m_2 \pm 1}$) yields the opposite shift $m_2 \pm 1$ and radical $\sqrt{(j \mp m_2)(j \pm m_2 + 1)}$.
   - *Counterexample*: `Papers.arxiv_1909_01510.errata_sec52_rightAction3_counterexample` (`GKRightAction.lean`), at $\delta = (0,0)$, $(j, n) = (1, 1)$, $m_1 = 0$, $m_2 = 1 \in \mathtt{M}(1, 1; 0, 0)$, $s = +1$, and $u = I_2 \in U(2)$: $\mathrm{d}r(u_{\beta_1+\beta_2}) W^{(1,1)}_{0,1}(I_2) = 0$, whereas the printed formula gives $-i\sqrt{2} \neq 0$.
   - *Repaired theorem*: `Papers.arxiv_1909_01510.drSp4_sp4NoncompactU_b1b2` (`GKRightAction.lean`).

2. **Section 5.2, equation `(\ref{Sp4GKAction})` and $\kappa_{\pm, j_0, \varepsilon}$ tables (`Sp4.tex` lines 985 and 1003–1016, `arXiv:1909.01510v1`)**:
   - *Source discrepancy*: Because $\mathrm{d}l(u_\beta) = \mathrm{d}r(-\mathrm{Ad}(k^{-1}) u_\beta)$, the overall minus sign from $-\mathrm{Ad}(k^{-1})$ is omitted in `(\ref{Sp4GKAction})`, and propagating the swapped shift in `(\ref{Sp4RightAction:3})` modifies the signs and $\lambda_1/\lambda_2$ assignments across the $\kappa_{\pm, j_0, \varepsilon}$ tables (the argument of $\kappa_\pm$ in line 985 is also printed as $m_1$ instead of $m_2$).
   - *Counterexample*: `Papers.arxiv_1909_01510.errata_sec52_gkAction_counterexample` (`GKModule.lean`), on the admissible basis vector $W^{(1,1)}_{1,1} \in I_{P_0}(\chi_{(0,0), (4,1)})$ and $u_{\beta_1+\beta_2}$ evaluated at $\iota_K(u_2(0, 0, \pi/2, 0))$: the exact left action equals $-3\cdot \frac{i}{2}$, whereas the literal formula in lines 985 and 1004–1007 evaluates to $+3\cdot \frac{i}{2}$.
   - *Repaired theorem*: `Papers.arxiv_1909_01510.dlSp4_sp4NoncompactU_eq` using `gkKappa` (`GKModule.lean`).

3. **Section 6, Proposition 6.1, equation `(\ref{A3})` (`Sp4.tex` line 1077, `arXiv:1909.01510v1`)**:
   - *Source discrepancy*: By `(\ref{Sp4Weyl})`, the simple Weyl reflection $w_{\alpha_1}$ swaps the two entries of $\delta = (\delta_1, \delta_2)$, so $A_1(\lambda)$ maps $C_{(\delta_1,\delta_2)}(K) \to C_{(\delta_2,\delta_1)}(K)$ and $A_3(\lambda) = A(w_{\alpha_1}, w_{\alpha_2} w_{\alpha_1} \chi_{\delta,\lambda})$ maps $C_{(\delta_2,\delta_1)}(K) \to C_{(\delta_1,\delta_2)}(K)$. In `(\ref{A3})`, the summation set is printed identically to `(\ref{A1})` as $m_3 \in \mathtt{M}(j, n; \delta_2, \delta_1)$ rather than $m_3 \in \mathtt{M}(j, n; \delta_1, \delta_2)$ (for $\delta_1 = \delta_2$, the two sets coincide).
   - *Counterexample*: `Papers.arxiv_1909_01510.errata_prop61_A3_offDiag_counterexample` (`Intertwining.lean`), at off-diagonal $\delta = (1, 0)$ and $(j, n) = (1/2, 1/2)$: $\mathtt{M}(1/2, 1/2; 1, 0) = \{-1/2\}$ and $\mathtt{M}(1/2, 1/2; 0, 1) = \{1/2\}$ are disjoint, and $W^{(1/2,1/2)}_{1/2, 1/2} \notin C_{(1,0)}(K)$.
   - *Repaired theorem*: `Papers.arxiv_1909_01510.principalLongIntertwiningFun_wignerBasis` (`Intertwining.lean`).

4. **Harmless source typographical notes**: In `Sp4.tex` lines 152 and 1857, the outer parentheses around the Pochhammer exponent `(m_2 - n)/2` are omitted in the denominator (`((λ₂ + 1)/2)^{(m₂ - n)/2}`); lines 1730 and 1818 drop the subscript `2` on `\lambda` inside the Gauss ${}_2F_1$ argument; line 1758 writes `+ (j - m_2)/2` instead of `- (j - m_2)/2`; line 985 prints `m_1` instead of `m_2` as the argument of `\kappa_\pm`; and lines 1833–1836 duplicate the ${}_2F_1$ factors inside `\gamma''`. None of these typesetting typos affect the final bivariate generating series or constant-term Theorem 1.1 formalized in `LaurentIntertwining.lean` and `Intertwining.lean`.

## Section-to-Module Mapping

| Source Section (`Sp4.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root export | `Papers/arxiv_1909_01510.lean` | Imports all 15 paper submodules |
| §2.1–§2.2.3 (Structure, Cayley transforms, Weyl group) | `Papers/arxiv_1909_01510/Structure.lean` | `sp4ChevalleyBasis`, `sp4CartanInv`, `embedK`, `cayleyBeta2`, `cayley2Beta1Beta2`, `w0Sp4` |
| §2.2.4, §3 (Casimir, Harish–Chandra shift, Iwasawa) | `Papers/arxiv_1909_01510/Iwasawa.lean` | `casimirElement_sp4C_eq_pbw`, `harishChandraShift_omega2`, `harishChandraShift_omega4`, `PhiSl2_iwasawa_chiNeg`, `sp4IwasawaHomeomorph` |
| §4.1–§4.2 ($P_0, P_1, P_2$, Principal Series) | `Papers/arxiv_1909_01510/Parabolic.lean` | `sp4CentralizerM`, `sp4MinimalParabolicP0`, `principalSeriesSpace`, `admissibleKTypes`, `admissibleM`, `card_admissibleM_of_diag_delta` |
| §5.1 (Noncompact root basis & $\mathrm{Ad}(k^{-1})$) | `Papers/arxiv_1909_01510/NoncompactRoots.lean` | `sp4NoncompactU`, `sp4NoncompactU_iwasawa_{2b1b2,b2,b1b2}`, `spConjAd_embedK_inv_sp4NoncompactU` |
| §5.2 (Directional derivatives on $Sp(4,\mathbb{R})$) | `Papers/arxiv_1909_01510/InfinitesimalSp4.lean` | `sp4Exp`, `drSp4`, `dlSp4`, `dlSp4_eq_drSp4_neg_spConjAd`, `dlSp4_principalWignerBasis_mem` |
| §5.2 (Right actions on $I_{P_0}(\chi_{\delta,\lambda})$) | `Papers/arxiv_1909_01510/GKRightAction.lean` | `drSp4_sp4H1`, `drSp4_sp4H2`, `drSp4_sp4X_*`, `drSp4_sp4NoncompactU_{2b1b2,b2,b1b2}`, `errata_sec52_rightAction3_counterexample` |
| §5.2 (Left $(\mathfrak{g}, K)$-module action) | `Papers/arxiv_1909_01510/GKModule.lean` | `gkCoeffC`, `gkCoeffQ`, `gkKappa`, `dlSp4_sp4NoncompactU_eq`, `errata_sec52_gkAction_counterexample`, `intendedDomain_sec52_witness` |
| §6.1–§6.2 ($M, N$ matrices & Jacobi bridge) | `Papers/arxiv_1909_01510/HypergeometricProduct.lean` | `changeOfBasisEntryM`, `changeOfBasisEntryN`, `intChangeM`, `intChangeN` |
| §6.2–§6.3 ($Q, T, S$, Mellin, involution, ${}_3F_2$, Hahn) | `Papers/arxiv_1909_01510/HahnIntertwining.lean` | `mellinTransform`, `inverseMellinTransform`, `mellinTransform_inverseMellinTransform`, `intertwiningQ`, `intertwiningT`, `intIntertwiningS`, `normalizedS_involution`, `intIntertwiningS_eq_hahnPoly` |
| §6.1–§6.2 (Rank-one Knapp–Stein integrals) | `Papers/arxiv_1909_01510/RankOneIntertwining.lean` | `ratChangeM`, `ratChangeN`, `rankOneIntertwiningFun`, `singularIntegral_alpha1`, `singularIntegral_alpha2` |
| §6.4–§6.5, §1 (Generating series & Theorem 1.1) | `Papers/arxiv_1909_01510/LaurentIntertwining.lean` | `generatingH`, `generatingG`, `longGeneratingSeries`, `constCoeff_longGeneratingSeries_eq` |
| §6, §1 (Global intertwining & Theorem 1.1) | `Papers/arxiv_1909_01510/Intertwining.lean` | `principalIntertwiningAlpha{1,2}Fun`, `principalLongIntertwiningFun_wignerBasis`, `normalizedPrincipalLongIntertwiningFun_wignerBasis_eq_constCoeff`, `errata_prop61_A3_offDiag_counterexample`, `intendedDomain_theorem11_witness` |
| Appendix A, §6.2 ($U(2)$ irreps, Euler angles, Jacobi, $\mathfrak{u}(2)$) | `Papers/arxiv_1909_01510/WignerD.lean`, `WignerJacobi.lean` | `u2Euler`, `u2Irrep`, `wignerD`, `wignerSmallD_eq_jacobiPoly`, `linearIndependent_wignerD`, `drU2_u2Gen_*`, `dlU2_u2Gen_*` |
| Appendix A ($V^j \otimes V^1$ Clebsch–Gordan) | `Papers/arxiv_1909_01510/ClebschGordan.lean` | `cgVjV1`, `cgVjV1_orthog_{row,col}`, `wignerD_mul_one` |
| §6.2–§6.3 (Cauchy Beta integral & $Q(z,\nu)$ kernel) | `PaperLib/Analysis/SpecialFunctions/CauchyBeta.lean` | `Complex.integral_one_add_I_mul_cpow_mul_one_sub_I_mul_cpow`, `Complex.cauchyBetaKernel`, `Complex.cauchyBetaKernel_intCast_mul_one_sub`, `Complex.integral_Ioo_cpow_mul_inv_sqrt_mul_cos_arcsin` |
| §6.3–§6.5, Appendix A (Gamma-Pochhammer, NIST 16.2.4, Thomae ${}_3F_2$, Laurent series) | `PaperLib/Analysis/SpecialFunctions/Hypergeometric/PartialSum.lean` | `Complex.gammaPochhammer`, `Hypergeometric.sum_range_generalizedCoeff_eq_terminatingGeneralized`, `Hypergeometric.terminatingGeneralized_thomae_3F2`, `PowerSeries.coeff_rescale_neg_one_binomialSeries_mul_eq_terminatingGeneralized`, `PowerSeries.coeff_rescale_binomialSeries_mul_eq_jacobiPoly` |
