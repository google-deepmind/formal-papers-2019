# Formalization of `arXiv:1909.11422v3`: Contact and Nearest-Neighbor Distance Distributions for the $n$-Dimensional Matérn Cluster Process

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaushlendra Pandey, Harpreet S. Dhillon, and Abhishek K. Gupta, *"On the Contact and Nearest-Neighbor Distance Distributions for the $n$-Dimensional Matérn Cluster Process"* (`arXiv:1909.11422v3`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_1909_11422`.

## Source & Attribution

- **Title**: *On the Contact and Nearest-Neighbor Distance Distributions for the n-Dimensional Matern Cluster Process*
- **Author(s)**: Kaushlendra Pandey, Harpreet S. Dhillon, Abhishek K. Gupta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1909.11422 (`arXiv:1909.11422v3`); arXiv cs.IT (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Notes

Every mathematical definition, theorem, corollary, bound, asymptotic limit, probability density derivation, parameter scaling law, and goodness-of-bounds metric in the compiled source (`Arxiv_version_1.tex`, `arXiv:1909.11422v3`) is formalized and verified under standard Lean axioms, subject to the following notes documented in [Formalization Notes](#formalization-notes):

1. **Mean daughter count (Section II, `Arxiv_version_1.tex:205`)**: the text states $m = \lambda_{\mathrm{d}} \pi r_{\mathrm{d}}^2$ (the 2-D value); the formalization proves a counterexample in dimension $3$ (`Papers.arxiv_1909_11422.erratum_meanDaughterCount_two_dim_formula_false`) and uses the $n$-dimensional mean `Papers.arxiv_1909_11422.meanDaughterCount` ($\lambda_{\mathrm{d}} v_n r_{\mathrm{d}}^n$) throughout.
2. **Second nearest-neighbor upper bound (Section IV, `Arxiv_version_1.tex:405-408`)**: the printed expression $1 - (1 - \overline{F_{R_{\mathrm{C}}}}(r))(1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)})$ drops strictly below the repaired upper bound `nndUpperBound2` whenever $\lambda_{\mathrm{d}} v_n \beta^n(r) > \ln 2$, and drops strictly below $F_{R_{\mathrm{N}}}(r)$ whenever $(1 - F_{R_{\mathrm{C}}}(r)) \frac{n}{r_{\mathrm{d}}^n}\int_0^{r_{\mathrm{d}}} e^{-\lambda_{\mathrm{d}} \mathcal{A}(r, r_{\mathrm{d}}, x)} x^{n-1}\,\mathrm{d}x < (1 - \overline{F_{R_{\mathrm{C}}}}(r))(1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)})$ (in particular, for $n = 1$ and $r \ge 2 r_{\mathrm{d}}$, whenever $m = 2 \lambda_{\mathrm{d}} r_{\mathrm{d}} > \ln 2$); the formalization disproves universal validity of the printed inequality (`Papers.arxiv_1909_11422.erratum_secondNndUpperBound_formula_false`) and proves the repaired upper bound `Papers.arxiv_1909_11422.nndUpperBound2` ($1 - (1 - \overline{F_{R_{\mathrm{C}}}}(r))e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$) via `nndCDF_le_nndUpperBound2`.
3. **Appendix E K-L divergence subscript pairing (`Arxiv_version_1.tex:676-679`)**: the four printed K-L displays pair $D^{\mathrm{K-L}}_{C,U}, D^{\mathrm{K-L}}_{N,U}$ with $\underline{f}$ and $D^{\mathrm{K-L}}_{C,L}, D^{\mathrm{K-L}}_{N,L}$ with $\overline{f}$; `klDivContactUpperPDF`, `klDivContactLowerPDF`, `klDivNNDUpperPDF`, and `klDivNNDLowerPDF` follow the printed formulas verbatim.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`BallIntersection.lean`](Papers/arxiv_1909_11422/BallIntersection.lean) | Ball-intersection volume $\mathcal{A}(r, r_{\mathrm{d}}, x)$, $n = 1, 2$ formulas, Appendix E scaling, Appendix B box & inscribed-ball bounds (Figure 2), spherical slice area, Appendix F radial differentiability |
| [`ClosedFormIntegrals.lean`](Papers/arxiv_1909_11422/ClosedFormIntegrals.lean) | Closed-form exponential-power factorial and `TauCeti.lowerIncompleteGamma` interval integrals (Appendices B and D) |
| [`MaternCluster.lean`](Papers/arxiv_1909_11422/MaternCluster.lean) | Stationary Matérn cluster process on `EuclideanSpace ℝ (Fin n)` as a Neyman–Scott Poisson cluster process, void/contact capacity formula, reduced Palm kernel, mean-daughter-count counterexample, 2-D witness |
| [`ContactDistance.lean`](Papers/arxiv_1909_11422/ContactDistance.lean) | Exact contact CDF (`contactCDF`, Theorem 1, Eq. (2)), Section III $n = 1, 2$ specializations (Eq. (3)), closed-form upper/lower bounds (Theorem 2, Eqs. (4)–(5); Theorem 3), and Section III-B $r_{\mathrm{d}} \to 0^+, \infty$ asymptotics |
| [`NearestNeighbor.lean`](Papers/arxiv_1909_11422/NearestNeighbor.lean) | Exact nearest-neighbor CDF (`nndCDF`, Theorem 4, Eq. (6)), Corollary 1 ($r > 2 r_{\mathrm{d}}$, Eq. (7)), Theorem 5 piecewise bounds, counterexample to the printed second upper bound & repaired upper bound `nndUpperBound2` |
| [`PDFs.lean`](Papers/arxiv_1909_11422/PDFs.lean) | Appendix F contact and nearest-neighbor PDFs (Eq. (16)) via Leibniz parametric differentiation, unit total mass on $(0, \infty)$, and Appendix E PDF scaling |
| [`Scaling.lean`](Papers/arxiv_1909_11422/Scaling.lean) | Appendix E parameter scaling invariance (Eq. (15)) across exact CDFs and all bounds, plus zero-extended `ProbabilityTheory.IsCdf` bridges |
| [`GoodnessOfBounds.lean`](Papers/arxiv_1909_11422/GoodnessOfBounds.lean) | Appendix E K-S distance (bridged to `ProbabilityTheory.kolmogorovSmirnovDist`), mean deviation, and K-L divergence (bridged to `InformationTheory.klDiv`) with scaling laws and non-vacuity witnesses |

## Key Formalized Results

* **Ball intersection & Appendix B (`Arxiv_version_1.tex:178-181`, `236-259`, `458-502`, Figure 2)**: `ballInterVol`, `ballInterVol_one`, `ballInterVol_fin_two`, `ballInterVol_div_scaling`, `ballInterVol_le_box`, `ballInterVol_ge_inscribedBall`, `ballInterVol_eq_intervalIntegral_sphereSliceArea`, `hasDerivAt_ballInterVol_of_ne`.
* **Matérn cluster process & Palm calculus (Section II, Appendices A & C, `185-208`, `428-457`, `526-591`)**: `IsMaternClusterProcess`, `maternLaw`, `isStationaryRandomMeasure_of_isMaternClusterProcess`, `toReal_contactProb_ball_eq_exp_integral_inter`, `isReducedPalmKernel_matern`, `toReal_one_sub_maternReducedPalm_voidProb_ball`, `maternLaw_nonvacuity_witness`.
* **Contact distance distribution (Theorem 1, Eq. (2); Section III Special Cases, Eq. (3); Theorem 2, Eqs. (4)–(5); Theorem 3; Section III-B)**: `contactCDF`, `contactProb_ball_eq_contactCDF`, `contactCDF_eq_split`, `contactCDF_one`, `contactCDF_two`, `contactCDF_le_contactUpperBound1`, `contactLowerBound1_le_contactCDF`, `contactCDF_le_contactUpperBound2`, `contactLowerBound2_le_contactCDF`, `tendsto_contactCDF_nhdsGT_zero`, `tendsto_contactCDF_atTop`.
* **Nearest-neighbor distance distribution (Theorem 4, Eq. (6); Corollary 1, Eq. (7); Theorem 5; Section IV, `405-408`)**: `nndCDF`, `toReal_one_sub_maternReducedPalm_voidProb_ball_eq_nndCDF`, `nndCDF_eq_of_two_mul_lt`, `nndCDF_le_nndUpperBound1`, `nndLowerBound1_le_nndCDF`, `erratum_secondNndUpperBound_formula_false`, `nndCDF_le_nndUpperBound2`.
* **PDFs (Appendix F, Eq. (16), `738-788`)**: `contactPDF`, `nndPDF`, `hasDerivAt_contactCDF`, `hasDerivAt_nndCDF`, `nndPDF_eq_of_two_mul_lt`, `integral_Ioi_contactPDF`, `integral_Ioi_nndPDF`, `contactPDF_scaling`, `nndPDF_scaling`.
* **Scaling invariance & goodness metrics (Appendix E, Eq. (15), `627-681`)**: `contactCDF_scaling`, `contactUpperBound1_scaling`, `contactLowerBound1_scaling`, `contactUpperBound2_scaling`, `contactLowerBound2_scaling`, `nndCDF_scaling`, `nndUpperBound1_scaling`, `nndLowerBound1_scaling`, `nndUpperBound2_scaling`, `isCdf_cdfZeroExt_contactCDF`, `isCdf_cdfZeroExt_nndCDF`, `ksDistOnNonneg_eq_kolmogorovSmirnovDist`, `ksDistContactUpper_reparam`, `iSup_ksDistContactUpper_eq`, `avgDevContactUpper_le_ksDist`, `klDivDensity_eq_toReal_klDiv`, `klDivDensity_nonneg`, `klDivDensity_contactPDF_self`, `klDivDensity_exp_pos_witness`.

## Empirical Plots and Discussion

Section V (`Conclusions`, `Arxiv_version_1.tex:417-421`), the numerical evaluation paragraphs in Appendix E (`683-736`), and the numerical plot figures (Figures 1 and 3–7) present simulation curves and wireless deployment commentary rather than mathematical theorems; Figure 2 in Appendix B illustrates the geometric bounding construction formalized in [`BallIntersection.lean`](Papers/arxiv_1909_11422/BallIntersection.lean).

## Formalization Notes

This section records statement discrepancies and proof-prose typos observed while formalizing Kaushlendra Pandey, Harpreet S. Dhillon, and Abhishek K. Gupta, *"On the Contact and Nearest-Neighbor Distance Distributions for the $n$-Dimensional Matérn Cluster Process"* (`Arxiv_version_1.tex`, `arXiv:1909.11422v3`). All counterexample theorems and repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Mean Number of Daughter Points (`Arxiv_version_1.tex:205`, Section II)

- **Compiled source statement (`Arxiv_version_1.tex:205`, `arXiv:1909.11422v3`)**:
  > *"Note that the average number of points in each daughter PP $\Phi_{(i),\mathrm{d}}$ is $m = \lambda_{\mathrm{d}} \pi r_{\mathrm{d}}^2$."*
- **Discrepancy**: For an $n$-dimensional Matérn cluster process ($n \ge 1$) whose daughter process is a Poisson point process of intensity $\lambda_{\mathrm{d}}$ on the $n$-dimensional ball $\mathcal{B}(\mathbf{o}, r_{\mathrm{d}}) \subset \mathbb{R}^n$, the mean number of daughter points is $m = \lambda_{\mathrm{d}} v_n r_{\mathrm{d}}^n$, where $v_n$ is the unit $n$-ball volume (`Metric.unitBallVolume n`). The printed expression $\lambda_{\mathrm{d}} \pi r_{\mathrm{d}}^2$ specializes to $n = 2$.
- **Formal counterexample and non-vacuity witness (`Papers/arxiv_1909_11422/MaternCluster.lean`)**:
  - `Papers.arxiv_1909_11422.erratum_meanDaughterCount_two_dim_formula_false` proves at $n = 3$, $\lambda_{\mathrm{d}} = 1$, $r_{\mathrm{d}} = 1$ that `(maternDaughterIntensity 3 1 1 Set.univ).toReal = 4 * Real.pi / 3 ≠ 1 * Real.pi * 1 ^ 2`.
  - `Papers.arxiv_1909_11422.maternLaw_nonvacuity_witness` confirms that the standing Matérn cluster process hypotheses are jointly inhabited (on the canonical 2-D unit process `maternLaw 2 1 1 1`).
- **Repair**: `Papers.arxiv_1909_11422.meanDaughterCount n lamD rd := lamD * Metric.unitBallVolume n * rd ^ n` (`toReal_maternDaughterIntensity_univ`), used consistently across all downstream results (including `nndCDF_eq_of_two_mul_lt`, `nndUpperBound1`, `nndLowerBound1`, `nndPDF_eq_of_two_mul_lt`, and Appendix E scaling).

### 2. Second Nearest-Neighbor CDF Upper Bound (`Arxiv_version_1.tex:405-408`, Section IV)

- **Compiled source statement (`Arxiv_version_1.tex:405-408`, `arXiv:1909.11422v3`)**:
  > *"Another upper bound over $F_{R_{\mathrm{N}}}(r)$ can be obtained as $\overline{\overline{F_{R_{\mathrm{N}}}}}(r) = 1 - (1 - \overline{F_{R_{\mathrm{C}}}}(r))\bigl(1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}\bigr)$."*
- **Discrepancy**: Because $\mathcal{A}(r, r_{\mathrm{d}}, x) \le v_n \beta^n(r)$ on $[0, r_{\mathrm{d}}]$, the integrand satisfies $e^{-\lambda_{\mathrm{d}} \mathcal{A}(r, r_{\mathrm{d}}, x)} \ge e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$, so $\frac{n}{r_{\mathrm{d}}^n} \int_0^{r_{\mathrm{d}}} e^{-\lambda_{\mathrm{d}} \mathcal{A}(r, r_{\mathrm{d}}, x)} x^{n-1}\,\mathrm{d}x \ge e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$. Multiplying by $1 - F_{R_{\mathrm{C}}}(r) \ge 1 - \overline{F_{R_{\mathrm{C}}}}(r)$ yields a valid upper bound when the second factor is $e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$. Replacing that factor by $1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$ drops the expression strictly below the repaired upper bound `nndUpperBound2` whenever $\lambda_{\mathrm{d}} v_n \beta^n(r) > \ln 2$, and drops strictly below $F_{R_{\mathrm{N}}}(r)$ precisely when $(1 - F_{R_{\mathrm{C}}}(r)) \frac{n}{r_{\mathrm{d}}^n} \int_0^{r_{\mathrm{d}}} e^{-\lambda_{\mathrm{d}} \mathcal{A}(r, r_{\mathrm{d}}, x)} x^{n-1}\,\mathrm{d}x < (1 - \overline{F_{R_{\mathrm{C}}}}(r))(1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)})$. In particular, in dimension $n = 1$ with $r \ge 2 r_{\mathrm{d}}$ (where $\overline{F_{R_{\mathrm{C}}}}(r) = F_{R_{\mathrm{C}}}(r)$ and the integral factor simplifies to $e^{-m}$ with $m = 2 \lambda_{\mathrm{d}} r_{\mathrm{d}}$), the printed formula falls strictly below $F_{R_{\mathrm{N}}}(r)$ whenever $m > \ln 2$.
- **Formal counterexample (`Papers/arxiv_1909_11422/NearestNeighbor.lean`)**:
  - `Papers.arxiv_1909_11422.erratum_secondNndUpperBound_formula_false` proves at $n = 1$, $\lambda_{\mathrm{p}} = 1$, $\lambda_{\mathrm{d}} = 1$, $r_{\mathrm{d}} = 1$, $r = 3$ (satisfying all standing positivity hypotheses $1 \le n$, $0 < \lambda_{\mathrm{p}}, \lambda_{\mathrm{d}}, r_{\mathrm{d}}, r$, with $r \ge 2 r_{\mathrm{d}}$ and $m = 2 > \ln 2$) that `nndUpperBound2PaperFormula 1 1 1 1 3 < nndCDF 1 1 1 1 3`, refuting universal validity of the printed formula.
- **Repair**: `Papers.arxiv_1909_11422.nndUpperBound2` replaces $1 - e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$ by $e^{-\lambda_{\mathrm{d}} v_n \beta^n(r)}$; `nndCDF_le_nndUpperBound2` proves `nndCDF n lamP lamD rd r ≤ nndUpperBound2 n lamP lamD rd r` for all $1 \le n$, $0 \le \lambda_{\mathrm{p}}, r$, and $0 < \lambda_{\mathrm{d}}, r_{\mathrm{d}}$; and `nndUpperBound2_scaling` proves its Appendix E scaling invariance.

### 3. Minor Typographic Notes in Proof Prose and Appendix E/F Displays

The following minor typographic slips appear inside proof sketches or subscript annotations in `Arxiv_version_1.tex` while leaving all theorem statements intact:

- `Arxiv_version_1.tex:336-339` (Theorem 3 proof sketch): writes $v_n \lambda_{\mathrm{d}} \beta^n(r)\mathbbm{1}(r + r_{\mathrm{d}} \le x)$ instead of $v_n \beta^n(r)\mathbbm{1}(x \le r + r_{\mathrm{d}})$; Theorem 3 itself holds verbatim (`contactCDF_le_contactUpperBound2`, `contactLowerBound2_le_contactCDF`).
- `Arxiv_version_1.tex:491` (Appendix B): writes $(-1)^{n-k}/k!$ in the intermediate display, corrected to $(-1)^{n-1-k}/k!$ in Theorem 2 (Eq. (4), line 278) and Theorem 5 (line 390).
- `Arxiv_version_1.tex:501` (Appendix B): writes the inscribed ball center coordinate as $(r + r_{\mathrm{d}} - x)/2$ rather than $(r - r_{\mathrm{d}} + x)/2$; its radius $(r + r_{\mathrm{d}} - x)/2$ and resulting lower bound $\mathcal{A}(r, r_{\mathrm{d}}, x) \ge v_n (r + r_{\mathrm{d}} - x)^n / 2^n$ (`ballInterVol_ge_inscribedBall`) are unaffected.
- `Arxiv_version_1.tex:507-517` (Appendix B): drops a factor of $2^n$ in the intermediate substitution step $\lambda_{\mathrm{d}} v_n (r + r_{\mathrm{d}} - x)^n = y$ before restoring the exact coefficient in Theorem 2 (Eq. (5), line 301).
- `Arxiv_version_1.tex:619-621` (Appendix D): writes $b(r) = r_{\mathrm{d}}$ instead of $r + r_{\mathrm{d}}$ and $\gamma((i+1)/n - 1, \cdot)$ instead of $\gamma((i+1)/n, \cdot)$ prior to the exact expressions in lines 622–623 and Theorem 5 (lines 396–397).
- `Arxiv_version_1.tex:676-679` (Appendix E, Metric (C) K-L distance): swaps the overline/underline PDF annotations relative to the `U`/`L` subscripts in the four displayed equations ($D^{\mathrm{K-L}}_{C,U}, D^{\mathrm{K-L}}_{N,U}$ with $\underline{f}$, and $D^{\mathrm{K-L}}_{C,L}, D^{\mathrm{K-L}}_{N,L}$ with $\overline{f}$); `klDivContactUpperPDF`, `klDivContactLowerPDF`, `klDivNNDUpperPDF`, and `klDivNNDLowerPDF` formalize lines 676–679 verbatim.
- `Arxiv_version_1.tex:746` (Appendix F): omits $\mathrm{d}x$ inside the derivative bracket before displaying it in lines 749–758.
