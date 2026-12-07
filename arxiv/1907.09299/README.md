# Thresholds for Low Regularity Solutions to Wave Equations with Structural Damping (`arXiv:1907.09299v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tomonori Fukushima, Ryo Ikehata, and Hironori Michihisa, *Thresholds for low regularity solutions to wave equations with structural damping*, `main.tex` (`arXiv:1907.09299v1`), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero external megatheorems or open-conjecture assumptions.

All theorems are proved for genuine mild solutions $u \in C([0, \infty); H^1(\mathbb{R}^n)) \cap C^1([0, \infty); L^2(\mathbb{R}^n))$ (`IsDampedWaveSolution`) of the Cauchy problem $u_{tt} - \Delta u + \Delta^2 u_t = 0$. Two repairable source-manuscript discrepancies are documented in `## Formalization Notes` below: (1) the omitted $(2\pi)^{-n/2}$ Fourier normalization prefactor in $m[f]^k(\xi)$ (`main.tex:393` vs. `main.tex:194`), for which both the Fourier-normalized theorems and explicit multidimensional Gaussian / odd-coordinate-Gaussian counterexamples to the unnormalized literals are proved; and (2) the starting index and $e^{\lambda_2 t}$ sign in the high-frequency Taylor identity for $E_1$ (`main.tex:1880, 1885`), for which both the corrected identity and a counterexample to the literal formula are proved.

## Formalization Notes

Source: Tomonori Fukushima, Ryo Ikehata, Hironori Michihisa, *Thresholds for low regularity solutions to wave equations with structural damping*, `main.tex` (`arXiv:1907.09299v1`, submitted `2019-07-22`; published in *Journal of Mathematical Analysis and Applications* (2021), DOI `https://doi.org/10.1016/j.jmaa.2020.124669`).

All counterexamples and corrected theorems below are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted $(2\pi)^{-n/2}$ Fourier Normalization Factor in $m[f]^k(\xi)$

- **Location**: `main.tex:393–402` (definition of $m[f]^k(\xi)$ in Section 3) relative to `main.tex:194–198` (Section 2, Item 4), affecting:
  - Theorem 4.1 (Eq. (4.1)–(4.2), `main.tex:499–522`)
  - Theorem 4.2 (Eq. (4.4)–(4.5), `main.tex:675–706`)
  - Theorem 4.4 (`main.tex:747–773`)
  - Theorem 4.5 (`main.tex:775–858`)
  - Theorem 4.7 parts (ii) and (iii) (`main.tex:967–1008`)
  - Remark 5.1 (`main.tex:1836–1864`)
  - Theorems 6.2–6.3 (`main.tex:2309–2335` and `main.tex:2337–2397`)
  - Lemma 7.2 (Eq. (7.3), `main.tex:2427–2445`)
- **Note**: Section 2, Item 4 defines the unitary Fourier transform $\hat{f}(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} e^{-ix\cdot\xi} f(x)\,dx$, whereas Section 3 defines $m[f]^k(\xi)$ without the $(2\pi)^{-n/2}$ factor (and Lemma 7.2 writes $M_\alpha(f)$ on the same unnormalized convention). Consequently, `B_j^k` and `A_j^k` built from unnormalized `m[f]^k` (as well as the explicit leading low-frequency terms written out in Theorems 4.4, 4.5, 4.7(ii)–(iii), and Theorems 6.2–6.3) differ from the true Fourier-side expansion of `E_j \hat{u}_j` by the factor $(2\pi)^{n/2}$, leaving an uncancelled leading discrepancy of order $t^{-n/8+1/4}$ (for $E_1$ and mild solutions) or $t^{-n/8}$ (for $E_0$). Furthermore, in Theorem 4.5 (`main.tex:780–807`) and Theorem 6.3 (`main.tex:2341–2368`), omitting $(2\pi)^{-n/2}$ inflates the explicit lower-bound quadratic form by $(2\pi)^{n/2}$, which exceeds the true asymptotic norm when the subtracted low-frequency profiles vanish.
- **Counterexamples**: Proved in `NormalizationCounterexamples.lean` and `NormalizationLowerCounterexamples.lean` on genuine multidimensional Gaussian (`gaussianLp`) and $3$-dimensional odd coordinate-weighted Gaussian (`coordGaussianLp 3 0`, where $\int u_0 = 0$ and $u_1 = 0$) mild solutions satisfying all standing Sobolev and weighted-$L^1$ hypotheses:
  - Kernel limits and upper bounds (`n ≥ 1`): `Papers.arxiv_1907_09299.not_tendsto_waveKernel₀_sub_lowFreqProfileARaw₀`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_waveKernel₀_upper`, `Papers.arxiv_1907_09299.not_tendsto_waveKernel₁_sub_lowFreqProfileARaw₁`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_waveKernel₁_upper`.
  - Low-frequency and global solution upper bounds: `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_lowFreq_first_upper`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_lowFreq_second_upper`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_global_critical_upper`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_global_supercritical_upper`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_highFreqSub_first_upper`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_highFreqSub_second_upper`.
  - Explicit second-order lower-bound constants ($n = 3$): `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_lowFreq_second_lower`, `Papers.arxiv_1907_09299.exists_counterexample_unnormalized_highFreqSub_second_lower`.
- **Amended formalization**: `Moments.lean` (`momentPoly`, `norm_bochnerFourier_sub_sum_momentPoly_le`), `LowFreqProfiles.lean` (`lowFreqProfileB₀`, `lowFreqProfileB₁`, `lowFreqProfileA₀`, `lowFreqProfileA₁`), and all corresponding asymptotic theorems in `LowFreqAsymptotics.lean`, `OptimalLowFreq.lean`, `OptimalLowFreqSecond.lean`, `GlobalThresholds.lean`, and `Applications.lean` restore the $(2\pi)^{-n/2}$ Fourier normalization prefactor consistent with Section 2, Item 4 (`bochnerPlancherelReal`). Note that in Remark 5.1 (`main.tex:1836–1864`), `OptimalLowFreqSecond.lean` proves both the normalized inequality `eventually_l2_closedBall_lowFreqProfileB₁_two_add_B₀_one_sq_ge_fin_one` (with prefactor $(2\pi)^{-1}$) and the raw identity `eventually_l2_closedBall_lowFreqProfileBRaw₁_two_add_BRaw₀_one_sq_ge_fin_one` for the profile $B_{1,\mathrm{raw}}^2 + B_{0,\mathrm{raw}}^1$ alone.

### 2. Index and Sign Discrepancy in the $E_1$ High-Frequency Taylor Identity

- **Location**: `main.tex:1880, 1885` (proof of Theorem 4.6).
- **Note**: For $j \in \mathbb{N}_0$ and $|\xi| \ge \sqrt{2}$, the proof of Theorem 4.6 writes
  $$E_1(t, \xi) - \sum_{p=1}^j \mathcal{H}_1^p(t, \xi) = \frac{1}{(j+1)!} \frac{\partial^{j+1} H_1}{\partial b^{j+1}}(t, \xi, \theta|\xi|^{-6}) \cdot \frac{1}{|\xi|^{6j+6}} + \frac{e^{\lambda_2 t}}{\sqrt{|\xi|^8 - 4|\xi|^2}},$$
  omitting the $p = 0$ term $\mathcal{H}_1^0(t, \xi)$ from the subtracted sum and writing `+` in front of $e^{\lambda_2 t} / \sqrt{|\xi|^8 - 4|\xi|^2}$ instead of `-` (since $E_1(t,\xi) = H_1(t,\xi,|\xi|^{-6}) - e^{\lambda_2 t}/\sqrt{|\xi|^8 - 4|\xi|^2}$ from the definitions of $\lambda_1, \lambda_2$, $E_1$, and $H_1$ at `main.tex:254–259, 307–316, 348–356`). For $j = 0$, $t = 1/100 > 0$, and $\|\xi\| = 2 \ge \sqrt{2}$, the left-hand side is $E_1(t, \xi) \le 1/100$, whereas the right-hand side exceeds $1/32$ for all $\theta \in [0, 1]$.
- **Counterexample**: `Papers.arxiv_1907_09299.not_exists_taylor_highFreqTerm₁_uncorrected` in `NormalizationCounterexamples.lean`.
- **Amended formalization**: `Papers.arxiv_1907_09299.waveKernel₁_sub_sum_highFreqTerm₁` in `HighFreqProfiles.lean` sums $p$ over `0..j` (`Finset.range (j + 1)`) and subtracts `Real.exp (dampedCharRoot₂ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)`, from which Theorem 4.6 (`l2_highFreq_mildSol_sub_highFreqProfileC_le` in `HighFreqAsymptotics.lean`) follows.

## Source & Attribution

- **Title**: *Thresholds for low regularity solutions to wave equations with structural damping*
- **Author(s)**: Tomonori Fukushima, Ryo Ikehata, Hironori Michihisa
- **Copyright**: Copyright © 2019, 2021 Tomonori Fukushima, Ryo Ikehata, Hironori Michihisa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.09299 (`arXiv:1907.09299v1`, submitted `2019-07-22`); DOI: https://doi.org/10.1016/j.jmaa.2020.124669; *Journal of Mathematical Analysis and Applications* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & Carriers**: Every declaration for the paper resides inside `namespace Papers.arxiv_1907_09299`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Lp`, `bochnerPlancherelEquiv`, `MeasureTheory.Lp.MemHomSobolev`, `TemperedDistribution.realSobolevSubmodule`, `TauCeti.PDE.MemWeightedL1`, `MeasureTheory.bochnerFourierTaylorTerm`, and `Measure.toSphere` polar integration).
- **Joint Non-Vacuity**: Standing Sobolev and weighted-$L^1$ hypotheses, positive initial-data norms, and non-vanishing zeroth-, first-, and second-order spatial moments are jointly witnessed in every dimension by multidimensional Gaussians and odd coordinate-weighted Gaussians (`gaussianLp`, `coordGaussianLp`, `exists_isDampedWaveSolution_gaussian`, `exists_isDampedWaveSolution_pos_moments`).

## Module Map & Source Correspondence

| Module | Source Coverage | Key Lean Declarations |
|:--- |:--- |:--- |
| `Spaces.lean` | §2 Items 4, 7 | `MemL1Weighted`, `l1WeightedNorm`, `bochnerPlancherelReal`, `abs_integral_le_l1WeightedNorm` |
| `SobolevSpaces.lean` | §2 Item 6 | `MemSobolevPaper`, `sobolevNorm`, `RealSobolevSpace`, `sobolevNorm_mono` |
| `InitialData.lean` | §2 Item 8 | `dataNormI`, `gaussianLp`, `exists_memSobolevPaper_memL1Weighted_pos`, `exists_dataNormI_pos` |
| `WaveKernels.lean` | §3 (Eq. (3.1)) | `dampedCharDiscr`, `dampedCharRoot₁`, `dampedCharRoot₂`, `waveKernel₀`, `waveKernel₁`, `waveFourierSol` |
| `Moments.lean` | §3 (lines 393–402), §7 Lemma 7.2 (Eq. (7.3)) | `momentPoly`, `momentPolyRaw`, `norm_bochnerFourier_sub_sum_momentPoly_le` |
| `LowFreqProfiles.lean` | §3 (lines 319–431), §5 (Eq. (5.3)) | `lowFreqPhi`, `lowFreqAux₀`/`₁`, `lowFreqTerm₀`/`₁`, `lowFreqProfileB₀`/`₁`, `lowFreqProfileA₀`/`₁` (+ `*Raw*`) |
| `HighFreqProfiles.lean` | §3 (lines 339–492), §4 Rem. 4.2(2), §5 (`1874–1888`) | `highFreqPsi`, `highFreqAux₀`/`₁`, `highFreqTerm₀`/`₁`, `waveKernel₁_sub_sum_highFreqTerm₁`, `highFreqProfileD`, `highFreqProfileC`, `exists_highFreqProfileD_ne_zero_of_{even,odd}` |
| `AppendixBounds.lean` | §7 Lemma 7.1 (Eq. (7.1)–(7.2)) | `setIntegral_closedBall_radial`, `l2_closedBall_rpow_mul_exp_neg_le`, `rpow_neg_mul_exp_neg_div_sq_le`, `integral_compl_ball_exp_neg_fourth_le` |
| `AppendixSymmetry.lean` | §5 radial isotropy & Riemann–Lebesgue | `integral_closedBall_prod_pow_radial_eq_zero`, `integral_closedBall_sq_coord_radial_eq`, `eventually_integral_closedBall_radial_mul_{sin,cos}_sq_ge` |
| `AppendixOscillatory.lean` | §7 Lemmas 7.3–7.5 (Eq. (7.4)–(7.6)) | `exists_bounds_integral_closedBall_exp_mul_sin_sq_div_norm_sq_{fin_one,fin_two,of_three_le}`, `integral_exp_mul_sin_sq_div_norm_sq_le` |
| `MildSolution.lean` | §1 (Eq. (1.1)–(1.2)) | `IsDampedWaveSolution`, `waveFourierLp`, `mildWaveSol`, `memSobolevPaper_mildWaveSol` |
| `MildSolutionExistence.lean` | §1 & §3 existence | `isDampedWaveSolution_mildWaveSol` |
| `MildSolutionUniqueness.lean` | §1 & §3 uniqueness & non-vacuity | `isDampedWaveSolution_eq_mildWaveSol`, `existsUnique_isDampedWaveSolution`, `bochnerPlancherelReal_ae_of_isDampedWaveSolution`, `exists_isDampedWaveSolution_gaussian` |
| `HighFreqAsymptotics.lean` | §4 Thm. 4.6 (Eq. (4.6)), Rem. 4.2(1)–(2) | `highFreqProfileCLp`, `l2_highFreq_mildSol_sub_highFreqProfileC_le`, `exists_highFreqProfileC_ne_of_ne`, `l2_midShell_mildSol_le` |
| `LowFreqAsymptotics.lean` | §4 Thms. 4.1–4.2 (Eq. (4.1)–(4.5)), §5 Lemma 5.1 (Eq. (5.1)–(5.2)) | `l2_closedBall_waveKernel₀_sub_sum_lowFreqTerm₀_le`, `l2_closedBall_waveKernel₁_sub_sum_lowFreqTerm₁_le`, `l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀_le`, `tendsto_l2_closedBall_waveKernel₀_bochnerFourier_sub_lowFreqProfileA₀`, `l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁_le`, `tendsto_l2_closedBall_waveKernel₁_bochnerFourier_sub_lowFreqProfileA₁` |
| `OptimalLowFreq.lean` | §4 Thms. 4.3–4.4 | `exists_bounds_l2_closedBall_mildSol_{fin_one,fin_two,of_three_le}`, `exists_bounds_l2_closedBall_mildSol_sub_lowFreqProfileA₁_zero`, `exists_bounds_l2_closedBall_mildSol_sub_leading` |
| `OptimalLowFreqSecond.lean` | §4 Thm. 4.5, Rem. 4.1, §5 Rem. 5.1 | `lowFreqConstC₁`/`₂`/`₃`, `secondOrderMomentQuad`, `secondOrderMomentQuad_nonneg`, `secondOrderMomentQuad_eq_zero_iff`, `exists_upper_and_explicit_lower_l2_closedBall_mildSol_{sub_,}secondOrder`, `eventually_l2_closedBall_lowFreqProfileB₁_two_add_B₀_one_sq_ge_fin_one` |
| `GlobalThresholds.lean` | §4 Thm. 4.7, Cor. 4.1 | `l2_mildSol_sub_highFreq_subcritical_{veryLow,mid}_le`, `l2_mildSol_sub_both_critical_le`, `l2_mildSol_sub_lowFreq_supercritical_{near,high}_le`, `norm_mildSol_le_of_{le,ge}_threshold*` |
| `GaussianMoments.lean` | Non-vacuity witnesses | `coordGaussianLp`, `exists_isDampedWaveSolution_pos_moments` |
| `NormalizationCounterexamples.lean` | Formalization notes disproofs (upper bounds, limits, $E_1$ identity) | `not_tendsto_waveKernel₀_sub_lowFreqProfileARaw₀`, `not_tendsto_waveKernel₁_sub_lowFreqProfileARaw₁`, `exists_counterexample_unnormalized_*_upper`, `not_exists_taylor_highFreqTerm₁_uncorrected` |
| `NormalizationLowerCounterexamples.lean` | Formalization notes disproofs (explicit lower bounds) | `exists_counterexample_unnormalized_lowFreq_second_lower`, `exists_counterexample_unnormalized_highFreqSub_second_lower` |
| `Applications.lean` | §6 Thm. 6.1, Rem. 6.1, Thms. 6.2–6.3 | `exists_bounds_l2_mildSol_sub_highFreqProfileC_of_three_le`, `exists_bounds_norm_mildSol_of_ge_threshold_of_three_le`, `exists_bounds_l2_mildSol_sub_highFreqProfileC_{zero_of_seven_to_eighteen,one_of_nineteen_to_thirty}`, `exists_bounds_l2_mildSol_sub_{lowFreqProfileA₁_zero,leading}_sub_highFreqProfileC`, `exists_upper_and_explicit_lower_l2_mildSol_{sub_,}secondOrder_sub_highFreqProfileC` |

## Upstream Horizon Addition

- `PaperLib/Analysis/Fourier/MomentRemainder.lean`: general $L^{1,\gamma}(\mathbb{R}^n)$ Bochner–Fourier Taylor polynomials `MeasureTheory.bochnerFourierTaylorTerm`, `MeasureTheory.bochnerFourierTaylorPoly`, multi-index moments `MeasureTheory.bochnerFourierMultiMoment`, and the pointwise remainder estimate `MeasureTheory.norm_bochnerFourier_sub_bochnerFourierTaylorPoly_le`.
