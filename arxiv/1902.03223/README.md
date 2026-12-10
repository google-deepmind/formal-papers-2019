# Robust Streaming PCA

> This formalization is of [arXiv:1902.03223v4](https://arxiv.org/abs/1902.03223v4).
> The source version, attribution, and formalization status are recorded in
> [formalization.yaml](formalization.yaml).

This package formalizes the mathematical core of **Robust Streaming PCA**,
arXiv:1902.03223v4, in Lean 4.36.0. Theorem 1 has an explicit universal
lower-bound constant `1/10000`, including zero drift and zero observation noise.
Theorems 3 and 5 have finite, quantitative formulations for the actual NPM
and Oja iterates, with the full observation model, independent random
initialization, and the true terminal subspace as their target.

The formalization retains integer rounding, finite concentration constants,
conditioning bias, and initialization prefactors that the source suppresses
in asymptotic notation. It also proves counterexamples and corrected statements
for the unguarded form of Lemma 7 and the indexing convention in Lemma 12.
The lower-bound proof repairs the integer-window estimate in Appendix C.
These distinctions are detailed below; a corrected statement is not presented
as a proof of a false original statement.

## Source & Attribution

The source paper is by Daniel Bienstock, Minchan Jeong, Apurv Shukla, and
Se-Young Yun: <https://arxiv.org/abs/1902.03223v4>.
The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
This adapted, AI-generated Lean formalization is licensed under Apache-2.0.
The changes consist of translating mathematical definitions, statements, and
proofs into Lean, and developing the integer-window repair described below.
No endorsement by the original authors is implied. The original paper and
this adaptation are provided without warranties.

All public source declarations are in `Papers.arxiv_1902_03223`. The formalization
uses genuine matrices, singular values, operator norms, probability measures,
matrix square roots, and expected losses. No target-paper result is introduced
as an axiom or as a hypothesis standing in for its own conclusion.

## Verified components

All 88 modules pass the complete Lean/Lake build with zero warnings, the
official native linter, the module-system check, and the transitive axiom
audit. All 913 public source declarations have been checked after elaboration.
The 142 definition, abbreviation, structure, and instance bodies have been
inspected through implementation imports, alongside the compiled v4 manuscript
inventory. The table below records the source correspondence and supporting results.

| Source or supporting result | File and principal declaration |
| :--- | :--- |
| Definition 1: temporal uncertainty and the actual observation model | `Models.lean`, `InTemporalUncertainty`, `PCAParameter` |
| Definition 2: actual risk, worst-case risk, class minimax risk and uniform rate optimality | `Models.lean` and `EstimatorRisk.lean`, `pcaWorstCaseRisk`, `pcaClassMinimaxRisk`, `IsPCARateOptimal`, `IsIidPCARateOptimal` |
| Theorem 1: minimax lower bound in all parameter regimes | `MinimaxLowerBound.lean`, `theoremOne_iid`, `theoremOne` |
| Exact equality of the formal rate with the paper's displayed rate | `MinimaxLowerBound.lean`, `lowerBoundRate_eq_source` |
| Every estimator has an actual adverse parameter, and an explicit positive-risk witness | `MinimaxLowerBound.lean`, `theoremOne_for_estimator`, `theoremOne_nonvacuous_witness` |
| Lemma 2: actual-law uniform block covariance concentration | `NPMBlockBound.lean`, `lemmaTwo` |
| Theorem 3: chosen integer block, actual NPM output, joint probability bound | `NPMTheoremThree.lean`, `theoremThree` |
| NPM finite bound and expected terminal error | `NPMUpperBound.lean`, `theoremThree_finite_failure`; `NPMRisk.lean`, `theoremThree_expectation` |
| Lemma 4: actual Oja products, truncation bias and block drift | `OjaBlockBound.lean`, `exists_pca_oja_block_bound` |
| Theorem 5: chosen integer learning-rate reciprocal and actual terminal Oja output | `OjaTheoremFive.lean`, `theoremFive_balanced` |
| Arbitrary-horizon Oja convergence, including every remaining observation | `OjaSegments.lean`, `exists_pca_oja_all_segments_bound`; `OjaConvergence.lean`, `exists_oja_full_horizon_bound` |
| Lemma 6: projector distance and complementary cross norms | `MatrixPreliminaries.lean`, `projector_distance_eq_cross_norms` |
| Lemma 7 on the covariance domain, with positive perturbation denominator | `SpectralDrift.lean`, `covariance_davisKahan` |
| Lemma 8: Weyl singular-value inequality | `MatrixPreliminaries.lean`, `singularValue_add_le` |
| Lemma 9: rank subadditivity | `MatrixPreliminaries.lean`, `rank_add_le` |
| Lemma 10: actual Gaussian KL for general diagonal spike spectra | `SpikedGaussianKL.lean`, `lemma10_spikedGaussian_klDiv` |
| Definition 3: actual compact Riemannian Grassmannian of dimension `k(p-k)` | `GrassmannModel.lean`, `GrassmannManifold.lean`, `principalSubspace_compactRiemannian` |
| Definitions 4--5: principal angles and exact projector metric | `GrassmannModel.lean` |
| Definition 6: principal rotation with both endpoints and exact distance | `PrincipalRotation.lean`, `exists_principalRotation` |
| Lemma 17(i): exact amplification bound, including the printed decimal 1.4464 | `RatioBounds.lean`, `amplificationGain_lower` |
| Lemma 17(ii–iii): complement and signal ratio comparisons | `RatioBounds.lean`, `complement_ratio_comparison`, `complement_ratio_margin`, `signal_ratio_margin` |
| Lemma 14: all three subspace geometry statements | `SubspaceGeometry.lean` |
| Lemma 15 and Corollary 16: vector amplification and ratio | `PerVectorAmplification.lean` |
| Propositions 18–19: complement and signal amplification | `ComplementAmplification.lean`, `SignalAmplification.lean` |
| Theorem 20: canonical uniform orthonormal initialization and Gaussian product convergence | `UniformInitialization.lean`, `drifting_power_method_uniform`; `DriftingPowerMethod.lean`, `drifting_power_method` |
| Deterministic product bound with actual frame chains | `MatrixEvolution.lean`, `FrameChains.lean`, `ProductContraction.lean` |
| Algorithms 1--2: measurable QR iterations, full-rank Oja updates and product ranges | `Algorithms.lean` |
| Lemma 21: truncation of the actual independent-coordinate observation law | `NoiseInterop.lean` |
| Proposition 11: genuine Haar Grassmannian ball volume, with one positive constant | `GrassmannBallLaw.lean`, `GrassmannBallVolume.lean`, `proposition11` |
| Counterexample to Lemma 12 with only its M alternatives tested | `TsybakovFano.lean`, `lemma12_as_written_counterexample` |
| Corrected reference-inclusive Lemma 12 with all M+1 hypotheses | `TsybakovReference.lean`, `lemma12_corrected` |
| Theorem 13: confidence and denominator forms of matrix Bernstein | `MatrixBernsteinBound.lean` |
| Lemma 22: actual near-identity random matrix-product concentration | `MatrixProductTailBound.lean`, `near_identity_product_failure` |
| Model (1), temporal uncertainty, observation laws, projection loss, randomized minimax risk | `Models.lean` |
| Actual-model independence, moments and covariance-adaptive sub-Gaussian bounds | `ModelMoments.lean`, `SubGaussianModel.lean` |
| Derived matrix second-moment and exponential-tail bounds | `CovarianceMoments.lean`, `CovarianceConcentration.lean` |
| Full-model covariance norm, effective trace and exact block drift | `CovarianceScale.lean` |
| Positive integer block choice, ceiling error and exact reciprocal learning rate | `UpperBoundRates.lean` |
| Finite powered gap, explicit spectral threshold and rounded Oja error budget | `OjaSpectralRates.lean`, `OjaRates.lean` |
| Actual terminal subspace-valued estimators and measurable losses | `NPMOutput.lean`, `OjaOutput.lean` |
| Joint observation/initialization failure bounds and expected bounded loss | `AlgorithmProbability.lean` |
| Nontrivial actual-model NPM instance satisfying all finite hypotheses | `NPMWitness.lean`, `NPMNonvacuity.lean`, `exists_nonvacuous_npm_instance` |
| Nontrivial actual-model Oja instance satisfying all finite hypotheses | `OjaWitness.lean`, `OjaNonvacuity.lean`, `exists_nonvacuous_oja_instance` |
| Infinite rotating signal path with exact positive covariance drift and Gaussian observations | `SyntheticRotation.lean`, `SyntheticRotationGeometry.lean` |
| Positive-noise rotating instances of the balanced NPM probability and expectation theorems | `BalancedRegimeNonvacuity.lean`, `NPMBalancedNonvacuity.lean` |
| Positive-noise rotating instance of the balanced Oja theorem | `OjaBalancedNonvacuity.lean` |
| Correct integer-window count and full finite-sum estimate | `DiscreteWindow.lean`, `fullPath_sum_le` |
| Corrected Gaussian scalar budgets and short-window rate comparison | `LowerBoundRates.lean`, `roundedGaussianBudget_le_tenth`, `shortWindow_rate_comparison` |
| A standardized bounded sub-Gaussian coordinate law with a zero atom | `AtomicNoise.lean` |
| Common-submeasure lower bound for actual Markov-kernel expected risks | `TwoPointLowerBound.lean`, `eighth_edist_le_max_risk_of_common_quarter` |
| Independent atomic PCA observations and a common observation submeasure | `AtomicObservation.lean` |
| Actual rotated signal paths and the resulting short-window minimax bound | `CoordinateRotation.lean`, `AtomicLowerBound.lean` |
| Gaussian admissibility, exact observation laws, KL and Fano reduction | `GaussianNoise.lean`, `GaussianGeometry.lean`, `GaussianLowerBound.lean` |
| Concrete finite packing, padded frames, and terminal paths | `FramePadding.lean`, `PackedFrames.lean`, `RankOnePath.lean`, `TerminalRamp.lean`, `PackedPaths.lean` |
| Complete Gaussian hard families and scalar information budgets | `GaussianHardFamily.lean`, `GaussianBudget.lean` |

`Models.lean` keeps the full spectral uncertainty set; it does not replace
the paper's parameter class by the isotropic subclass. Isotropic signal
matrices are used to construct lower-bound hard families and nonvacuity witnesses;
the general upper bounds retain the full class. The
lower-bound estimator class contains all measurable randomized estimators,
so its lower bound also applies to the paper's streaming estimator subclass.
The noise distribution is explicit rather than suppressed in the notation
for an expectation.

`EstimatorRisk.lean` gives Definition 2's worst-case and class-restricted
minimax risks for actual Markov kernels and the actual observation/loss model.
The unrestricted class agrees exactly with `pcaMinimaxRisk`. Restricting
the class increases its minimax risk, so the proved lower bound transfers
to any specified streaming estimator class. Exact i.i.d. counterparts are
provided as well. The rate-optimality predicates put one positive constant
before the quantifier over `T,p,k,σ,δ,Γ`, with `μ,κ` fixed.
The estimator class is extensional; a machine memory/computational-cost model
and membership proofs for such a model are not claimed.

The sub-Gaussian convention is the usual exponential-square bound
`E exp((Z / κ)^2) ≤ 2`, with integrability recorded explicitly. Under this
convention a standard Gaussian is admissible for `κ² ≥ 8/3`. Numerical
values of a sub-Gaussian parameter depend on its normalization convention;
the paper absorbs such absolute constants into universal constants.

## Formalization Notes

### Theorem 1 and its domain

For `k ≥ 1`, `p > 2k`, `T ≥ 1`, `0 ≤ Γ < δ`, `μ ≥ 1`, `σ ≥ 0`, and
a positive coordinate bound satisfying `κ² ≥ 8/3`, the formal theorem states

$$
 \frac{1}{10000}\min\!\left\{1,
   (\Gamma/\delta)^{1/3}
   \left(\frac{p\sigma^2(\sigma^2+\delta)}{\delta^2}\right)^{1/3}
   +\frac{1}{\sqrt T}
   \left(\frac{p\sigma^2(\sigma^2+\delta)}{\delta^2}\right)^{1/2}
 \right\}
 \leq R^*.
$$

The statement uses `ENNReal.ofReal` to compare this real expression with
the nonnegative extended-real minimax expected loss. All observations are
actual independent draws from covariance-square-root pushforwards. The
loss is the exact operator distance between rank-`k` orthogonal projections.
The theorem already holds for the stricter class in which every coordinate
at every time has one common scalar law. It consequently also holds for
the full independently standardized-coordinate class and for a restricted
streaming estimator class.

The bound on `κ` makes the paper's Gaussian-subclass inclusion precise in
the stated exponential-square convention. For example, `κ = 2` suffices.
It is not legitimate to silently claim Gaussian admissibility for an
arbitrarily small exponential-square bound.

### Integer-window repair

Appendix C defines an integer terminal window using a ceiling, but the
subsequent KL estimate in equation (19) drops the rounding term. The valid
count is

$$
 \min\{T,\lceil a\rceil\}\leq\min\{T,a+1\},\qquad a\geq0.
$$

`DiscreteWindow.lean` proves this inequality and the corresponding bound on
the sum over all observation times. It also proves that a positive window
of length at most one contains one observation when `T ≥ 1`. Thus the
extra observation cannot uniformly be discarded when `0 < a < 1`.

Write `g = Γ/δ` and `b = p σ²(σ²+δ)/δ²`. The desired normalized rate is

$$
 \min\{1,(gb)^{1/3}+\sqrt{b/T}\}.
$$

The verified proof retains both terms in the Gaussian information budget,
proportional to `s³/(gb) + s²/b`. For `b ≥ g²`, choosing a sufficiently
small constant times `min(1,(gb)^(1/3))` controls both terms.
`LowerBoundRates.lean` proves this scalar statement with explicit constants
and the canonical real cube root, together with the stationary budget.

For `b ≤ g²`, the full sub-Gaussian model permits an independent coordinate
law with masses `1/2, 1/4, 1/4` at `0, √2, −√2`. Two paths that agree until
their terminal one-plane rotation share an observation-law component of
mass `1/4`: the two affected raw coordinates are both zero. Their terminal
separation is `g`, so the triangle inequality gives a maximum expected
loss of at least `g/8`. The desired rate is at most `2g` in this regime.
The law, common-measure argument, explicit rotated signal construction,
scalar comparison, and final minimax assembly are all verified.

This is a proof repair within the source's stated distributional class.
It does not identify a Gaussian-only lower bound with the full model.

### Precise geometric and testing conventions

`SpectralDrift.lean` states the Davis--Kahan estimate when both `M` and `M+N`
are positive-semidefinite covariance matrices, using their actual canonical
ordered eigendecompositions. It explicitly requires the perturbation norm to be smaller
than the gap. This gives a positive denominator. It does not silently extend an
eigenvalue-ordered covariance assertion to magnitude-ordered indefinite matrices.
The necessity of the denominator guard is verified even within the positive-definite
domain: `lemma7_unguarded_counterexample` takes `M=N=diag(4,1)`. Both `M` and `M+N`
have genuine top eigenvector bases and a strict positive gap, while the printed
unguarded right side is `-4`.

`GrassmannManifold.lean` identifies the statistical loss's actual projector
carrier with the canonical finite Grassmannian by a homeomorphism preserving
the orthogonal projector. It transports the analytic atlas and smooth
Riemannian metric, proves compactness and nonemptiness for `k ≤ p`, and
computes the chart model's real dimension as `k(p-k)`. The operator-norm
projection distance is not asserted to equal the Riemannian geodesic distance.

The principal rotation handles zero principal angles without division by zero.
Its cross Gram matrix is exactly `diag(cos(θ - φ))`, and the projector distance
is exactly the infinity norm of `sin(θ - φ)`. Individual principal angles are
canonically sorted; an arbitrary vector of componentwise differences describes
their unordered values rather than a fixed sorted order.

The source's Lemma 12 cites the Tsybakov testing bound with a reference `P₀`,
but its preceding minimax definition tests only alternatives `P₁,...,P_M`.
The displayed square-root factor belongs to testing all `M+1` hypotheses.
`lemma12_as_written_counterexample` verifies the indexing issue: for two
alternatives whose laws and reference law are all uniform on two outcomes,
the average KL is zero and the two-hypothesis minimax error is at most `1/2`,
while the displayed right side at `α=1/10000` exceeds `1/2`. The verified
Theorem 1 uses a separate valid finite-family Fano argument and is unaffected.
`TsybakovReference.lean` proves the corrected `M+1` formulation, retaining the
source's exact square-root factor and its average-KL premise. The requisite
individual finiteness and likelihood-ratio integrability are derived in the proof.

`GrassmannBallVolume.lean` proves Proposition 11 using the actual normalized Haar
Grassmannian measure. The constant is explicitly constructed from the Haar block
density and the Euclidean volume of the unit spectral-norm ball. The same positive
constant works for every center and every `0 < r < 1`. Open and closed balls have
the same measure, including the zero-dimensional Grassmannian cases.

### Integer blocks and probabilistic initialization

Theorem 20 is stated for the canonical Haar probability measure on orthonormal
`p × k` frames in `drifting_power_method_uniform`. Its proof uses a genuine
Gaussian matrix drawn independently of the fixed product matrices. The exact
equality between normalized Gaussian initialization and the Haar law is proved,
as is equality of the product output projector before and after normalizing
the initial Gaussian matrix. The reference frames are constructed before
drawing that initialization.
The theorem gives error at most `ε + 6 e β^(-L) τ sqrt(p k)`, with failure probability
at most `1/τ + exp(-p/2)`. The full column rank required for QR normalization is
proved almost surely, including when an individual product factor is singular.
Here `τ` is the initialization confidence parameter; it is distinct from the
integer terminal-window length in the lower-bound proof.

For the upper bounds, the block length is a positive integer obtained by a ceiling.
`UpperBoundRates.lean` retains its additive rounding error. Choosing the Oja learning
rate as the exact reciprocal of that integer makes `ζ B = 1` without treating a
ceiling as an equality. `CovarianceScale.lean` proves the exact within-block drift
bound `(B-1)Γ/2` from the actual finite signal trajectory.

### NPM: explicit finite form of Theorem 3

Let `K,C,D > 0` denote the universal constants in the observation
sub-Gaussian bound and matrix Bernstein inequality. Set

$$
 R=k\mu\delta+p\sigma^2,\quad S=\mu\delta+\sigma^2,\quad
 v=2(K\kappa)^4RS,\quad q=\log(2pT^2),
$$

$$
 M=D\left((K\kappa)^2R+\frac{S}{\log2}\right)\log(\max(T,2)),\qquad
 B=\left\lceil\frac{\sqrt[3]{\Gamma vq}}{\Gamma}\right\rceil.
$$

For `1 ≤ k < p`, `T ≥ 1`, `δ > 0`, `μ ≥ 1`, `κ > 0` and positive drift,
`theoremThree` assumes the explicit numerical conditions

$$
 \Gamma^2\le vq,\quad
 \Gamma^2M^6q^2\le v^4,\quad
 \Gamma vq\le
 \left(\frac{\delta}{16(2C+6)}\right)^3,
$$

the source signal-to-noise condition `δ ≥ (12/17)σ²`, at least one complete
block, and the initialization burn-in stated below. It proves

$$
 \Pr\left[
 d(\operatorname{ran}A_T,\mathrm{NPM})
 \le \frac{(8C+28)\sqrt[3]{\Gamma vq}}{\delta}
       +0.7^{\lfloor T/B\rfloor}\right]
 \ge 1-\frac2T-e^{-p/2}.
$$

The constants are chosen before the dimensions, parameters, trajectory and
noise law. The statement does not assume concentration or a favorable sample
event: those facts are proved from the actual product observation law.
The finite Bernstein constants are retained rather than asserting a numerical
`3.2` for an unspecified normalization of the variance scale.

Theorem 13's effective rank `tr(V)/‖V‖` requires nonzero variance `V`.
The corresponding `exists_matrix_bernstein_average_tail_nonzero` states
the source's effective-rank prefactor on that domain. The variant using
`max(2, intrinsicDim(V))` allows zero variance, with the explicit positive
denominator condition `0 < v + M t`. The confidence-to-tail conversion
has the same guard. The near-identity product tail bounds require `M > 0`,
and the intermediate Oja block bounds retain `δ > 0` and `μ ≥ 1`.
These conditions hold in the applications to the headline theorems.

For fixed `κ`, the displayed variance scale is proportional to `RS` and
`M` is bounded by `R` times logarithmic factors. Thus the Bernstein size
condition has the form `Γ ≲ S²/(R · polylog)`. Since `δ ≤ S` and `S ≤ R`,
it is compatible with the source's small-drift regime
`Γ = tilde-O(δ³/(RS))`, with the logarithmic factors and constants chosen
sufficiently small. The formal theorem uses the explicit inequalities above.

NPM consumes exactly `B * floor(T/B)` observations. Its target remains
`ran(A_T)`: the proof includes the drift from the last consumed observation
to time `T`, bounded by `2BΓ/δ`. The finite theorem
`theoremThree_finite_failure` permits zero drift and zero observation noise
and does not divide by `Γ`. The balanced corollary requires `Γ > 0`.

`theoremThree_expectation` proves an expected-error bound with the same radius
plus `2/T + exp(-p/2)`. The added failure contribution is retained explicitly;
a high-probability statement is not identified with an expectation bound.

### Oja: explicit finite form of Lemma 4 and Theorem 5

Write `a=μδ+σ²` and `R=kμδ+pσ²`. For the source truncation radius
`ρ=κ sqrt(2 log(2pT²))`, the actual law gives a discarded path mass bounded
by `d₀=1/(2pT³)`. The retained finite conditional bias is

$$
 b=2\left(\sqrt{2(K\kappa)^4R^2}\sqrt{d_0}+d_0a\right).
$$

This makes Remark 2's asymptotic bias absorption explicit. The source already
allows nonzero conditional means through its off-diagonal correction; the
formal proof also handles asymmetric standardized coordinate distributions.
It neither assumes that truncation preserves mean zero nor identifies the
conditional second moment with the original covariance.

Set

$$
 M=a(p\rho^2+1)+b,\quad
 w=2e^2M^2\log(pT^2),\quad
 B=\left\lceil\frac{\sqrt[3]{\Gamma w}}{\Gamma}\right\rceil,\quad
 \zeta=1/B.
$$

For the actual finite block, the population gap and noise level are

$$
 g_B=\left(1+\frac{\delta+\sigma^2}{B}\right)^B
       -\left(1+\frac{\sigma^2}{B}\right)^B,\qquad
 n_B=\left(1+\frac{\sigma^2}{B}\right)^B.
$$

The source's lower signal bound gives `g_B` as a lower bound on the actual
powered gap, not necessarily its exact value for a general signal spectrum.
The formalization proves `δ ≤ g_B ≤ δ exp(δ+σ²)` for every positive integer
`B`. With `c=log(29/17)`, the concrete sufficient condition

$$
 \delta>c,\qquad B\ge\frac{c(\delta+\sigma^2)}{\delta-c}
$$

proves `g_B ≥ (12/17)n_B` without replacing finite powers by limits.

The amplification budget is

$$
 \Lambda=e^{a+b}
 \left(2\sqrt{w/B}+3B\Gamma+2b\right).
$$

For `p ≥ 3`, `0 < k < p`, `T ≥ 2`, `κ > 0`, `μ ≥ 1`, `Γ > 0`,
and `δ > log(29/17)`, `theoremFive_balanced` assumes

$$
\begin{gathered}
 \Gamma^2\le w,\quad b\le\sqrt[3]{\Gamma w},\quad
 \Gamma^2w^2\le e^6,\quad
 \Gamma w\le\left(\frac{\delta}{160e^{a+b}}\right)^3,\\
 \Gamma^2\left(\frac{c(\delta+\sigma^2)}{\delta-c}\right)^3\le w,
\end{gathered}
$$

together with at least one complete block and the burn-in below.
These are explicit conditions on the original scalar parameters. They imply
the concentration block-size condition, the finite spectral threshold, and
every common amplification hypothesis. The theorem proves a failure
probability at most `3/T + exp(-p/2)` for error exceeding

$$
 C(a,b,\delta)\frac{\sqrt[3]{\Gamma w}}{\delta}
   +4e^a\,0.7^{\lfloor T/B\rfloor},
 \qquad
 C(a,b,\delta)=4\left[e^a(40e^{a+b}+4)+10e^{a+b}\delta\right].
$$

Under the source's bounded `μ,δ,σ²` regime and the displayed bias condition,
this is the stated cube-root dependence with the logarithms and constants
made finite. The rounding of the exponent changes the source
`0.7^(ζT)` term by a factor of at most `10/7`.

Oja processes all `T` observations, including the final `T % B` observations,
at the same learning rate `1/B`. `OjaSegments.lean` proves concentration for
that suffix jointly with the complete blocks; `OjaSuffixStability.lean`
and `OjaContinuation.lean` transfer the prefix error to the actual terminal
output. The final theorem has no divisibility assumption `B ∣ T`.

### Burn-in and nonvacuity

Both balanced upper bounds absorb the Gaussian prefactor using

$$
 \frac{\log(6eT\sqrt{pk})}
      {\log(0.7\cdot904/625)}
 \le \lfloor T/B\rfloor.
$$

The denominator is positive because the verified gain is at least `904/625`.
Using only `log(6eT sqrt(pk))/log(β)` would make the prefactored tail at most
one; the stronger displayed condition is what absorbs it into `0.7^L`.
This retains the source's logarithmic burn-in order.

Theorem 1 includes a positive-risk numerical instance. The common convergence
theorem includes a joint matrix/probability witness with positive observation
noise and nontrivial error and probability thresholds.
`NPMNonvacuity.lean` and `OjaNonvacuity.lean` also construct actual i.i.d.
standardized noise models and apply their respective finite theorems after
proving that all hypotheses hold simultaneously. The sequence uses `p=3`, `k=1`, a stationary
unit spike, `κ=2`, `σ=0`, `T=n²`, `B=n`, and the allowed drift budget `Γ=n⁻²`.
For every fixed choice of positive universal constants, sufficiently large
`n` gives both error radius and failure bound below `1/2`. Each module
then applies the actual algorithm theorem to obtain probability at least
`1/2` of terminal error at most `1/2`. Neither witness assumes its conclusion.

The balanced theorems have separate witnesses with positive observation noise
and an actual rotating signal. `SyntheticRotation.lean` constructs one infinite
path with a fixed rotation angle per observation,

$$
 \vartheta=\arcsin(\Gamma/\delta),\qquad 0<\Gamma<\delta.
$$

Its first `T` observations form an admissible parameter for every horizon `T`.
The covariance distance between consecutive observations is exactly `Γ`.
This construction keeps `Γ` and `T` independent. The path rotates one signal
direction into an orthogonal ambient direction, leaving the other signal
directions fixed. Its initial ambient frame is the identity. The observation
law is the genuine independent Gaussian model obtained from the covariance
square root, including positive isotropic noise.

`NPMBalancedNonvacuity.lean` and `OjaBalancedNonvacuity.lean` fix
`p=100`, `k=5`, `δ=μ=1`, `κ=2`, and `σ=3/20`. For every fixed choice of the
positive universal constants, they establish all the numerical conditions
simultaneously along the family

$$
 \Gamma=1/n,\qquad T=n^2,
$$

for arbitrarily large integers `n`. The constants are chosen before `n`.
The proofs directly apply the three stated algorithm results, giving:

- `theoremThree`: probability at least `3/4` of terminal NPM error at most `1/4`;
- `theoremThree_expectation`: an integrable NPM loss with expectation below `1/2`;
- `theoremFive_balanced`: probability below `1/4` of terminal Oja error exceeding `1/4`.

The first-to-last observed rotation phase in this family satisfies

$$
 (n^2-1)\arcsin(1/n)\ge n/2\qquad(n\ge2).
$$

Thus the admissible family makes arbitrarily many turns while satisfying the
finite theorem conditions. Repeated rotation does not require the endpoint
projector distance to grow without bound. The choice `Γ=1/n, T=n²` belongs
only to these existence proofs; no `Γ=1/T` condition is added to the model
or to either main theorem. The logarithmic finite-sample conditions remain
part of the theorems, so the witnesses do not assert that every horizon
satisfies those conditions at one fixed positive `Γ`.

### Scope

The proofs use classical reasoning under standard Lean axioms, including
`Classical.choice` for noncomputable choices of orthonormal frames and
auxiliary witnesses.

The source inventory contains six definitions, 22 numbered mathematical
results, two algorithms, two remarks, and six figure environments.
Empirical plots are not presented as mathematical theorems or reproduced
experiments. The two conceptual amplification/frame-chain diagrams correspond
to the geometric and frame-chain modules. Assertions of computational
complexity and empirical performance are outside these kernel proofs.

## Section Map

| Paper section | Formalization location and current scope |
| :--- | :--- |
| Mathematical framework | `Models.lean`, `EstimatorRisk.lean`: genuine model, projection loss, actual kernel risks, i.i.d. subclass, class minimax and uniform rate-optimality definitions |
| Minimax lower bound and Appendix C | `MinimaxLowerBound.lean` and its atomic/Gaussian dependencies: Theorem 1 complete, with integer-window repair |
| Appendix B, matrix preliminaries | `MatrixPreliminaries.lean`, `SpectralDrift.lean`, `SpikedGaussianKL.lean` |
| Appendix B, Grassmann geometry | `GrassmannModel.lean`, `GrassmannManifold.lean`, `PrincipalRotation.lean`, `GrassmannBallLaw.lean`, `GrassmannBallVolume.lean` |
| Appendix C, reference testing | `TsybakovFano.lean` and `TsybakovReference.lean`: source indexing counterexample and corrected theorem |
| Appendix E, one-step amplification | `SubspaceGeometry.lean`, `PerVectorAmplification.lean`, `RatioBounds.lean`, `SignalAmplification.lean`, `ComplementAmplification.lean` |
| Appendix E, probabilistic product convergence | `DriftingPowerMethod.lean`, `UniformInitialization.lean` and their Gaussian/frame-chain dependencies: Theorem 20 for the canonical uniform initial frame |
| Appendices D and G, concentration | `NPMBlockBound.lean`, `OjaBlockBound.lean`, `OjaSegments.lean`: actual-law concentration, with all moment, conditioning and independence inputs derived |
| Algorithm 1 and Appendix F | `NPMTracking.lean`, `NPMConditioned.lean`, `NPMUpperBound.lean`, `NPMTheoremThree.lean`, `NPMRisk.lean` |
| Algorithm 2 and Appendix H | `OjaGrouping.lean`, `OjaTrajectory.lean`, `OjaContinuation.lean`, `OjaConvergence.lean`, `OjaTheoremFive.lean` |
| Remark 1, absolute constants | Explicit universal constants in the finite concentration and upper-bound modules |
| Remark 2, modified conditional parameters | `OjaConditioning.lean`, `OjaTruncationBias.lean`, `OjaRates.lean`: finite bias retained and bounded |
| Conceptual amplification and frame-chain figures | `SubspaceGeometry.lean`, `PerVectorAmplification.lean`, `FrameChains.lean` |
| Synthetic rotation mechanism and positive-noise mathematical instances | `SyntheticRotation.lean`, `SyntheticRotationGeometry.lean`, `NPMBalancedNonvacuity.lean`, `OjaBalancedNonvacuity.lean`: deterministic identity initial frame, exact covariance drift, and actual Gaussian laws |
| Four empirical figure environments and financial experiments | Empirical illustrations, not asserted as formal mathematical results |

## Reproduction

The contribution targets `arxiv/1902.03223` in
<https://github.com/google-deepmind/formal-papers-2019>.
The Lean version is pinned by `lean-toolchain`, and dependency revisions by
`lake-manifest.json`. The PaperLib pin is
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`.

Follow the current hub contribution instructions to restore the matching
prebuilt dependency caches. Do not build Mathlib, TauCeti, or PaperLib from
source. The package modules can then be checked with `lake build`, using
the repository's configured cache service. The final contribution checks
also include the namespace linter, module-system audit, axiom audit,
source-options check, metadata validation, and PR doctor.

The canonical manuscript is linked above. The contribution contains only
the formalization and its documentation; manuscript downloads and dependency
caches are excluded.
