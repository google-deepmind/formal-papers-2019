# Invertibility of Generalized g-Frame Multipliers in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of **M. Abolghasemi, Y. Tolooei, and Z. Moosavianfard**, *Invertibility of generalized g-frame multipliers in Hilbert spaces* (`arXiv:1906.07065v1`).

## Formalization Notes

The notes below record mathematical statement and formula discrepancies encountered while formalizing M. Abolghasemi, Y. Tolooei, and Z. Moosavianfard, *Invertibility of generalized g-frame multipliers in Hilbert spaces* (`arXiv:1906.07065v1`, `main.tex`). Every item below is accompanied by a Lean counterexample constructed on separable Hilbert spaces over $\mathbb{C}$ indexed by subsets of $\mathbb{Z}$ — satisfying all standing and local assumptions of `arXiv:1906.07065v1` — together with the corresponding amended statement proved in `Papers/arxiv_1906_07065/`.

---

### 1. Section 2 Introductory Remark (`main.tex` lines 199–205)

- **Compiled source (`arXiv:1906.07065v1`)**: States that for given g-frames $\Lambda$ and $\Gamma$ there always exist infinitely many non-injective operators $U \in B(\ell^2(\oplus_{i \in I} \mathcal{K}_i))$ such that $M_{U, \Lambda, \Gamma} = T_\Lambda U T_\Gamma^*$ is invertible, via $U := T_\Lambda^* S_\Lambda^{-1} S_\Gamma^{-1} T_\Gamma + P_{\ker(T_\Lambda)} R$ for $R \in B(\ell^2(\oplus_{i \in I} \mathcal{K}_i))$.
- **Note**: The formula $M_{U, \Lambda, \Gamma} = I_{\mathcal{H}}$ holds for all g-frames $\Lambda, \Gamma$ and all $R$, whereas producing infinitely many non-injective operators $U$ requires both synthesis kernels $\ker(T_\Lambda)$ and $\ker(T_\Gamma)$ to be nontrivial (i.e. neither $\Lambda$ nor $\Gamma$ is a g-Riesz basis; compare Theorem 2.4(2)(a)–(b)). Indeed, if $\ker(T_\Gamma) = \{0\}$ then $T_\Gamma^*$ is bijective, so every $U$ with $M_{U, \Lambda, \Gamma}$ invertible is injective (`injective_of_isUnit_gMultiplierCLM_of_ker_eq_bot`); and if $\ker(T_\Lambda) = \{0\}$ then $P_{\ker(T_\Lambda)} = 0$, so $R \mapsto T_\Lambda^* S_\Lambda^{-1} S_\Gamma^{-1} T_\Gamma + P_{\ker(T_\Lambda)} R$ is constant (`subsingleton_range_kerPerturbedInvSymbol_of_ker_eq_bot`).
- **Counterexample**: `Papers.arxiv_1906_07065.exists_counterexample_intro_kerPerturbedInvSymbol` in [`Preliminaries.lean`](Papers/arxiv_1906_07065/Preliminaries.lean) (on $\mathcal{H} = \mathbb{C}$ indexed by $\{0\} \subset \mathbb{Z}$ with $\mathcal{K}_0 = \mathbb{C}$ and Parseval g-frames $\Lambda_0 = \Gamma_0 = I_{\mathbb{C}}$).
- **Amended statements**: `gMultiplierCLM_kerPerturbedInvSymbol` and `isUnit_gMultiplierCLM_kerPerturbedInvSymbol` hold unconditionally for all g-frames $\Lambda, \Gamma$, and `exists_infinite_nonInjective_kerPerturbedInvSymbol` proves the infinite non-injective family under `[Nontrivial H]`, `ker(T_Λ) ≠ ⊥`, and `ker(T_Γ) ≠ ⊥`.

---

### 2. Proposition 2.1(1) (, Eq. , `main.tex` lines 219–242)

- **Compiled source (`arXiv:1906.07065v1`)**: Assumes only that $\Lambda$ is a g-Bessel sequence, writes $S_\Lambda^{-1}$ in Eq. (2.1) ($u_i \Gamma_i = \Lambda_i S_\Lambda^{-1} T + \pi_i \Phi$), and states the kernel condition on line 227 as $T_U \Phi = 0$ (whereas the proof on line 240 uses $T_\Lambda \Phi = 0$).
- **Note**: When $\Lambda$ is a g-Bessel sequence that does not satisfy the lower g-frame condition (for instance $\Lambda_0(z_0, z_1) = z_0$, $\Lambda_1 = \Lambda_2 = 0$ on $\mathcal{H} = \mathbb{C}^2$ with $I = \{0, 1, 2\} \subset \mathbb{Z}$ and $\mathcal{K}_i = \mathbb{C}$), the frame operator $S_\Lambda$ is not invertible on $\mathcal{H}$ and no g-Bessel sequence $\Gamma$ yields an invertible multiplier $M_{U, \Lambda, \Gamma} = T_\Lambda U T_\Gamma^*$ because $\mathrm{ran}\, T_\Lambda \subsetneq \mathcal{H}$.
- **Counterexample**: `Papers.arxiv_1906_07065.exists_counterexample_prop21_gBessel_not_gFrame` in [`Invertibility.lean`](Papers/arxiv_1906_07065/Invertibility.lean).
- **Amended statements**: Assuming `IsGFrame Λ` and `(gSynthesisCLM Λ).comp Φ = 0` ($T_\Lambda \Phi = 0$) yields the exact characterization both for general bounded symbols (`isUnit_gMultiplierCLM_iff_exists_ker_decomp`) and for block-diagonal symbols (`isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists`).

---

### 3. Proposition 2.1(2) (, `main.tex` lines 228–233 and 244–279)

- **Compiled source (`arXiv:1906.07065v1`)**: For a g-frame $\Lambda$ and bounded diagonal symbol $U = \mathrm{diag}\{u_i\}_{i \in I}$, states that $\Gamma$ participates in an invertible generalized multiplier $M_{U, \Lambda, \Gamma} = T$ for which the analysis operator $T_{U\Gamma}^*$ attains minimal operator norm if and only if $u_i \Gamma_i = \Lambda_i S_\Lambda^{-1} T$ ($i \in I$), claiming in the proof (lines 246 and 274–277) that $\|T_{U\Gamma_0}^*\|^2 = (\widetilde{A}_\Lambda \|T^{-1}\|^2)^{-1}$ via $\inf\{B : \|T^* x\|^2 \leq B \|T_\Lambda^* x\|^2\} = \inf\{B : \|x\|^2 \leq B \|T^{-1}\|^2 \|T_\Lambda^* x\|^2\}$.
- **Note**:
  1. The inequality $\|x\| \leq \|T^{-1}\| \|T^* x\|$ on line 262 is not an equality unless $T$ is a scalar multiple of an isometry, and even when $T = I_{\mathcal{H}}$ the operator norm $\|T_\Lambda^* S_\Lambda^{-1}\|^2 = \|S_\Lambda^{-1}\| = \widetilde{A}_\Lambda^{-1}$ leaves slack along eigenvectors of $S_\Lambda$ with eigenvalues strictly larger than $\widetilde{A}_\Lambda$. Consequently, when $\Lambda$ is non-tight, adding a nonzero perturbation $\Phi$ supported on $\ker(T_\Lambda)$ along a high-frame-eigenvalue direction need not increase the operator norm $\|T_{U\Gamma}^*\|$, so the operator-norm minimizer need not be unique; and when $T$ is anisotropic alongside non-tight $\Lambda$, $\|T_{U\Gamma_0}^*\|^2$ can strictly exceed $(\widetilde{A}_\Lambda \|T^{-1}\|^2)^{-1}$.
  2. In the forward implication of (2), constructing the canonical competitor $\Gamma_{0,i} = u_i^{-1} \Lambda_i S_\Lambda^{-1} T$ (as well as solving $u_i \Gamma_i = \Lambda_i S_\Lambda^{-1} T$ for a g-Bessel sequence $\Gamma$ from a given invertible $T$) requires $U$ to be semi-normalized rather than merely bounded: when some $u_i = 0$ while $\Lambda_i \neq 0$, $u_i \Gamma_i = 0$ cannot equal $\Lambda_i S_\Lambda^{-1} T$ even when $\Gamma$ uniquely minimizes both $\|T_{U\Gamma}^* x\|$ pointwise and $\|T_{U\Gamma}^*\|$ among all g-Bessel realizations of $M_{U, \Lambda, \Gamma}$.
- **Counterexamples**:
  - `Papers.arxiv_1906_07065.exists_counterexample_prop21_part2_norm_and_uniqueness` in [`Invertibility.lean`](Papers/arxiv_1906_07065/Invertibility.lean) constructs g-frames $\Lambda, \Gamma_0, \Gamma_1$ on $\mathbb{C}^2$ indexed by $\{0, 1, 2\} \subset \mathbb{Z}$ with semi-normalized $U = I$ and invertible $T(z_0, z_1) = (2z_0, z_1)$ such that $M_{U, \Lambda, \Gamma_0} = M_{U, \Lambda, \Gamma_1} = T$, $\|T_{U\Gamma_0}^*\|^2 = 4 \neq 1 = (\widetilde{A}_\Lambda \|T^{-1}\|^2)^{-1}$, and $\|T_{U\Gamma_1}^*\| = \|T_{U\Gamma_0}^*\| = 2$ attains the minimum operator norm while $\Gamma_1$ is not of the form $\Lambda_i S_\Lambda^{-1} T'$ for any $T' \in B(\mathcal{H})$.
  - `Papers.arxiv_1906_07065.exists_counterexample_prop21_part2_not_semiNormalized` in [`Invertibility.lean`](Papers/arxiv_1906_07065/Invertibility.lean) constructs a bounded diagonal symbol $u = (1, 0, 0)$ and $2$-tight g-frames $\Lambda = (1, 1, 0)$, $\Gamma = (1, 0, 1)$ on $\mathbb{C}$ over $\{0, 1, 2\} \subset \mathbb{Z}$ such that $M_{U, \Lambda, \Gamma} = I_{\mathbb{C}}$ is invertible and $\Gamma$ attains both pointwise and operator-norm minimality among all g-Bessel realizations, yet no $T \in B(\mathbb{C})$ satisfies $u_i \Gamma_i = \Lambda_i S_\Lambda^{-1} T$ for all $i$.
- **Amended statements**:
  - Universal lower bound: `inv_optimalLowerGFrameBound_le_mul_opNorm_sq` proves $(\widetilde{A}_\Lambda \|M_{U, \Lambda, \Gamma}^{-1}\|^2)^{-1} \leq \|T_{U\Gamma}^*\|^2$ on every nontrivial Hilbert space for any uniformly bounded $u$.
  - Operator-norm infimum attainment and tight-frame formula: `opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor` proves for any uniformly bounded $u$ that $u_i \Gamma_i = \Lambda_i S_\Lambda^{-1} T$ always minimizes $\|T_{U\Gamma}^*\|$ over all g-Bessel partners realizing $T$, with $\|T_{U\Gamma}^*\|^2 = \inf\{B \geq 0 : \forall x,\, \|T^* x\|^2 \leq B \|T_\Lambda^* x\|^2\}$ and $\|T_{U\Gamma}^*\|^2 = \widetilde{A}_\Lambda^{-1} \|T\|^2$ when $\Lambda$ is tight.
  - Sharp uniqueness via pointwise analysis-norm minimality: `pointwise_minNorm_symbolComp_iff` proves that for a g-frame $\Lambda$ and semi-normalized symbol $U$, $M_{U, \Lambda, \Gamma}$ is invertible and $\|T_{U\Gamma}^* x\| \leq \|T_{U\Gamma'}^* x\|$ for all $x \in \mathcal{H}$ and all partners $\Gamma'$ realizing the same multiplier if and only if $u_i \Gamma_i = \Lambda_i S_\Lambda^{-1} T$ for an invertible $T \in B(\mathcal{H})$.

---

### 4. Theorem 2.6 (`main.tex` lines 498–535, Eqs. –)

- **Compiled source (`arXiv:1906.07065v1`)**: For g-frames $\Lambda, \Gamma$ and semi-normalized $U$, asserts the equivalence of:
  1. $M_{U, \Lambda, \Gamma}$ is invertible and the unique dual g-frame $\Gamma^\dagger$ of Theorem 2.5 equals $\widetilde{\Gamma}$;
  2. the optimal upper frame bound of $\Gamma^\dagger$ equals $\widetilde{A}_\Gamma^{-1}$;
  3. $U\Gamma$ and $\Lambda$ are $Q$-equivalent g-frames;
  4. $\|T_{U\Gamma}^*\|^2 = (\widetilde{A}_\Gamma \|Q^{-1}\|^2)^{-1}$.
- **Note**:
  1. In Eq. (2.7) (lines 522–526), the proof writes $\|S_{\Gamma^\dagger}\|_{\mathrm{op}} = \|S_{\widetilde{\Gamma}}\|_{\mathrm{op}} + \sup_{\|x\|=1} \|\Psi x\|^2$. Because the supremum of a sum of two quadratic forms can be strictly smaller than the sum of their suprema when $S_{\widetilde{\Gamma}} = S_\Gamma^{-1}$ is not a scalar multiple of the identity, a nonzero $\Psi$ supported in an eigenspace of $S_\Gamma^{-1}$ with eigenvalue strictly below $\|S_\Gamma^{-1}\| = \widetilde{A}_\Gamma^{-1}$ can preserve $\widetilde{B}_{\Gamma^\dagger} = \widetilde{A}_\Gamma^{-1}$ while $\Gamma^\dagger \neq \widetilde{\Gamma}$. Thus $(2) \Rightarrow (1)$ requires $\Gamma$ to be tight (or $(2)$ to be formulated as pointwise analysis-norm minimality among dual g-frames of $\Gamma$).
  2. By Theorem 2.5 (line 452), $\Gamma^\dagger_i = u_i^* \Lambda_i (M_{U, \Lambda, \Gamma}^*)^{-1}$, whereas $\widetilde{\Gamma}_i = \Gamma_i S_\Gamma^{-1}$. Equality $\Gamma^\dagger = \widetilde{\Gamma}$ therefore corresponds to $Q$-equivalence of $U^*\Lambda := \{u_i^* \Lambda_i\}_{i \in I}$ and $\Gamma$ (with $Q = (M_{U, \Lambda, \Gamma}^*)^{-1} S_\Gamma$), rather than $Q$-equivalence of $U\Gamma = \{u_i \Gamma_i\}_{i \in I}$ and $\Lambda$. For non-unitary diagonal symbols $U$ (e.g. $u = (1, 2)$ on $I = \{0, 1\} \subset \mathbb{Z}$), neither $(1) \Rightarrow (3)$ nor $(3) \Rightarrow (1)$ holds as printed, and condition (4) also fails at $Q = I$.
- **Counterexamples**:
  - `Papers.arxiv_1906_07065.exists_counterexample_thm26_two_not_imp_one` in [`InverseRepresentation.lean`](Papers/arxiv_1906_07065/InverseRepresentation.lean) constructs g-frames $\Lambda, \Gamma$ on $\mathbb{C}^2$ over $\{0, 1, 2\} \subset \mathbb{Z}$ with $U = I$ such that $M_{U, \Lambda, \Gamma}$ is invertible and $\widetilde{B}_{\Gamma^\dagger} = \widetilde{A}_\Gamma^{-1} = 1$, while $\Gamma^\dagger \neq \widetilde{\Gamma}$.
  - `Papers.arxiv_1906_07065.exists_counterexample_thm26_three_swap` in [`InverseRepresentation.lean`](Papers/arxiv_1906_07065/InverseRepresentation.lean) constructs g-frames on $\mathbb{C}$ over $\{0, 1\} \subset \mathbb{Z}$ with $u = (1, 2)$ and tight $\Gamma = (1, 1)$ refuting both directions between $(1)$ and $Q$-equivalence of $U\Gamma$ with $\Lambda$, as well as condition (4) at $Q = I$.
- **Amended statements**:
  - `optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual`: $(1) \Rightarrow (2)$ holds unconditionally on any nontrivial Hilbert space.
  - `multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight`: $(1) \Leftrightarrow (2)$ holds whenever $\Gamma$ is a tight g-frame (via `optimalUpperGFrameBound_dual_eq_add_of_isTightGFrame`).
  - `canonicalDual_inverse_tfae`: establishes the unconditional equivalence between $(1)$, canonical-dual inverse representation across all duals $\Lambda^d$ of $\Lambda$, equivalence of $\{u_i^* \Lambda_i\}_{i \in I}$ and $\Gamma$, and pointwise analysis-norm minimality of $\Gamma^\dagger$ among dual g-frames of $\Gamma$.

---

### 5. Theorem 3.2 Proof & Theorem 3.3 (, `main.tex` lines 586, 630–636)

- **Compiled source (`arXiv:1906.07065v1`)**: Displays the perturbed partner sequence on line 586 (proof of Theorem 3.2) and line 633 (statement of Theorem 3.3) as
  $$\Gamma' := \bigl\{u_i^{-1} \Lambda'_i S_{U\Lambda}^{-1} M_{U, \Lambda, \Gamma} + \pi_i P_{\ker(T_{U\Lambda})} T_\Gamma^*\bigr\}_{i \in I},$$
  and writes $\lambda = \frac{b\sqrt{B_\Gamma}}{a\sqrt{A_\Lambda} - \mu}$ without parentheses in the denominator on line 635 (whereas line 608 in the proof of Theorem 3.2 writes $\lambda = \frac{b\sqrt{B_\Gamma}}{a(\sqrt{A_\Lambda} - \mu)}$).
- **Note**: In the paper's notation $U\Lambda' := \{u_i^* \Lambda'_i\}_{i \in I}$ (defined on line 211), the synthesis calculation on lines 590–601 and 610–614 uses the canonical dual $\widetilde{U\Lambda'}_i = u_i^* \Lambda'_i S_{U\Lambda'}^{-1}$ and the projection $P_{\ker(T_{U\Lambda'})}$ associated with the perturbed g-frame $\Lambda'$, rather than unprimed $U\Lambda$ or $u_i^{-1}$. With unprimed $S_{U\Lambda}^{-1}$ and $P_{\ker(T_{U\Lambda})}$ (even for $U = I$), or with $u_i^{-1}$ in place of $u_i^*$ (even for $\Lambda' = \Lambda$, $\mu = 0$, and $u_i = 2 I$), the resulting sequence $\Gamma'$ does not satisfy $M_{U, \Lambda', \Gamma'} = M_{U, \Lambda, \Gamma}$; likewise, for $0 < a < 1$ and $a\sqrt{A_\Lambda} < \mu < \sqrt{A_\Lambda}$, the unparenthesized denominator $a\sqrt{A_\Lambda} - \mu$ is negative whereas $a(\sqrt{A_\Lambda} - \mu) > 0$.
- **Counterexample**: `Papers.arxiv_1906_07065.exists_counterexample_thm33_display_typos` in [`Perturbation.lean`](Papers/arxiv_1906_07065/Perturbation.lean) verifies all three points on $\mathcal{H} = \mathbb{C}$ indexed by $\{0, 1\} \subset \mathbb{Z}$.
- **Amended statements**: Defining `perturbedPartnerGFrame` via $\widetilde{U\Lambda'}_i M_{U, \Lambda, \Gamma} + \pi_i P_{\ker(T_{U\Lambda'})} T_\Gamma^* = u_i^* \Lambda'_i S_{U\Lambda'}^{-1} M_{U, \Lambda, \Gamma} + \pi_i P_{\ker(T_{U\Lambda'})} T_\Gamma^*$ yields Theorem 3.2 (`exists_isGPerturbation_gMultiplierCLM_eq`, `isGPerturbation_perturbedPartnerGFrame_of_bounds`) and Theorem 3.3 (`perturbedPartnerGFrame_isBestApproximation`, proving membership in $g\mathcal{F}(\mathcal{H})$, exact multiplier preservation, the perturbation bound with $\lambda = \frac{b\sqrt{B_\Gamma}}{a(\sqrt{A_\Lambda} - \mu)}$, and best approximation in synthesis-operator norm).

---

### 6. Minor Routine Typographical Conventions Handled Directly

The following routine notation slips in `arXiv:1906.07065v1` do not alter mathematical truth once typed in Lean and are handled directly in the formalization:

- **Lines 160–162, 167–175, 564–565**: fiber spaces are occasionally written $\mathcal{H}_i$ / $\mathcal{H}_j$ instead of $\mathcal{K}_i$ / $\mathcal{K}_j$; typed uniformly as `K i`.
- **Line 720 & 726 (Theorem 3.4)**: "the dual g-frame $\Lambda^d$" is formalized for any dual g-frame (`IsDualGFramePair Λ Λd`) with upper bound $B_{\Lambda^d}$ (`D` in lines 755–761), and `[Nontrivial H]` is included so that $\|U\| > 0$ (following from condition (2) $\sum_i \|\Lambda_i - u_i^* \Gamma_i\|\,\|\Lambda^d_i\| < 1$ on any nontrivial Hilbert space, proved in `isGFrameWithBounds_and_isUnit_of_dual_perturbation`) makes the lower bound $\frac{(1 - \mu)^2}{\|U\|^2 B_{\Lambda^d}}$ strictly positive; line 761 omits the exponent $2$ on $\|U\|^2$ and $\|T_\Gamma^* f\|^2$ in the final displayed line of the proof, whereas the theorem statement on line 726 has the sharp exponent $\|U\|^2 B_{\Lambda^d}$, which we prove.

## Source & Attribution

- **Title**: *Invertibility of generalized g-frame multipliers in Hilbert spaces*
- **Author(s)**: M. Abolghasemi, Y. Tolooei, Z. Moosavianfard
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1906.07065 (`arXiv:1906.07065v1`, submitted 2019-06-17); arXiv math.FA (2019)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, and theorem in Sections 1–3 of `arXiv:1906.07065v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero unformalized sections. Note that the final paragraph of the introduction (lines 105–106 of `main.tex`) mentions matrix representation and diagonalization on a Hilbert space $\mathcal{U}$, which do not appear as sections or theorem environments in the body of `arXiv:1906.07065v1`.

All paper-specific declarations reside in `namespace Papers.arxiv_1906_07065` over any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), complete Hilbert space `H`, arbitrary index type `ι`, and dependent complete Hilbert fibers `K : ι → Type*` with Hilbert direct sum `lp K 2`:

- Generalized frames (`IsGBesselWithBound`, `IsGBessel`, `IsGFrameWithBounds`, `IsGFrame`, `IsTightGFrame`, `IsGRieszBasisWithBounds`, `IsGRieszBasis`, `IsDualGFramePair`), synthesis/analysis/frame/mixed-frame operators (`gSynthesisCLM`, `gAnalysisCLM`, `gFrameCLM`, `gMixedFrameCLM`), canonical dual g-frames (`canonicalDualGFrame`), and Douglas right-factorization (`ContinuousLinearMap.rightFactorThru`) are reused directly from `PaperLib`.
- Cited external results used in the paper — Douglas's range-factorization theorem, Arefijamaal–Ghasemi's alternate dual g-frame parameterization, and Najati–Faroughi–Rahimi's g-frame perturbation stability theorem — are proved in full under standard Lean axioms.
- Several statement and display-formula discrepancies in Section 2's introductory remark, Proposition 2.1, Theorem 2.6, and Theorem 3.3 of `arXiv:1906.07065v1` are documented with standing-assumption-compliant counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:1906.07065v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_1906_07065`) |
|:--- |:--- |:--- |
| Umbrella re-export | [`Papers/arxiv_1906_07065.lean`](Papers/arxiv_1906_07065/) | Re-exports all four paper modules |
| §1 Preliminaries & §2 introductory remarks (Eqs. 1.1–1.3, lines 115–212) | [`Preliminaries.lean`](Papers/arxiv_1906_07065/Preliminaries.lean) | `isGFrame_iff_isGBessel_and_surjective_gSynthesisCLM`, `gMultiplierCLM`, `lpBlockEntry`, `hasSum_gMultiplierCLM_blocks`, `IsUniformlyBoundedFamily`, `diagSymbolCLM`, `hasSum_gMultiplierCLM_diagSymbolCLM`, `scalarSymbolFamily`, `invSymbolFamily`, `IsSemiNormalizedSymbol`, `isSemiNormalizedSymbol_iff_isUnit_diagSymbolCLM`, `symbolComp`, `isGFrame_of_isUnit_gMultiplierCLM`, `isGFrame_all_of_isUnit_gMultiplierCLM_diagSymbolCLM`, `kerPerturbedInvSymbol`, `exists_infinite_nonInjective_kerPerturbedInvSymbol`, `exists_counterexample_intro_kerPerturbedInvSymbol`, `optimalUpperGFrameBound`, `optimalLowerGFrameBound`, `AreQEquivalentGFrames`, `AreEquivalentGFrames`, `isGRieszBasis_iff_isGBessel_and_bijective_gSynthesisCLM`, `isGRieszBasisWithBounds_iff_isGRieszBasis_and_isGFrameWithBounds` |
| §2 Basic results on invertibility: Props. 2.1–2.3 & Thm. 2.4 (lines 219–431) | [`Invertibility.lean`](Papers/arxiv_1906_07065/Invertibility.lean) | `isUnit_gMultiplierCLM_iff_exists_ker_decomp`, `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists`, `inv_optimalLowerGFrameBound_le_mul_opNorm_sq`, `pointwise_minNorm_symbolComp_iff`, `opNorm_gAnalysisCLM_symbolComp_le_of_eq_canonicalRightFactor`, `isUnit_gMultiplierCLM_diagSymbolCLM_iff_exists_gSynthesisCLM`, `kerGSynthesisEquivOfIsUnitMultiplier`, `rank_ker_gSynthesisCLM_eq_of_isSemiNormalizedSymbol`, `isUnit_gMultiplierCLM_diagSymbolCLM_iff_isGRieszBasis`, `gMultiplierCLM_injective_of_isGRieszBasis`, `isUnit_gMultiplierCLM_diagSymbolCLM_iff_isSemiNormalizedSymbol`, `ringInverse_gMultiplierCLM_diagSymbolCLM_of_isGRieszBasis`, `norm_gMultiplierCLM_bounds_of_isGRieszBasis`, `norm_gMultiplierCLM_bounds_of_isGRieszBasisWithBounds` |
| §2 Inverse representations: Thms. 2.5 & 2.6 (lines 437–535) | [`InverseRepresentation.lean`](Papers/arxiv_1906_07065/InverseRepresentation.lean) | `isDualGFramePair_iff_exists_ker_gSynthesisCLM`, `gFrameCLM_eq_ringInverse_add_adjoint_comp`, `multiplierDualGFrame`, `existsUnique_dualGFrame_ringInverse_gMultiplierCLM`, `optimalUpperGFrameBound_multiplierDualGFrame_eq_of_eq_canonicalDual`, `canonicalDual_inverse_tfae`, `multiplierDualGFrame_eq_canonicalDual_iff_optimalUpper_of_isTight` |
| §3 Perturbation & construction of invertible multipliers: Def. 3.1 & Thms. 3.2–3.4 (lines 548–764) | [`Perturbation.lean`](Papers/arxiv_1906_07065/Perturbation.lean) | `IsGPerturbation`, `IsGPerturbation.isGFrameWithBounds`, `perturbedPartnerGFrame`, `exists_isGPerturbation_gMultiplierCLM_eq`, `perturbedPartnerGFrame_isBestApproximation`, `isGFrameWithBounds_and_isUnit_of_dual_perturbation`, `exists_infiniteDim_multiplier_perturbation_witness` |
