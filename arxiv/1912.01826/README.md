# Rings and Subrings of Continuous Functions with Countable Range (`arXiv:1912.01826v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rings and subrings of continuous functions with countable range* by Sudip
Kumar Acharyya, Rakesh Bharati, and A. Deb Ray (`arXiv:1912.01826v1`).

## Formalization Notes

### 1. Joint Continuity of Scalar Multiplication in the $m_c$-Topology (Section 3, Line 176)

- **Source location**: `main.tex`, Section 3, Notation (line 176),
  in *Rings and subrings of continuous functions with countable range* (`arXiv:1912.01826v1`).
- **Note**: The paper states that $C_c(X)$ equipped with the $m_c$-topology is a
  topological ring as well as a topological vector space over $\mathbb{R}$ without assuming
  pseudocompactness of $X$. While $(C_c(X), m_c)$ is always a topological ring and scalar
  multiplication $f \mapsto r \cdot f$ is continuous for each fixed $r \in \mathbb{R}$, joint
  continuity of $(r, f) \mapsto r \cdot f$ on $\mathbb{R} \times C_c(X)$ fails whenever $X$ is not
  pseudocompact (just as in the classical $m$-topology on $C(X)$; see Gillman and Jerison,
  *Rings of Continuous Functions*, 2M.6). Specifically, if $f \in C_c(X)$ is unbounded, no basic
  neighborhood $M(0, u)$ (such as $u = 1$) can contain $r \cdot f$ for all sufficiently small
  $r \neq 0$.
- **Counterexample in Lean**: `Papers.arxiv_1912_01826.not_continuousSMul_mcTopology_nat` in
  `Papers/arxiv_1912_01826/McTopology.lean` proves on the zero-dimensional Hausdorff space
  $X = \mathbb{N}$ (with the discrete topology) that
  `¬ @ContinuousSMul ℝ (countableRangeSubring ℕ) _ _ (mcTopology ℕ)`.
- **Amended statements in Lean**:
  - `Papers.arxiv_1912_01826.continuous_const_smul_mcTopology`
    (`Papers/arxiv_1912_01826/McTopology.lean`): for any topological space $X$ and any fixed
    $r \in \mathbb{R}$, the map $f \mapsto r \cdot f$ is continuous in `mcTopology X`.
  - `Papers.arxiv_1912_01826.continuousSMul_mcTopology_of_isPseudocompact`
    (`Papers/arxiv_1912_01826/McTopology.lean`): when $X$ is pseudocompact,
    `@ContinuousSMul ℝ (countableRangeSubring X) _ _ (mcTopology X)` holds, so $(C_c(X), m_c)$ is
    a topological vector space over $\mathbb{R}$.

## Source & Attribution

- **Title**: *Rings and subrings of continuous functions with countable range*
- **Author(s)**: Sudip Kumar Acharyya, Rakesh Bharati, A. Deb Ray
- **Copyright**: Copyright © 2019 Sudip Kumar Acharyya, Rakesh Bharati, A. Deb Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1912.01826v1 (`arXiv:1912.01826v1`); arXiv math.GN (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, and mathematical remark in Sections 1–7 of
`main.tex` (`arXiv:1912.01826v1`) is formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
additional axioms. All declarations in `Papers/arxiv_1912_01826/` live inside
`namespace Papers.arxiv_1912_01826` and are stated on canonical `Mathlib` and `PaperLib`
carriers (`ContinuousMap`, `Subring`, `Ideal`, `PrimeSpectrum`, `MaximalSpectrum`,
`TopologicalSpace.HausdorffCompactification`, `TopologicalSpace.CompactificationClass`,
`StoneCech`, `TopologicalSpace.IsPSpace`, `TopologicalSpace.IsAlmostPSpace`,
`TopologicalSpace.IsPseudocompact`, `TopologicalSpace.ClosedSetIdeal`, `Ideal.IsZIdeal`,
`Ideal.IsZZeroIdeal`, and `Ring.IsVonNeumannRegular`).

## Module Map

| Source section | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Sections 1–2 (foundations) | `Papers/arxiv_1912_01826/Defs.lean` | $C_c(X)$ (`countableRangeSubring`), $C_c^*(X)$ (`countableBoundedSubring`), $\Sigma_c(X)$ (`IsCountableIntermediateRing`), absolute convexity and lattice order (Theorem 3.15), idempotent multiple splitting (Theorem 2.6), Gelfand property and Hausdorffness of $\mathrm{Max}(A)$ (Theorem 2.1), and countable-range zero sets $\mathcal{Z}_c(X)$ (`countableZeroSets`). |
| Section 2 | `Papers/arxiv_1912_01826/StructureSpace.lean` | Fixed maximal ideals $M_{A,x}$, the dense topological embedding $\psi_A : X \to \mathrm{Max}(A)$ (Theorem 2.2), the $C$-extension property and Banaschewski compactification $\beta_0 X$, equivalence of $\mathrm{Max}(A)$ with $\beta_0 X$ for all $A \in \Sigma_c(X)$, and equivalence with $\beta X$ for strongly zero-dimensional $X$ (Theorem 2.7). |
| Section 3 | `Papers/arxiv_1912_01826/McTopology.lean` | The $m_c$-topology (`mcTopology`) on $C_c(X)$, topological ring structure, closedness of maximal ideals (Theorem 3.2), Gelfand--Kolmogoroff indexing $M_c^p$ on $\beta_0 X$, cluster locus $Q_c(I)$ (Theorems 3.4--3.6), $m_c$-closure of ideals equal to maximal-ideal hulls (Theorems 3.7--3.8, Corollary 3.9), characterization of $P$-spaces (Theorem 3.10), annihilator, Kist minimal-prime, and von Neumann regular $z^\circ$-ideal theorems (Theorems 3.11--3.12, Remark 3.13, Theorem 3.14), and uniqueness of $C_c(X)$ among von Neumann regular intermediate rings (Theorems 3.16--3.17). |
| Section 4 | `Papers/arxiv_1912_01826/AlmostPSpace.lean` | Zero divisors and annihilator inclusions via zero-set interiors (Theorems 4.1--4.3), equivalence of $z$-ideals and $z_c$-ideals in $C_c(X)$ (Theorem 4.5), compact-$G_\delta$ separation by $\mathcal{Z}_c(X)$ (Theorem 4.6), almost $P$-points and almost $P$-spaces (Theorem 4.8, Corollary 4.9), $z^\circ$-ideal characterization of almost $P$-spaces (Theorem 4.10), and uniqueness of $C_c(X)$ in $\Sigma_c(X)$ on almost $P$-spaces (Theorems 4.11--4.12). |
| Section 5 | `Papers/arxiv_1912_01826/PseudocompactTopology.lean` | Equivalence of pseudocompactness with $C_c(X) = C_c^*(X)$, the $U_c$-topology (`ucTopology`) on $C_c(X)$ and four-way equivalence of pseudocompactness with topological ring, topological vector space, and open-unit properties of $(C_c(X), U_c)$ (Theorem 5.2), and coincidence of the relative $m_c$-topology on $C_c^*(X)$ with the uniform norm topology if and only if $X$ is pseudocompact (Theorem 5.3). |
| Section 6 | `Papers/arxiv_1912_01826/NoetherianSubrings.lean` | Ideals of closed sets $\Omega(X)$, support and vanishing subrings $C_{\mathcal{P}}(X) \cap C_c(X)$ and $C_\infty^{\mathcal{P}}(X) \cap C_c(X)$, ideals in finite direct products (Lemma 6.2), zero-set basis characterizations of locally $\mathcal{P}$ spaces (Theorem 6.3, Remark 6.5), equivalence of Noetherianness and Artinianness with finiteness of $X$ (Theorem 6.4), and non-Noetherian / non-Artinian theorems for intermediate subrings, compact-support / vanishing subrings, and $\Sigma_c(X)$ on infinite $X$ (Theorems 6.6--6.7). |
| Section 7 | `Papers/arxiv_1912_01826/ZZeroIdeals.lean` | The ideal of closed sets $\mathcal{P}_I^{A_c}$, the representation $I = C_{\mathcal{P}}(X) \cap A$ characterizing $z^\circ$-ideals in $A \in \Sigma_c(X)$ (Theorem 7.1), and identification of $z^\circ$-ideals of $A \in \Sigma_c(X)$ with contractions of $z^\circ$-ideals of $C(X, \mathbb{R})$ (Remark 7.2). |
