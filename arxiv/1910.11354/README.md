# Additive entanglemement measures cannot be more than asymptotically continuous (`arXiv:1910.11354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrea Coladangelo and Debbie Leung, *Additive entanglemement measures cannot be more than asymptotically continuous* (`arXiv:1910.11354v1`), built on canonical finite-dimensional density-matrix, Schatten `1`-norm (`Matrix.traceNorm`), partial-trace, and von Neumann entropy infrastructure under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Additive entanglemement measures cannot be more than asymptotically continuous*
- **Authors**: Andrea Coladangelo, Debbie Leung
- **Source version**: `arXiv:1910.11354v1` (22 October 2019; submitted 24 October 2019)

## Source & Attribution

- **Title**: *Additive entanglemement measures cannot be more than asymptotically continuous*
- **Author(s)**: Andrea Coladangelo, Debbie Leung
- **Copyright**: Copyright © 2019 Andrea Coladangelo, Debbie Leung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.11354 (`arXiv:1910.11354v1`); arXiv quant-ph (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, intermediate catalyst constructions, trace-norm bounds, and theorems from `main.tex` (`arXiv:1910.11354v1`) are formalized in `Papers.arxiv_1910_11354` with zero `sorry`s and under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with intended-domain instantiations on von Neumann entropy and bipartite entanglement entropy and a sharpness example showing additivity is essential. See `## Formalization Notes` for source notes (`None.`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1910_11354.lean` | Root export module re-exporting all paper modules |
| `Papers/arxiv_1910_11354/Kronecker.lean` | Reindexed Kronecker products, permutation unitaries, `Matrix.traceNorm` multiplicativity, register equivalences |
| `Papers/arxiv_1910_11354/Defs.lean` | `DensityMatrix`, `DensityQuantity`, `IsAsymptoticallyContinuous`, `IsMoreThanAsymptoticallyContinuous`, `IsNonConstant`, `IsTensorAdditive`, `IsPermutationInvariant` |
| `Papers/arxiv_1910_11354/Multipartite.lean` | `PartyPartition`, `MultipartiteState`, `partyCyclicPermUnitary`, `EntanglementMeasure`, `IsEntanglementAdditive`, `IsCyclicPermInvariant`, `IsLocalUnitaryInvariant` |
| `Papers/arxiv_1910_11354/Catalyst.lean` | Embezzling catalyst states `\Gamma`, `\Gamma'`, cyclic conjugation, trace-norm bounds, Theorem 1, von Neumann entropy instantiation, and sharpness |
| `Papers/arxiv_1910_11354/Entanglement.lean` | Multipartite catalyst states, Theorem 2, local-unitary corollary, and bipartite entanglement entropy instantiation |

## Key Formalized Results

| Source Reference | Lean Declaration | Summary |
|:--- |:--- |:--- |
| `main.tex:123-132` | `IsAsymptoticallyContinuous` | Asymptotic continuity of `f : 𝒟(*) → ℝ₊` |
| `main.tex:147-157` | `IsMoreThanAsymptoticallyContinuous` | "More than asymptotic" continuity with `(log d)^α`, `α < 1` |
| `main.tex:191-204` | `not_isMoreThanAsymptoticallyContinuous` | No non-constant additive permutation-invariant quantity is more than asymptotically continuous |
| `main.tex:226-268` | `catalystState`, `shiftedCatalystState`, `registerPermUnitary_conj_tensor_catalystState`, `traceNorm_tensor_shiftedCatalystState_sub_le` | Embezzling catalyst, cyclic permutation `U_\pi (\rho \otimes \Gamma) U_\pi^\dagger = \sigma \otimes \Gamma'`, and `‖\sigma \otimes \Gamma' - \sigma \otimes \Gamma‖₁ ≤ 2 / (n - 1)` |
| `main.tex:323-336` | `entanglement_not_isMoreThanAsymptoticallyContinuous` | Multipartite impossibility theorem for additive, cyclic-permutation-invariant, non-constant entanglement measures |
| `main.tex:341-342` | `entanglement_not_isMoreThanAsymptoticallyContinuous_of_localUnitary` | Impossibility theorem under local unitary invariance |
| `main.tex:135, 182, 351-354` | `vonNeumannEntropyQuantity_not_isMoreThanAsymptoticallyContinuous`, `bipartiteEntanglementEntropy_not_isMoreThanAsymptoticallyContinuous` | Concrete non-vacuity instantiations on von Neumann entropy and bipartite entanglement entropy |
