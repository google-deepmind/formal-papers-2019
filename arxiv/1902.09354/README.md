# Centrosymmetric Nonnegative Realization of Spectra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, theorem, corollary, remark, and concrete
example in **Ana I. Julio, Oscar Rojo, and Ricardo L. Soto**, *"Centrosymmetric nonnegative
realization of spectra"*, `arXiv:1902.09354v1` (2019).

All results are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without `sorry`. All paper-specific declarations reside in the
`Papers.arxiv_1902_09354` namespace, built over canonical `Matrix` and `Polynomial` carriers and
the reusable centrosymmetric and nonnegative-spectrum libraries in
`PaperLib.LinearAlgebra.Matrix.Centrosymmetry.{Basic,Spectral}` and
`PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.{RadoPerturbation,PerfectMatrix,ConstRowSum,Suleimanova}`.

## Formalization Notes

### Source Statement Notes and Discrepancies (`arXiv:1902.09354v1`)

This document records minor statement discrepancies observed in the compiled TeX source of
Ana I. Julio, Oscar Rojo, and Ricardo L. Soto, *"Centrosymmetric nonnegative realization of
spectra"*, `arXiv:1902.09354v1` (`main.tex`), together with the
corresponding Lean counterexamples and amended theorems.

---

### 1. Lemma 1.3 (, `main.tex:281–289`, `arXiv:1902.09354v1`) — Diagonal Nonnegativity in the Biconditional

- **Source location**: Section 1, Lemma 1.3 (, `main.tex:281–289`, `arXiv:1902.09354v1`).
- **Note**: Lemma 1.3 states that if `Λ' = {-∑_{i=2}^n λ_i, λ_2, ..., λ_n}` is realizable
  with Perron eigenvalue `-∑_{i=2}^n λ_i`, then for any `λ_1 ≥ -∑_{i=2}^n λ_i`,
  `Λ = {λ_1, λ_2, ..., λ_n}` is the spectrum of an entrywise nonnegative matrix with prescribed
  diagonal entries `ω_1, ..., ω_n` *if and only if* `∑_{i=1}^n ω_i = ∑_{i=1}^n λ_i`. Because every
  diagonal entry of an entrywise nonnegative matrix is nonnegative, the reverse implication also
  requires `0 ≤ ω_i` for each `i = 1, ..., n` (the proof `A = B + e q^T` at `main.tex:295–297`
  implicitly assumes `q = [ω_1, ..., ω_n]^T ≥ 0`).
- **Counterexample**: For `n = 3`, `S = {-1, -1}`, `λ_1 = 3`, and `ω = (2, 0, -1)`, `Λ' = {2, -1, -1}`
  is realized by `[[0, 1, 1], [1, 0, 1], [1, 1, 0]]` with Perron eigenvalue `2 ≤ 3` and
  `ω_1 + ω_2 + ω_3 = 1 = 3 - 1 - 1`, yet no `3 × 3` entrywise nonnegative matrix can have diagonal
  `(2, 0, -1)`. Formalized in `Papers.arxiv_1902_09354.sjc_omega_nonneg_counterexample`
  (`Papers/arxiv_1902_09354/Examples.lean`).
- **Formalized statement**: `Papers.arxiv_1902_09354.sjc_diag_realization_iff`
  (`Papers/arxiv_1902_09354/Preliminaries.lean`) proves the equivalence with
  `(∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = lam₁ + S.sum.re`.

---

### 2. Theorem 2.1 (`main.tex:309–313, 384–388`, `arXiv:1902.09354v1`) — Even Order `n = 2k` (`Odd k`) Without Real Eigenvalues

- **Source location**: Section 2, Theorem 2.1 (`main.tex:309–313`, and Case 1 proof at
  `main.tex:384–388`, `arXiv:1902.09354v1`).
- **Note**: Theorem 2.1 states that any conjugate-symmetric complex list `Λ = Λ̄` of size
  `n ≥ 3` is the spectrum of an `n × n` real centrosymmetric matrix. In Case 1 (`n` even) with `m`
  odd conjugate pairs and `r` even real numbers (`main.tex:384–388`), the proof assigns `(r + 2)/2`
  real numbers to `Λ_1` and `(r - 2)/2` real numbers to `Λ_2`, which requires `r ≥ 2`. When `r = 0`
  and `m` is odd — equivalently, when `n = 2k` with `k` odd (such as `n = 6, 10, ...`) and `Λ`
  contains no real numbers — every `n × n` real centrosymmetric matrix `C` is orthogonally similar
  (by Theorem 1.2 / Cantoni–Butler) to `(A + J B) ⊕ (A - J B)`, where `A + J B` and `A - J B` are
  real `k × k` matrices of odd order `k` and therefore each possess at least one real eigenvalue.
- **Counterexample**: At `n = 6 ≥ 3`, the conjugate-symmetric multiset
  `Λ = {i, -i, i, -i, i, -i}` satisfies `Λ.card = 6` and `Λ.map star = Λ`, yet admits no `6 × 6`
  real centrosymmetric realization. Formalized in
  `Papers.arxiv_1902_09354.thm2_1_even_no_real_counterexample`
  (`Papers/arxiv_1902_09354/RealAndPositive.lean`).
- **Formalized statement**: `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_iff_map_star_eq` and
  `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq`
  (`Papers/arxiv_1902_09354/RealAndPositive.lean`) prove across all `n : ℕ` that `Λ` is the
  spectrum of an `n × n` real centrosymmetric matrix if and only if `Λ.map star = Λ` and
  `∀ k, n = 2 * k → Odd k → ∃ z ∈ Λ, z.im = 0` (which holds unconditionally whenever `Odd n` or
  `4 ∣ n`, proved in `Papers.arxiv_1902_09354.isRealCentrosymSpectrum_of_map_star_eq_of_odd_or_dvd`).

---

### 3. Corollary 3.1 (, `main.tex:839–842`) and Corollary 3.2 (`main.tex:939–945`, `arXiv:1902.09354v1`) — Context Conditions from Surrounding Prose

- **Source location**: Section 3, Corollary 3.1 (, `main.tex:836–842`) and
  Corollary 3.2 (`main.tex:937–945`, `arXiv:1902.09354v1`).
- **Note**: The sentence immediately preceding Corollary 3.1 (`main.tex:836`) specifies
  `r ≥ 2` with `Even r`, and the prose around Corollary 3.2 (`main.tex:762–765, 937, 984`)
  specifies `Odd p` while excluding the anomalous `p = 1, Odd m` case of Theorem 3.3. Inside the
  formal `\begin{corollary}...\end{corollary}` environments (`main.tex:839–842` and
  `main.tex:939–945`), these parity and exclusion hypotheses are not repeated. Setting `r = 1`
  (or `p = 1`) and `m = 1` satisfies every literal condition written inside both corollary
  environments while falling into the non-realizable case of Theorem 3.3.
- **Counterexample**: For `r = 1` (`p = 1`) and `m = 1`, `Λ = {2, -1 + i, -1 - i}` lies in the
  Suleimanova sector (`-1 ± i ∈ F`, `b_1 = 1 > 0`), has Perron root `2`, and is realized by the
  `3 × 3` nonnegative matrix `[[0, 1, 1], [2, 0, 0], [0, 2, 0]]`, yet cannot be realized by any
  `3 × 3` centrosymmetric nonnegative matrix. Formalized in
  `Papers.arxiv_1902_09354.cor3_1_odd_r_counterexample`
  (`Papers/arxiv_1902_09354/Suleimanova.lean`).
- **Amended statements**: `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_even_real`
  includes `2 ≤ r` and `Even r`,
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_odd_real` includes `1 ≤ p`,
  `Odd p`, and `¬ (p = 1 ∧ Odd m)`, and
  `Papers.arxiv_1902_09354.isCentrosymNonnegSpectrum_suleimanova_iff` proves the unified
  necessary and sufficient criterion across all `r ≥ 1` and `m ≥ 0`
  (`Papers/arxiv_1902_09354/Suleimanova.lean`).

## Source & Attribution

- **Title**: *Centrosymmetric nonnegative realization of spectra*
- **Authors**: Ana I. Julio, Oscar Rojo, Ricardo L. Soto (Departamento de Matemáticas,
  Universidad Católica del Norte, Antofagasta, Chile)
- **Source**: [https://arxiv.org/abs/1902.09354](https://arxiv.org/abs/1902.09354)
  (formalized version: `arXiv:1902.09354v1`, submitted 25 February 2019)
- **Public-Domain Dedication / Copyright**: Dedicated to the public domain by the authors under the
  CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (no separate copyright reservation line is
  supplied in the compiled TeX source)
- **Source Paper License**: CC0 1.0 Universal Public Domain Dedication —
  [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/)
  (legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in
  Section 4(b) of the CC0 1.0 Universal legal code
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1902_09354/` (and
  `Papers/arxiv_1902_09354.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from the source preprint `arXiv:1902.09354v1`. No endorsement
  by or affiliation with the original authors is implied.

## Mathematical Scope & Structure

| Paper section (`main.tex`) | Module | Key formalized results |
|:--- |:--- |:--- |
| Section 1 (`main.tex:85–298`) | `Papers/arxiv_1902_09354/Preliminaries.lean` | Spectral predicates `IsRealCentrosymSpectrum`, `IsCentrosymNonnegSpectrum`, `IsCentrosymPosSpectrum`; centrosymmetric closure (`centrosym_inv`, `centrosym_transpose`, `centrosym_linear_comb`, `centrosym_mul`); symmetric Perron eigenvectors (`centrosym_eigenvector_exchange`, `centrosym_exists_symmetric_perronEigenvector`); even/odd block forms (`centrosym_block_even`, `centrosym_block_odd`) and Cantoni–Butler orthogonal reductions (`centrosym_orth_similar_even`, `centrosym_orth_similar_odd_left`, `centrosym_orth_similar_odd_right`, `centrosym_perronRoot_even`, `centrosym_perronRoot_odd`); Brauer's shift (`brauer_spectrum_shift`), Rado's perturbation (`rado_spectrum_perturbation`), and the Soto–Julio–Collao diagonal lemma (`sjc_diag_realization_iff`). |
| Section 2 & Section 3, Part 1 (`main.tex:300–741`) | `Papers/arxiv_1902_09354/RealAndPositive.lean` | Necessary and sufficient condition for real centrosymmetric realizability of conjugate-symmetric spectra (`isRealCentrosymSpectrum_iff_map_star_eq`, `isRealCentrosymSpectrum_of_map_star_eq`, `thm2_1_even_no_real_counterexample`); centrosymmetric nonnegative realization of nonnegative real lists (`isCentrosymNonnegSpectrum_of_real_nonneg`); strictly positive centrosymmetric realization via Hazel Perfect's matrix (`isCentrosymPosSpectrum_of_real_nonneg_strict`, `isCentrosymPosSpectrum_of_real_nonneg_pos`); non-realizability for one real eigenvalue and an odd number of nonreal conjugate pairs (`not_isCentrosymNonnegSpectrum_one_real_odd_pairs`). |
| Section 3, Part 2 (`main.tex:742–992`) | `Papers/arxiv_1902_09354/Suleimanova.lean` | Centrosymmetric Perron shift (`IsCentrosymNonnegSpectrum.perron_shift`); complete characterization of centrosymmetric nonnegative realizability for complex Suleimanova spectra (`isCentrosymNonnegSpectrum_suleimanova_iff`); specializations for two real eigenvalues (`isCentrosymNonnegSpectrum_suleimanova_two_real`), even real counts (`isCentrosymNonnegSpectrum_suleimanova_even_real`), one real eigenvalue with even conjugate pairs (`isCentrosymNonnegSpectrum_suleimanova_one_real_even_pairs`), odd real counts (`isCentrosymNonnegSpectrum_suleimanova_odd_real`), and real Suleimanova lists (`isCentrosymNonnegSpectrum_real_suleimanova`). |
| Section 3, Part 3a (`main.tex:993–1237`) | `Papers/arxiv_1902_09354/Perturbation.lean` | Palindromic diagonal forms (`centrosymEvenDiag`, `centrosymOddDiag`); centrosymmetric Rado perturbation theorems for even and odd `p₀` (`isCentrosymNonnegSpectrum_of_even_partition`, `isCentrosymNonnegSpectrum_of_odd_partition`). |
| Section 3, Part 3b (`main.tex:1252–1500`) | `Papers/arxiv_1902_09354/OrderFour.lean` | Single-negative-eigenvalue real realization (`isCentrosymNonnegSpectrum_of_one_neg_real`); equivalence of the real NIEP and centrosymmetric real NIEP for `n = 4` (`isCentrosymNonnegSpectrum_fin_four_real_iff`); `4 × 4` prescribed-diagonal realizations and Suleimanova equivalences (`exists_centrosymNonneg_fin_four_real_diag`, `exists_centrosymNonneg_fin_four_real_suleimanova_diag_iff`, `exists_centrosymNonneg_fin_four_complex_diag`, `suleimanova_fin_four_complex_bounds`, `exists_centrosymNonneg_fin_four_complex_suleimanova_diag_iff`). |
| Section 4 (`main.tex:1501–1684`) | `Papers/arxiv_1902_09354/Examples.lean` | Concrete `10 × 10` Suleimanova realization (`example4_1Matrix`, `example4_1_spec`), concrete `8 × 8` Rado perturbation realization (`example4_2Matrix`, `example4_2_spec`, `example4_2_via_even_partition`), statement-discrepancy counterexamples, and non-degenerate intended-domain witnesses. |

### Standing Perron-Eigenvalue Convention

In `main.tex:93–97`, the paper adopts the standing convention that whenever a list
`Λ = {λ₁, λ₂, ..., λₙ}` is realizable by a nonnegative matrix `A`, its first listed element `λ₁`
denotes the Perron eigenvalue `ρ(A) = max {|λᵢ| : λᵢ ∈ Λ}`. Where theorem statements rely on this
standing convention (such as `IsCentrosymNonnegSpectrum.perron_shift` and the sub-list realizations
`Γ_k = {ω_k, λ_{k1}, ..., λ_{kp_k}}` in `isCentrosymNonnegSpectrum_of_even_partition` and
`isCentrosymNonnegSpectrum_of_odd_partition`), the dominance condition `∀ z ∈ S, ‖z‖ ≤ ρ` is made
explicit in the Lean signature.

### Statement Discrepancies

Minor statement discrepancies in `arXiv:1902.09354v1` (omitted diagonal nonnegativity in Lemma 1.3,
the real-eigenvalue parity obstruction in Theorem 2.1 when `n = 2m` with `Odd m` and zero real
eigenvalues, and omitted surrounding-prose parity/exclusion hypotheses inside the formal
environments of Corollaries 3.1 and 3.2) are documented with compiling counterexamples and repaired
characterizations in `## Formalization Notes`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1902_09354'
lake exe axioms --module 'Papers.arxiv_1902_09354'
```
