# Formalization of *A new proof of Legendre's theorem on the Diophantine equation $ax^2+by^2+cz^2=0$* (`arXiv:1912.11750`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingbo Liu and Bruce McOsker's proof of Legendre's theorem on diagonal ternary Diophantine equations $a x^2 + b y^2 + c z^2 = 0$ via the Hasse invariant, the Hasse–Minkowski principle over $\mathbb{Q}$, and the Jacobi symbol, together with the conic examples of Section 4.

## Source & Attribution

- **Title**: *A new proof of Legendre's theorem on the Diophantine equation $ax^2+by^2+cz^2=0$*
- **Author(s)**: Jingbo Liu, Bruce McOsker
- **Copyright**: Copyright © 2019 Jingbo Liu, Bruce McOsker (retained under CC BY 4.0).
- **Source**: [arXiv:1912.11750](https://arxiv.org/abs/1912.11750) (`https://arxiv.org/abs/1912.11750`, `arXiv:1912.11750v5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete and unconditional**: All mathematical claims in `main.tex` (`arXiv:1912.11750v5`, Sections 1–4) are formalized without `sorry` or extra hypotheses.

## Formalization Notes

- **Dyadic characterizations across arbitrary signs (`LocalGlobal.lean`)**: Section 3 of `main.tex` writes out the $p = 2$ Jacobi-symbol sign calculation explicitly for $a < 0$, $b < 0$, $c > 0$ and notes that the remaining sign combinations are analogous. To establish sufficiency for all sign combinations uniformly, the formalization isolates general-$a,b,c$ characterizations of $p = 2$ solvability (`hasseInvariant_two_of_odd_iff`, `lemma_odd`, `IsEvenExceptional`, `hasseInvariant_two_of_even_eq`, `hasseInvariant_two_of_even_iff`, and `lemma_even`).
- **Affine vs. projective solvability in Example 4.1 (`LegendreTheorem.lean`)**: Completing squares turns $3 X^2 - 12 X Y + 17 Y^2 + 18 X - 56 Y + 45 = 0$ into $3 x^2 + 5 y^2 - 2 z^2 = 0$ upon substituting $X/Z$ and $Y/Z$. In `example_4_1_rat_conic`, dehomogenization to an affine rational point $(X, Y) \in \mathbb{Q}^2$ additionally proves $z \neq 0$ automatically since $3 x^2 + 5 y^2 = 0$ has no nonzero rational solution.

## Source Correspondence

| Source Location (`main.tex`) | Description | Lean Module | Key Declarations (`Papers.arxiv_1912_11750.*`) |
|:--- |:--- |:--- |:--- |
| Section 1 (lines 136–142) | Square-factor and common-factor reductions | `LegendreTheorem.lean` | `exists_nonzero_int_sol_sq_factor`, `exists_nonzero_int_sol_common_factor` |
| Section 1, Theorem 1.1 & Eq. (1.3) (lines 147–154) | Legendre's theorem over $\mathbb{Z}$ and $\mathbb{Q}$ | `LegendreTheorem.lean` | `legendre_theorem`, `legendre_theorem_rat` |
| Section 2 & Eq. (2.1) (lines 180–189) | Integer Hilbert symbol $(m, n)_p$ and Hasse invariant $S_p(f)$ | `HasseInvariant.lean` | `intHilbertSymbol`, `hasseInvariant`, `hasseInvariant_eq_iff_exists_padic_sol`, `hasseInvariant_eq_iff_not_anisotropic` |
| Section 2, Lemma 2.1 `(1-a)`–`(1-c)` (lines 194–203) | Symmetry, squares, self-symbol, bimultiplicativity | `HasseInvariant.lean` | `intHilbertSymbol_comm`, `intHilbertSymbol_sq_right`, `intHilbertSymbol_self`, `intHilbertSymbol_mul_right`, `intHilbertSymbol_mul_left` |
| Section 2, Lemma 2.2 `(2-a)`–`(2-b)` (lines 206–215) | Odd-prime unit and Legendre-symbol evaluations | `HasseInvariant.lean` | `intHilbertSymbol_eq_one_of_odd_prime`, `intHilbertSymbol_prime_right_of_odd_prime` |
| Section 2, Lemma 2.3 `(3-a)`–`(3-b)` (lines 218–230) | Dyadic Hilbert symbols $(m, n)_2$ and $(m, 2)_2$ | `HasseInvariant.lean` | `intHilbertSymbol_two_of_odd_eq_ite`, `intHilbertSymbol_two_of_odd_eq_negOnePow`, `intHilbertSymbol_two_right_eq_ite`, `intHilbertSymbol_two_right_eq_negOnePow` |
| Section 2 & Eq. (2.2) (lines 233–237) | Prime-factorization formula for Jacobi symbol | `JacobiSymbol.lean` | `jacobiSym_eq_prod_primeFactors` |
| Section 2, Lemma 2.4 `(4-a)`–`(4-e)` (lines 242–255) | Value dichotomy, congruence invariance, multiplicativity, supplementary laws, reciprocity | `JacobiSymbol.lean` | `jacobiSym_eq_one_or_neg_one_of_isCoprime`, `jacobiSym_eq_zero_of_not_isCoprime`, `jacobiSym_eq_of_modEq`, `jacobiSym_mul_left`, `jacobiSym_mul_right`, `jacobiSym_neg_one_eq`, `jacobiSym_two_eq`, `jacobiSym_mul_comm_odd`, `jacobiSym_eq_one_of_modEq_sq` |
| Section 3 (lines 260–367) | Hasse–Minkowski reduction, real & odd-prime solvability, dyadic characterizations, necessity & sufficiency | `LocalGlobal.lean`, `LegendreTheorem.lean` | `ternaryDiagForm`, `exists_nonzero_int_sol_iff_rat`, `ternary_hasse_minkowski`, `exists_nonzero_real_sol_of_not_all_same_sign`, `hasseInvariant_odd_prime_eq_one`, `hasseInvariant_two_of_odd_iff`, `IsEvenExceptional`, `hasseInvariant_two_of_even_eq`, `hasseInvariant_two_of_even_iff`, `lemma_odd`, `lemma_even`, `not_all_same_sign_of_exists_nonzero_int_sol`, `exists_pairwise_coprime_int_sol`, `quad_residue_of_exists_nonzero_int_sol`, `legendre_theorem` |
| Section 4, Example 4.1 (lines 376–400) | Rational points on $3X^2 - 12XY + 17Y^2 + 18X - 56Y + 45 = 0$ | `LegendreTheorem.lean` | `example_4_1_rat_conic` |
| Section 4, Example 4.2 (lines 403–427) | No rational point on $3X^2 + 6XY - 2Y^2 - 18X - 48Y - 17 = 0$ | `LegendreTheorem.lean` | `example_4_2_rat_conic` |

## Build & Verification

From the repository root (with `PaperLib` available):

```bash
lake build --no-ansi -q \
  Papers.arxiv_1912_11750.JacobiSymbol \
  Papers.arxiv_1912_11750.HasseInvariant \
  Papers.arxiv_1912_11750.LocalGlobal \
  Papers.arxiv_1912_11750.LegendreTheorem
lake exe runLinter --no-build \
  Papers.arxiv_1912_11750.JacobiSymbol \
  Papers.arxiv_1912_11750.HasseInvariant \
  Papers.arxiv_1912_11750.LocalGlobal \
  Papers.arxiv_1912_11750.LegendreTheorem
lake exe axioms --module Papers.arxiv_1912_11750.LegendreTheorem
```
