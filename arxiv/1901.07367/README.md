# Formalization of arXiv:1901.07367v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the bi-univalent function classes defined via the Tremblay fractional derivative operator and Fibonacci numbers from Sahsene Altinkaya, Samaneh G. Hamidi, Jay M. Jahangiri, and Sibel Yalcin (`arXiv:1901.07367v1`).

## Formalization Notes

- **Remark 4 decimal sign (`main.tex:337`)**: The preprint (`arXiv:1901.07367v1`) prints $\frac{3-\sqrt{5}}{2} \approx -0.38$, whereas $\frac{3-\sqrt{5}}{2} \approx 0.382 > 0$. The formalization states the exact symbolic disc radius `(3 - Real.sqrt 5) / 2` in `injOn_fibGen_ball_goldenConj_sq`.
- **Theorem 10 proof of the second bound on $|a_3|$ (`main.tex:757`)**: In the regime $3|w||\tau| < 4$ (where $w = \gamma \frac{(\rho+1)(\mu+2)}{(\mu+1)(\rho+2)}$), the sign of the coefficient of $|a_2|^2$ at `main.tex:751-756` is negative, so substituting the upper bound `(17)` directly does not yield `main.tex:758-766`. The stated bound itself holds across all parameters and is proved unconditionally via fourth- and fifth-order subordination identities, Parseval's inequality on `Complex.IsSchwarzMap`, and the certified rational box-tree `theoremTwoTree`.

## Source & Attribution

- **Title**: *Inclusion properties for bi-univalent functions of complex order defined by combining of Faber polynomial expansions and Fibonacci numbers*
- **Author(s)**: Sahsene Altinkaya, Samaneh G. Hamidi, Jay M. Jahangiri, Sibel Yalcin
- **Copyright**: Copyright © 2019 Sahsene Altinkaya, Samaneh G. Hamidi, Jay M. Jahangiri, Sibel Yalcin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1901.07367 (`arXiv:1901.07367v1`); arXiv math.CV (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, remarks, theorems, and corollaries in `main.tex` (`arXiv:1901.07367v1`) are formalized and proved in `namespace Papers.arxiv_1901_07367` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or conjecture axioms.

## Module Structure

- `Papers.arxiv_1901_07367` (`Papers/arxiv_1901_07367.lean`): root export module.
- `Papers.arxiv_1901_07367.Fibonacci` (`Papers/arxiv_1901_07367/Fibonacci.lean`):
  - Shell-like Fibonacci generating function `fibGen` ($\widetilde{\mathfrak{p}}(z) = \frac{1 + \tau^2 z^2}{1 - \tau z - \tau^2 z^2}$ with $\tau = \frac{1-\sqrt{5}}{2} = \mathrm{Real.goldenConj}$), recurrence `(5)` (, `fibGenCoeff_add_three`), Fibonacci/Binet formulas (`fibGenCoeff_eq_fib`, `fibGenCoeff_eq_neg_one_pow_add`), Taylor expansion (`hasSum_fibGen`, `taylorCoeffZero_fibGen`), and rational enclosures (`abs_goldenConj_gt`, `abs_goldenConj_lt`).
  - Remark 4 properties: failure of univalence on the unit disc (`not_injOn_fibGen_ball_one`, `fibGen_neg_one_div_two_mul_goldenConj`), symmetry values at $e^{\pm i\arccos(1/4)}$ (`fibGen_exp_I_mul_arccos_quarter`), univalence on $|z| < \frac{3-\sqrt{5}}{2}$ (`injOn_fibGen_ball_goldenConj_sq`), and the golden section relation (`inv_abs_goldenConj_eq`).
- `Papers.arxiv_1901_07367.Defs` (`Papers/arxiv_1901_07367/Defs.lean`):
  - Definition 1 (`fractionalDeriv`, `fractionalIntegral`) and Definition 2 (`tremblayFractionalDeriv`, `tremblayCoeff`, `tremblayOp`, with series equivalence `tremblayFractionalDeriv_eq_tremblayOp` on `Metric.ball 0 1 ∩ Complex.slitPlane` and identity specialization `tremblayOp_one_one_eqOn`).
  - Definitions 3, 5, and 6: the classes `InTremblayFibClass` ($\mathfrak{R}_{\Sigma,\gamma}^{\mu,\rho}(\widetilde{\mathfrak{p}})$), `InComplexOrderFibClass` ($\mathfrak{R}_{\Sigma,\gamma}(\widetilde{\mathfrak{p}})$), and `InBiUnivalentFibClass` ($\mathfrak{R}_{\Sigma}(\widetilde{\mathfrak{p}})$), together with their specialization equivalences.
  - Non-vacuity and negative witnesses: `id_inTremblayFibClass`, `id_inComplexOrderFibClass`, `id_inBiUnivalentFibClass`, a non-trivial bi-univalent witness `exists_ne_zero_biUnivalentGeom_inTremblayFibClass`, and counterexamples `not_inTremblayFibClass_const`, `not_inTremblayFibClass_koebeFun`, `not_inBiUnivalentFibClass_koebeFun`.
- `Papers.arxiv_1901_07367.TheoremOne` (`Papers/arxiv_1901_07367/TheoremOne.lean`):
  - Vanishing lower-coefficient inversion (`taylorCoeffZero_biUnivalentInv_eq_neg_of_lt`) and subordination (`taylorCoeffZero_subord_fibGen_of_lt`), equations `(8)`–`(9)` (–, `tremblayFibClass_eq_n_of_lt`), Theorem 7 (`norm_taylorCoeffZero_le_of_inTremblayFibClass`), Corollary 8 (`norm_taylorCoeffZero_le_of_inComplexOrderFibClass`), and Corollary 9 (`norm_taylorCoeffZero_le_of_inBiUnivalentFibClass`).
- `Papers.arxiv_1901_07367.TheoremTwoBoxTree` (`Papers/arxiv_1901_07367/TheoremTwoBoxTree.lean`), `TheoremTwoRealBounds` (`Papers/arxiv_1901_07367/TheoremTwoRealBounds.lean`), & `TheoremTwoCert` (`Papers/arxiv_1901_07367/TheoremTwoCert.lean`):
  - Computable rational interval subdivision verifier (`BoxTree`, `ProofWitness`, `checkLeaf`, `checkTree`) with soundness proof (`checkTree_sound`) and kernel-decided certificate (`theoremTwoTree`, `checkTree_theoremTwoTree`) closing the fifth-order Parseval/Cauchy–Schwarz inequality for Theorem 10.
- `Papers.arxiv_1901_07367.TheoremTwo` (`Papers/arxiv_1901_07367/TheoremTwo.lean`):
  - Equations `(10)`–`(16)` and `(18)` (–, ; `tremblayFibClass_coeff_equations_two_three`), Theorem 10 bounds on $|a_2|$ and $|a_3|$ (`norm_taylorCoeffZero_two_le_of_inTremblayFibClass`, `norm_taylorCoeffZero_three_le_of_inTremblayFibClass`), Corollary 11 (`norm_taylorCoeffZero_two_le_of_inComplexOrderFibClass`, `norm_taylorCoeffZero_three_le_of_inComplexOrderFibClass`), and Corollary 12 (`norm_taylorCoeffZero_two_le_of_inBiUnivalentFibClass`, `norm_taylorCoeffZero_three_le_of_inBiUnivalentFibClass`).

Analytical prerequisites for $H^2(\mathbb{D})$ Parseval coefficient bounds on `Complex.IsSchwarzMap`, fourth-order composition Taylor coefficients, and fifth-order inverse Taylor coefficients are shared in `PaperLib.Analysis.UnivalentFunctions.SchwarzParseval`.
