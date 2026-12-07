# Coefficient and Fekete–Szegö Problem Estimates for Certain Subclasses of Analytic and Bi-Univalent Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled TeX source `main.tex` (`arXiv:1905.08600v1`, submitted 2019-05-21, stopping at `\end{document}`) and are proved under standard Lean axioms.

1. **Real vs. complex parameter $\mu$ in piecewise three-case bounds (`main.tex`, lines 221–241, 269–282, 361–374, 382–393, 396–407)**
   - *Source text*: Lemma 1.2, Theorem 2.1, Corollary 2.1, Corollary 2.2, and Corollary 2.3 state "for any complex number $\mu$" (or $\mu \in \mathbb{C}$), while writing ordered real inequalities such as $\mu \le 0$, $0 \le \mu \le 1$, $\mu \ge 1$, or $\mu \le \delta_1$, $\delta_1 \le \mu \le \delta_2$, $\mu \ge \delta_2$. In particular, Ma–Minda (1992, cited as `[Ma-M]`) proves the ordered three-case equality characterization for real $\mu$ and a $\max$-modulus inequality for arbitrary $\mu \in \mathbb{C}$; even when $\mathrm{Re}\,\mu \in [\delta_1, \delta_2]$, a non-zero imaginary part causes the modulus functional to exceed the constant middle-branch bound.
   - *Formalized counterexample and repair (`Section1.lean`, `Section2.lean`)*:
     - `erratum_complex_mu_exceeds_middle_branch` exhibits $\mu = \frac{1}{2} + i \in \mathbb{C}$ (with $\mathrm{Re}\,\mu = \frac{1}{2} \in [0, 1]$ and $\mathrm{Im}\,\mu \ne 0$) and proves that `cayleyCaratheodoryKernel ∈ Complex.IsNormalizedCaratheodory` has $\lvert p_2 - \mu p_1^2 \rvert = 4 > 2$ while `extremalOne (Real.pi / 2) ∈ IsClassM (Real.pi / 2)` has $\lvert a_3 - \mu a_2^2 \rvert = 1 > \frac{1}{2}$.
     - `Papers.arxiv_1905_08600` proves both the real-parameter piecewise bounds and equality characterizations (`caratheodory_feketeSzego_le`, `caratheodory_feketeSzego_eq_iff_*`, `norm_rootTransformDisc_taylorCoeffZero_sub_mul_le`, `norm_rootTransformDisc_taylorCoeffZero_sub_mul_sharp`, `isClassM_feketeSzego_le`, `isClassM_feketeSzego_sharp`, `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le`, `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_sharp`, `isStarlikeOfOrder_half_feketeSzego_le`, `isStarlikeOfOrder_half_feketeSzego_sharp`) for `μ : ℝ` and the sharp general complex-parameter modulus inequalities (`Complex.IsNormalizedCaratheodory.norm_feketeSzego_le`, `norm_rootTransformDisc_taylorCoeffZero_sub_mul_le_complex`, `norm_rootTransformDisc_taylorCoeffZero_sub_mul_complex_sharp`, `isClassM_feketeSzego_le_complex`, `isClassM_feketeSzego_complex_sharp`, `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le_complex`, `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_complex_sharp`, `isStarlikeOfOrder_half_feketeSzego_le_complex`, `isStarlikeOfOrder_half_feketeSzego_complex_sharp`) for `μ : ℂ`.

2. **Extremal integral formulas and leading power in the proof of Theorem 2.1 (`main.tex`, lines 333–352)**
   - *Source text*: In the sharpness proof of , the source defines
     $$f_1(z) := z \exp\!\left\{\int_0^z \frac{\mathcal{B}_\alpha(\xi) - 1}{\xi}\,{\rm d}\xi\right\}, \qquad f_2(z) := z^2 \exp\!\left\{\int_0^z \frac{\mathcal{B}_\alpha(\xi^2) - 1}{\xi}\,{\rm d}\xi\right\},$$
     asserting $f_1, f_2 \in \mathcal{M}(\alpha)$ with $f_1(z) = z + z^2 + \frac{1}{2}(1 - \cos\alpha)z^3 + \cdots$ and $f_2(z) = z + \frac{1}{2}z^3 + \cdots$.
   - *Discrepancy*: Because $\mathcal{B}_\alpha(0) = 0$, the numerators $\mathcal{B}_\alpha(\xi) - 1$ and $\mathcal{B}_\alpha(\xi^2) - 1$ evaluate to $-1$ at $\xi = 0$, giving a non-integrable $1/\xi$ singularity at $0$ (in contrast to $\mathcal{B}_\alpha(\xi)/\xi$ and $\mathcal{B}_\alpha(\xi^2)/\xi$, which satisfy $z f'(z)/f(z) = 1 + \mathcal{B}_\alpha(z)$ and $1 + \mathcal{B}_\alpha(z^2)$ respectively and yield the stated series expansions). Furthermore, a leading factor $z^2$ forces $f_2'(0) = 0 \ne 1$ whenever the exponential factor is regular at $0$.
   - *Formalized counterexamples and repair (`Section2.lean`)*:
     - `erratum_mathcalB_sub_one_div_not_integrable` proves `¬ IntervalIntegrable (fun ξ : ℝ ↦ (mathcalB α (ξ : ℂ) - 1) / (ξ : ℂ)) volume 0 (1 / 2)`.
     - `erratum_mathcalB_sq_sub_one_div_not_integrable` proves `¬ IntervalIntegrable (fun ξ : ℝ ↦ (mathcalB α ((ξ : ℂ) ^ 2) - 1) / (ξ : ℂ)) volume 0 (1 / 2)`.
     - `erratum_z_sq_mul_cexp_deriv_zero` and `erratum_z_sq_mul_cexp_not_isNormalizedAnalytic` prove `deriv (fun z ↦ z ^ 2 * Complex.exp (Q z)) 0 = 0` and non-membership in `Complex.IsNormalizedAnalytic`.
     - `extremalOne` ($z \exp\int_0^z (\mathcal{B}_\alpha(\xi)/\xi)\,d\xi$) and `extremalTwo` ($z \exp\int_0^z (\mathcal{B}_\alpha(\xi^2)/\xi)\,d\xi$) formalize the corrected holomorphic extremals in `IsClassM α`, matching the source's stated Taylor expansions and establishing full sharpness of Theorem 2.1 and Corollaries 2.1–2.4.

3. **Mixed-variable argument slip in Section 3 (`main.tex`, lines 445 and 474)**
   - *Source text*: Equations  and  write $\frac{w g'(w)}{g(w)} = 1 + \mathcal{B}_\alpha(v(z))$ and $1 + \mathcal{B}_\alpha\!\left(\frac{l(z)-1}{l(z)+1}\right)$ in the variable $w$ (for $g = f^{-1}$) alongside $v(z)$ and $l(z)$, whereas the subsequent expansion and coefficient comparisons evaluate $v(w)$ and $l(w)$ in $w$.
   - *Formalized counterexample and repair (`Section3.lean`)*:
     - `erratum_no_mixed_var_subordination_witness` exhibits $f(z) = z / (1 - z/5) \in \mathcal{M}_\Sigma(\alpha)$ and proves that no function $v$ with $v(0) = 0$ can satisfy $\mathrm{logDerivNormalized}(f^{-1})(w) = 1 + \mathcal{B}_\alpha(v(z))$ for independent $w, z \in \Delta$.
     - `isClassMSigma_proof_identities` binds $w \in \Delta$ consistently for `logDerivNormalized (biUnivalentInv f) w - 1` and $v(w), l(w)$.

4. **Factor-of-2 substitution slip in the proof of Theorem 3.1 (`main.tex`, lines 507–541, affecting the tightness of Theorem 3.1 and Corollaries 3.1–3.2 and outer-regime sharpness on $\mathcal{M}_\Sigma(1/2)$)**
   - *Source text*: In the proof of , substituting $a_2 = \frac{1}{2} k_1$ into the valid equation
     $$k_1^2 = \frac{k_2 + l_2}{2\bigl(1 + \frac{1}{2}\cos\alpha\bigr)} \qquad (\text{main.tex, line 509})$$
     writes
     $$a_2^2 = \frac{k_2 + l_2}{2(2 + \cos\alpha)} \qquad (\text{main.tex, line 513}),$$
     instead of $a_2^2 = \frac{k_2 + l_2}{4(2 + \cos\alpha)}$ (since $k_1^2 = 4 a_2^2$ and $2(1 + \frac{1}{2}\cos\alpha) = 2 + \cos\alpha$, one factor of $2$ is dropped). Consequently, lines 526 and 531 write $\hbar(\mu) := \frac{1 - \mu}{2(2 + \cos\alpha)}$ in place of $\frac{1 - \mu}{4(2 + \cos\alpha)}$.
   - *Effect on the stated results*: Every inequality stated in Theorem 3.1, Corollary 3.1, and Corollary 3.2 remains mathematically true, because $\frac{1}{2+\cos\alpha} \le \frac{2}{2+\cos\alpha}$ and the regime cutoff shifts monotonically. Comparing with the refined upper bounds implied by the corrected coefficient identity — namely $\lvert a_2 \rvert \le \sqrt{1/(2+\cos\alpha)}$, $\lvert a_3 - \mu a_2^2 \rvert \le \max\!\bigl(\frac{1}{2}, \frac{\lvert 1 - \mu \rvert}{2 + \cos\alpha}\bigr)$, and $\lvert a_3 \rvert \le \frac{1}{2+\cos\alpha}$ on $\mathcal{M}_\Sigma(\alpha)$, and $\lvert a_3 - \mu a_2^2 \rvert \le \max\!\bigl(\frac{1}{2}, \lvert 1 - \mu \rvert\bigr)$ on $\mathcal{M}_\Sigma(1/2)$ — the paper-stated bounds coincide with the refined bounds at $\frac{1}{2}$ on the inner interval $\lvert 1 - \mu \rvert \le \frac{1}{2}(1 + \frac{1}{2}\cos\alpha)$ (and on $\lvert 1 - \mu \rvert \le \frac{1}{4}$ as well as $\lvert a_2 \rvert \le 1$ in Corollary 3.2), while giving strictly larger upper bounds for $\lvert a_2 \rvert$ and $\lvert a_3 \rvert$ on $\mathcal{M}_\Sigma(\alpha)$ and whenever $\lvert 1 - \mu \rvert > \frac{1}{2}(1 + \frac{1}{2}\cos\alpha)$ (or $\lvert 1 - \mu \rvert > \frac{1}{4}$ on $\mathcal{M}_\Sigma(1/2)$, where $z/(1-z) \in \mathcal{M}_\Sigma(1/2)$ attains $\lvert a_2 \rvert = 1$, $\lvert a_3 \rvert = 1$, and $\lvert a_3 - \mu a_2^2 \rvert = \lvert 1 - \mu \rvert$ for $\lvert 1 - \mu \rvert \ge \frac{1}{2}$).
   - *Formalized counterexamples and repair (`Section3.lean`)*:
     - `exists_isClassMSigma_counterexample_proof_identities` exhibits the explicit function $f(z) = z / (1 - z/5) \in \mathcal{M}_\Sigma(\alpha)$ (satisfying every standing and local hypothesis of Theorem 3.1 for any $\alpha \in [\pi/2, \pi)$) and proves that for every valid pair of subordination/Carathéodory witnesses $u, v, k, l$, both the line 513 formula $a_2^2 = (k_2 + l_2)/(2(2 + \cos\alpha))$ and the line 526/531 formula for $a_3 - \mu a_2^2$ (for every $\mu \ne 1$) fail.
     - `Section3.lean` formalizes both the exact paper-stated bounds (`isClassMSigma_norm_a2_le`, `isClassMSigma_feketeSzego`, `isClassMSigma_norm_a3_le`, `isClassMSigmaHalf_feketeSzego`) and the refined upper bounds derived from the corrected coefficient identity (`isClassMSigma_norm_a2_le_refined`, `isClassMSigma_feketeSzego_refined`, `isClassMSigma_norm_a3_le_refined`, `isClassMSigmaHalf_norm_a2_le`, `isClassMSigmaHalf_feketeSzego_refined`, `isClassMSigmaHalf_norm_a3_le`), together with the attainment witness `z / (1 - z)` in `isClassMSigmaHalf_div_one_sub_sharp`.

## Source & Attribution

- **Title**: *Coefficient and Fekete-Szeg\"o problem estimates for certain subclass of analytic and bi-univalent functions*
- **Author(s)**: Hesam Mahzoon
- **Copyright**: Copyright © 2019 Hesam Mahzoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1905.08600 (`arXiv:1905.08600v1` / `arXiv:1905.08600v1`, submitted 2019-05-21); arXiv math.CV (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, theorems, and corollaries in the compiled TeX source `main.tex` (`arXiv:1905.08600v1`, stopping strictly at `\end{document}`, excluding `%`-commented draft lines) on canonical `Mathlib`, `TauCeti`, and `PaperLib` complex-analytic carriers:

- Normalized analytic functions (`Complex.IsNormalizedAnalytic`), univalent functions (`Complex.IsSchlicht`), bi-univalent functions (`Complex.IsBiUnivalent` / `Complex.biUnivalentInv`), starlike functions of order $\gamma$ (`Complex.IsStarlikeOfOrder`), convex analytic functions (`Complex.IsConvexAnalytic`), normalized Carathéodory functions (`Complex.IsNormalizedCaratheodory`), Schwarz maps (`Complex.IsSchwarzMap`), subordination (`Complex.IsSubordinate`), and $k$-th root transforms (`Complex.rootTransformDisc`).
- Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- Where the compiled preprint contains factor-of-2 proof slips, singular extremal integrands, mixed-variable subordination typos, or complex-vs-real parameter wording ambiguities, the formalization proves both the valid paper-stated bounds (or exact repaired extremals/domains) and sharper implied bounds, while documenting each discrepancy with compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 (Introduction & Preliminaries) | [`Papers/arxiv_1905_08600/Section1.lean`](Papers/arxiv_1905_08600/Section1.lean) | Convex univalent strip map `mathcalB` ($\mathcal{B}_\alpha$), vertical strip `Omega` ($\Omega_\alpha$), lower starlikeness-order function `phi` ($\phi(\alpha)$), subclasses `IsClassM` ($\mathcal{M}(\alpha)$), `IsClassMSigma` ($\mathcal{M}_\Sigma(\alpha)$), and `IsClassMSigmaHalf` ($\mathcal{M}_\Sigma(1/2)$), subordination characterization `isClassM_iff_isSubordinate` (`Lemma 1.1`), limit relation `isClassMSigmaHalf_of_tendsto`, and the Ma–Minda Carathéodory Fekete–Szegö lemma `caratheodory_feketeSzego_le` with equality characterizations (`Lemma 1.2`). |
| Section 2 (Fekete–Szegö Problem for $\mathcal{M}(\alpha)$) | [`Papers/arxiv_1905_08600/Section2.lean`](Papers/arxiv_1905_08600/Section2.lean) | Coefficient representation `IsClassM.exists_isNormalizedCaratheodory_coeff_two_three`, rotational invariance `IsClassM.comp_mul`, repaired extremals `extremalOne` and `extremalTwo`, $k$-th root transform Fekete–Szegö bounds and sharpness for real and complex $\mu$ (`Theorem 2.1`), specializations $k = 1$ (`Corollary 2.1`) and $\alpha = \pi/2$ (`Corollary 2.2`), starlike-of-order-$1/2$ bounds (`Corollary 2.3`), sharp initial coefficient bounds $\lvert a_2 \rvert \le 1$ and $\lvert a_3 \rvert \le (1 - \cos\alpha)/2$ (`Corollary 2.4`), and Section 2 formalization notes disproofs. |
| Section 3 (Coefficient & Fekete–Szegö Estimates for $\mathcal{M}_\Sigma(\alpha)$) | [`Papers/arxiv_1905_08600/Section3.lean`](Papers/arxiv_1905_08600/Section3.lean) | Intermediate Carathéodory identities `isClassMSigma_proof_identities`, paper-stated and factor-of-2-refined upper bounds (`*_refined`) for $\lvert a_2 \rvert$ and $\lvert a_3 - \mu a_2^2 \rvert$ on $\mathcal{M}_\Sigma(\alpha)$ (`Theorem 3.1`), $\mu = 0$ bounds on $\lvert a_3 \rvert$ (`Corollary 3.1`), limiting class $\mathcal{M}_\Sigma(1/2)$ bounds with outer-regime attainment witness $z/(1-z)$ (`Corollary 3.2`, `isClassMSigmaHalf_div_one_sub_sharp`), and genuine-carrier counterexamples `erratum_no_mixed_var_subordination_witness` and `exists_isClassMSigma_counterexample_proof_identities`. |
| Umbrella export | [`Papers/arxiv_1905_08600.lean`](Papers/arxiv_1905_08600/) | Re-exports `Section1`, `Section2`, and `Section3` under `Papers.arxiv_1905_08600`. |

## Discrepancies

See `## Formalization Notes` for full details and references to the compiling Lean counterexamples.
