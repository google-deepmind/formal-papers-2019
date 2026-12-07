# Majorization Results for Cosine-Starlike Functions (`arXiv:1908.01306`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled preprint `Tang-MMM-RK.tex`
(`arXiv:1908.01306`, lines 1–301 through `\end{document}`).

### 1. Non-univalence of $\cos z$ on the unit disc (Section 2, after Definition 2.1)

- **Source location**: `Tang-MMM-RK.tex` (`arXiv:1908.01306`), Section 2, line 126: *"Since
  $\cos z$ is univalent in $\Delta$ and $\cos z|_{z=0}=1$, thus the above Definition 2.1 is
  well-defined."*
- **Note**: The complex cosine function is even ($\cos(-z) = \cos z$), so it is not
  univalent (injective) on the open unit disc $\Delta = \{z \in \mathbb{C} : |z| < 1\}$; for
  instance, $\pm \frac{1}{2} \in \Delta$ satisfy $\cos(-1/2) = \cos(1/2)$.
- **Formalized counterexample**: `Papers.arxiv_1908_01306.not_injOn_cos_ball` in
  `Papers/arxiv_1908_01306/Basic.lean`.
- **Impact and repair**: Univalence of the target $\varphi(z) = \cos z$ is not needed for
  Definition 2.1 to be well-defined via Lindelöf subordination $\varphi(\omega(z))$ or for
  $\cos \in \mathcal{P}$: $\cos 0 = 1$ and $\mathrm{Re}(\cos z) = \cos(\mathrm{Re}\, z)
  \cosh(\mathrm{Im}\, z) > 0$ throughout $\Delta$ (`isNormalizedCaratheodory_cos`), which
  suffices for every function in $\mathbf{S}^*_c$ to be starlike and univalent
  (`cosStarlike.isStarlikeOfOrder_zero`, `cosStarlike.isSchlicht`).

### 2. Normalization $f \in \mathcal{A}$ forces $f \equiv g$ in Theorem 2.1 (Section 2, Theorem 2.1)

- **Source location**: `Tang-MMM-RK.tex` (`arXiv:1908.01306`), Section 2, lines 129–138
  (Theorem 2.1): *"Let $f \in \mathcal{A}$ and $g \in \mathbf{S}^*_c$. If $f(z)$ is majorized by
  $g(z)$ in $\Delta$, then $|f'(z)| \le |g'(z)|$ ($|z| \le r_1$)."*
- **Note**: Because $g \in \mathbf{S}^*_c \subset \mathcal{A}$ satisfies $g(0) = 0$ and
  $g'(0) = 1$, assuming additionally $f \in \mathcal{A}$ ($f(0) = 0$, $f'(0) = 1$) together with
  majorization $f(z) = \psi(z) g(z)$ ($|\psi(z)| \le 1$ on $\Delta$) forces
  $1 = f'(0) = \psi(0) g'(0) = \psi(0)$. By the maximum modulus principle, $\psi \equiv 1$ and
  hence $f \equiv g$ on $\Delta$, making the stated inequality $|f'(z)| \le |g'(z)|$ trivial under
  the literal hypothesis $f \in \mathcal{A}$.
- **Formalized proof of rigidity**: `Papers.arxiv_1908_01306.eqOn_of_isNormalizedAnalytic_of_isMajorizedBy`
  in `Papers/arxiv_1908_01306/Majorization.lean`.
- **Amended statement and sharpness**: The proof in Eqs. (2.3)–(2.8) and the subsequent
  unnumbered displays (lines 191–216) never uses $f(0) = 0$ or $f'(0) = 1$; it proves the sharp
  majorization inequality for every analytic function $f \in \mathcal{H}$ majorized by $g \in \mathbf{S}^*_c$, formalized in
  `Papers.arxiv_1908_01306.norm_deriv_le_of_isMajorizedBy_cosStarlike`, inhabited by the
  genuinely distinct pair $f(z) = z g(z)$ and $g \in \mathbf{S}^*_c$
  (`isMajorizedBy_mul_id_cosStarlikeWitness`, `not_eqOn_mul_id_cosStarlikeWitness`), and proved
  sharp on $(r_1, 1)$ in `exists_isMajorizedBy_cosStarlike_norm_deriv_gt`. (The literal statement
  with $f \in \mathcal{A}$ is also proved as `theorem_2_1`.)

### 3. Comparison of Corollary 2.1 with Theorem B and Schwarz-lemma rigidity (Section 2, Corollary 2.1)

- **Source location**: `Tang-MMM-RK.tex` (`arXiv:1908.01306`), Section 2, lines 221–231: *"Indeed,
  we improve the bound $\sqrt{2}-1$ in the Theorem B."* followed by Corollary 2.1 assuming
  $f \in \mathcal{H}$, $f(0) = 0 = f'(0) - 1$, and $|f(z)| < 1$ and concluding $|f'(z)| \le 1$ for
  $|z| \le 0.391389$.
- **Note**:
  1. Numerically, $0.391389 < r_1 < 0.391390 < \frac{2}{5} < \sqrt{2} - 1 \approx 0.414214$, so
     $|z| \le 0.391389$ (and $|z| \le r_1$) covers a strictly smaller disc than Theorem B's bound
     $|z| \le \sqrt{2} - 1$; Theorem B already yields $|f'(z)| \le 1$ on $|z| \le 2/5$ strictly
     beyond $r_1$.
  2. Furthermore, adding $f'(0) = 1$ to $f(0) = 0$ and $|f(z)| < 1$ on $\Delta$ invokes the
     equality case of Schwarz's lemma, forcing $f(z) = z$ identically on $\Delta$.
- **Formalized witnesses**: `cosMajRadius_lt_sqrt_two_sub_one`,
  `exists_radius_mem_Ioo_cosMajRadius_sqrt_two_sub_one`, and `eqOn_id_of_corollary_2_1` in
  `Papers/arxiv_1908_01306/Majorization.lean`.
- **Amended status**: Both the sharp radius comparison and Corollary 2.1 (both as stated in
  `corollary_2_1` and without the redundant $f'(0) = 1$ hypothesis in
  `norm_deriv_le_one_of_norm_lt_one_cosMajRadius`) are formalized cleanly alongside Theorem B
  (`theorem_B`).

## Source & Attribution

- **Title**: *A note on the paper "Tang et al. [Bull Iran Math Soc (2019) doi:10.1007/s41980-019-00262-y]"*
- **Author(s)**: M. M. Motamedinezhad, Rahim Kargar
- **Copyright**: Copyright © 2019 M. M. Motamedinezhad, Rahim Kargar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1908.01306 (`arXiv:1908.01306v1`); arXiv math.CV (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, and corollaries in the compiled
preprint `Tang-MMM-RK.tex` (`arXiv:1908.01306`, through
`\end{document}`). All theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry` and no custom axioms.

Several subtle mathematical discrepancies in the compiled text (non-univalence of $\cos z$ on the
unit disc, normalization rigidity $f \equiv g$ when $f \in \mathcal{A}$ in Theorem 2.1, and the
radius comparison $r_1 < \sqrt{2} - 1$ plus Schwarz rigidity around Corollary 2.1) are analyzed and
paired with both the literal statements and their sharp general counterparts; see
`## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_1908_01306.lean`](Papers/arxiv_1908_01306/) — Umbrella module re-exporting the
  formalization.
- [`Basic.lean`](Papers/arxiv_1908_01306/Basic.lean) — Tang et al.'s candidate class $\mathcal{S}^*_c$ (`tangCosStarlike`)
  and emptiness proof (`not_tangCosStarlike`, `theoremA_tang_vacuous`); Motamedinezhad and
  Kargar's corrected class $\mathbf{S}^*_c$ (`cosStarlike`), Carathéodory positivity of $\cos$ on
  $\Delta$ (`isNormalizedCaratheodory_cos`), starlikeness and univalence (`cosStarlike.isSchlicht`),
  the explicit non-identity witness `cosStarlikeWitness`, and non-univalence of $\cos$ on $\Delta$
  (`not_injOn_cos_ball`).
- [`Majorization.lean`](Papers/arxiv_1908_01306/Majorization.lean) — Modulus estimates for $\cos(\omega(z))$
  (`cos_comp_schwarz_bounds`), quotient bounds in $\mathbf{S}^*_c$
  (`cosStarlike.norm_div_deriv_le`), Nehari's derivative estimate (`nehari_lemma`), the critical
  equation $(1 - r^2)\cos r - 2r = 0$ (`cosMajPoly`) with smallest positive root $r_1 \in (0, 1)$
  (`cosMajRadius`, `cosMajRadius_isLeast_pos_root`, $0.391389 < r_1 < 0.391390$), the
  majorization derivative theorem (`theorem_2_1`, general holomorphic form
  `norm_deriv_le_of_isMajorizedBy_cosStarlike`, sharpness `exists_isMajorizedBy_cosStarlike_norm_deriv_gt`),
  Corollary 2.1 (`corollary_2_1`, `norm_deriv_le_one_of_norm_lt_one_cosMajRadius`), and Theorem B
  (`theorem_B`, `cosMajRadius_lt_sqrt_two_sub_one`).
- [`PaperLib/Analysis/UnivalentFunctions/Majorization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/UnivalentFunctions/Majorization.lean)
  — Reusable majorization predicate `Complex.IsMajorizedBy`, Nehari-majorization bound,
  MacGregor's 1967 Majorization Theorem (`Complex.IsMajorizedBy.sup_sphere_norm_deriv_le`),
  Carathéodory–Dieudonné Theorem B, and sharpness of $\sqrt{2} - 1$.

## Source-to-Lean Mapping

| Preprint item (`Tang-MMM-RK.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, Definition 1.1 ($f \ll g$) | `Complex.IsMajorizedBy` |
| Section 1, $\mathcal{S}^*_c$ & Theorem A | `tangCosStarlike`, `not_tangCosStarlike`, `theoremA_tang_vacuous` |
| Section 1, Lemma 1.1 (Nehari) | `nehari_lemma`, `Complex.IsMajorizedBy.exists_isDiskSchur_deriv_bound` |
| Section 2, MacGregor recall & Theorem B | `Complex.IsMajorizedBy.sup_sphere_norm_deriv_le`, `theorem_B` |
| Section 2, Definition 2.1 ($\mathbf{S}^*_c$) | `cosStarlike`, `isNormalizedCaratheodory_cos`, `cosStarlike.isSchlicht`, `cosStarlike_cosStarlikeWitness` |
| Section 2, Theorem 2.1 & Eqs. (2.2)–(2.8) | `cosMajPoly`, `cosMajRadius`, `cosMajRadius_isLeast_pos_root`, `cosMajRadius_gt`, `cosMajRadius_lt`, `theorem_2_1`, `norm_deriv_le_of_isMajorizedBy_cosStarlike`, `exists_isMajorizedBy_cosStarlike_norm_deriv_gt` |
| Section 2, Corollary 2.1 | `corollary_2_1`, `norm_deriv_le_one_of_norm_lt_one_cosMajRadius`, `cosMajRadius_lt_sqrt_two_sub_one`, `eqOn_id_of_corollary_2_1` |
