# Formalization of `arXiv:1911.03401`: *An Energy Bound in the Affine Group*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and
Audie Warren, *An Energy Bound in the Affine Group* (`main.tex`).
All paper declarations are isolated in `namespace Papers.arxiv_1911_03401`.

## Formalization Notes

Three printed statements in Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, and Audie Warren,
*An Energy Bound in the Affine Group* (`arXiv:1911.03401`, `main.tex`),
require minor adjustments as literally stated. Each entry below records the exact compiled source
location, the counterexample, the compiling Lean disproof satisfying all remaining hypotheses in
`Papers/arxiv_1911_03401/Errata.lean` (under `namespace Papers.arxiv_1911_03401`), and the sharp
amended statement proved in the formalization.

---

### Discrepancy 1 — Additive Instead of Minimum Lower Bound in Corollary 2.2

1. **Source location**: `main.tex` (`arXiv:1911.03401`), Section 2,
   Corollary 2.2, lines 146–150:
   > Let $A \subset \mathrm{Aff}(\mathbb{F}_p)$ have no more than $M$ elements in a coset of a torus
   > and no more than $m$ elements in a coset of $U$. Suppose $m|A| \le p^2$. Then
   > $\min\{|AA|, |A^{-1}A|\} \gg m^{-1/2}|A|^{3/2} + M^{-1}|A|^2$.

2. **Counterexample**: Inverting the sum bound
   $|A|^4 / \min\{|AA|, |A^{-1}A|\} \le \max\{E(A), E^*(A)\} \ll m^{1/2}|A|^{5/2} + M|A|^2$
   from Theorem 2.1 yields
   $\min\{|AA|, |A^{-1}A|\} \gg \min\{m^{-1/2}|A|^{3/2}, M^{-1}|A|^2\}$, not the sum of the two
   terms. For any prime $p$, let $A = T(0) = \{x \mapsto a x: a \in \mathbb{F}_p^*\} \subset
   \mathrm{Aff}(\mathbb{F}_p)$ be the full maximal torus fixing $0$. Then $|A| = p - 1$, every
   coset of $U$ (vertical line) meets $A$ in at most $m = 1$ element, every coset of a torus (and
   indeed every planar line) meets $A$ in at most $M = p - 1$ elements, and $m|A| = p - 1 \le p^2$.
   Because $A$ is a subgroup, $AA = A^{-1}A = A$, so $\min\{|AA|, |A^{-1}A|\} = p - 1$. Meanwhile
   the printed right-hand side is $1^{-1/2}(p - 1)^{3/2} + (p - 1)^{-1}(p - 1)^2 =
   (p - 1)^{3/2} + (p - 1)$, which exceeds $(1/c)(p - 1)$ for any constant $c > 0$ once
   $p > \lceil (1/c)^2 \rceil + 3$.

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_1911_03401.not_exists_const_min_card_mul_inv_mul_ge_add_zmod` in
     `Papers/arxiv_1911_03401/Errata.lean` (exact coset-multiplicity hypotheses of ).
   - `Papers.arxiv_1911_03401.not_exists_const_min_card_mul_inv_mul_ge_add_allLines_zmod` in
     `Papers/arxiv_1911_03401/Errata.lean` (stronger counterexample where $M$ bounds incidences on
     every $1$-dimensional planar affine line, including vertical lines, so $m \le M$ also holds).

4. **Formalized statement**:
   - `Papers.arxiv_1911_03401.exists_const_min_card_mul_inv_mul_ge_zmod` and
     `Papers.arxiv_1911_03401.exists_const_min_ncard_mul_inv_mul_ge_of_charP` in
     `Papers/arxiv_1911_03401/AffineEnergy.lean`, proving
     $$\min\{|AA|, |A^{-1}A|\} \ge c \min\bigl\{m^{-1/2}|A|^{3/2},\, M^{-1}|A|^2\bigr\}.$$
   - The second sentence of Corollary 2.2 (line 151, small-doubling large-coset dichotomy) follows
     verbatim from the repaired $\min$ bound without modification in
     `Papers.arxiv_1911_03401.exists_const_large_coset_of_card_mul_eq_zmod`,
     `Papers.arxiv_1911_03401.exists_const_large_coset_of_card_mul_le_zmod`, and
     `Papers.arxiv_1911_03401.exists_const_large_coset_of_ncard_mul_le_of_charP`.

---

### Discrepancy 2 — Missing $|A| \ne 1$ Guard in Corollary 2.5

1. **Source location**: `main.tex` (`arXiv:1911.03401`), Section 2,
   Corollary 2.5, lines 196–199:
   > Let $A \subset \mathbb{R}$ be a finite set, and $P = A \times A$. Let $l$ be any affine line
   > not of the form $y = x$ or $y = -x + k$ for some $k$. Then we have
   > $|L(A \times A) \cap l| \gg |A|^{2 + \frac{1}{14}}$.

2. **Counterexample**: Take the singleton $A = \{0\} \subset \mathbb{R}$ ($|A| = 1$) and the affine
   line $l : y = 2x$ (which is neither $y = x$ nor $y = -x + k$). Then $P = A \times A = \{(0, 0)\}$
   has cardinality $1$, so there are no pairs of distinct points in $P$ and $L(A \times A) =
   \emptyset$. Hence $|L(A \times A) \cap l| = 0$ (both affinely and projectively), whereas for any
   constant $c > 0$, $c |A|^{2 + 1/14} = c > 0$.

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_1911_03401.not_exists_const_card_lineShadow_cartesian_ge_unrestricted` and
     `Papers.arxiv_1911_03401.not_exists_const_card_projShadow_cartesian_ge_unrestricted` in
     `Papers/arxiv_1911_03401/Errata.lean` (plus edge-case witness
     `Papers.arxiv_1911_03401.exists_cartesian_singleton_lineShadow_empty` in
     `Papers/arxiv_1911_03401/LineShadows.lean`).

4. **Formalized statement**:
   - `Papers.arxiv_1911_03401.exists_const_card_lineShadow_cartesian_ge` and
     `Papers.arxiv_1911_03401.exists_const_card_projShadow_cartesian_ge` in
     `Papers/arxiv_1911_03401/LineShadows.lean`, adding the exact sharp guard `A.card ≠ 1` (the case
     $|A| = 0$ holds trivially as $0 \le 0$, and every $|A| \ge 2$ spans a square yielding at least
     $2$ shadow points on $l$, covering all bounded cardinalities below the threshold of
     Corollary 2.4).

---

### Discrepancy 3 — Omitted Implicit Constant ($\le$ Instead of $\ll$) in Corollary 2.6

1. **Source location**: `main.tex` (`arXiv:1911.03401`), Section 2,
   Corollary 2.6, lines 235–239:
   > Let $P \subset \mathbb{F}^2$ such that no line contains more than $M$ points of $P$, and no
   > vertical line contains more than $m$ points of $P$. Also, suppose in positive characteristic $p$
   > one has $m|P| \le p^2$. Then $|\mathcal{Q}(P)| \le m^{\frac{1}{2}}|P|^{\frac{5}{2}} + M|P|^2$.

2. **Counterexample**: The deduction from Theorem 2.1 via
   $|\mathcal{Q}(P)| \le E(P) \ll m^{1/2}|P|^{5/2} + M|P|^2$ inherits the implicit absolute constant
   from Rudnev's point–plane bound (`\ll`, as used immediately afterward on line 241), and fails
   with unit constant $1$. Over $\mathbb{F} = \mathbb{Z}/241\mathbb{Z}$ ($p = 241$ prime), let
   $H = \{u^2 : u \in \mathbb{F}_{241}^*\}$ be the subgroup of nonzero quadratic residues
   ($|H| = 120$), let $D = \{0, 1, \dots, 21\} \subset \mathbb{F}_{241}$ ($|D| = 22$), and let
   $P = H \times D \subset \mathbb{F}_{241}^2$. Then $P$ is disjoint from the $y$-axis,
   $|P| = 2640$, every vertical line meets $P$ in at most $m = 22$ points, every planar line meets
   $P$ in at most $M = 120$ points, and $m|P| = 58080 \le 58081 = 241^2$. Grouping non-collinear
   quadruples with $g_1 \ne u_1$ by left-ratio $(a, b) \in (H \setminus \{1\}) \times \mathbb{F}_{241}$
   and using the subgroup symmetry of $H$ (with $-1 = 64^2 \in H$ and $14$ explicit squares in
   $\{1, \dots, 21\}$ yielding $N_1 \ge 358$, $N_1 + N_2 = 462$) gives
   $$|\mathcal{Q}(P)| \ge 119 \cdot (23{,}647{,}200 - 852{,}720 - 1{,}536{,}480)
     = 2{,}529{,}702{,}000 > 2{,}516{,}025{,}600 > m^{1/2}|P|^{5/2} + M|P|^2.$$

3. **Compiling Lean counterexample**:
   - `Papers.arxiv_1911_03401.not_forall_card_rootedQuadrangles_le_one` and
     `Papers.arxiv_1911_03401.not_forall_card_projRootedQuadrangles_le_one` in
     `Papers/arxiv_1911_03401/Errata.lean` (with off-$y$-axis hypothesis `∀ q ∈ P, q.1 ≠ 0`), plus
     unrestricted variants
     `Papers.arxiv_1911_03401.not_forall_card_rootedQuadrangles_le_one_unrestricted` and
     `Papers.arxiv_1911_03401.not_forall_card_projRootedQuadrangles_le_one_unrestricted`.

4. **Formalized statement**:
   - `Papers.arxiv_1911_03401.exists_const_card_rootedQuadrangles_le` and
     `Papers.arxiv_1911_03401.exists_const_card_projRootedQuadrangles_le` in
     `Papers/arxiv_1911_03401/Quadrangles.lean`, restoring the absolute multiplicative constant
     $K > 0$ (`\ll`):
     $$|\mathcal{Q}(P)| \le K \bigl(m^{1/2}|P|^{5/2} + M|P|^2\bigr).$$

---

### Minor Formalization Notes (Not Affecting Main Theorem Statements)

- **Inline inverse sign typo (Section 3, line 270)**: The intermediate display inside the proof of
  Lemma 3.1 writes $(g_1^{-1}, g_2 g_1^{-1})$ without the minus sign on the unused second coordinate,
  whereas line 296 uses the true inverse $(g_1^{-1}, -g_2 g_1^{-1})$. Proved accurately in
  `Papers.arxiv_1911_03401.intercept_inv` and `Papers.arxiv_1911_03401.intercept_inv_mul`
  (`CosetGeometry.lean`).
- **Finite vs. projective $y$-intercept for vertical quadrangle sides (Section 2, lines 202 & 233)**:
  Line 202 requires opposite sides $gu, hv$ to have the same $y$-intercept, while line 233 asserts
  equality between $|\mathcal{Q}(P)|$ and non-collinear affine energy quadruples. Axis-aligned
  rectangles with $g_1 = u_1 \ne h_1 = v_1$ (such as $\{(1,0), (2,0), (1,1), (2,1)\}$, witnessed in
  `Papers.arxiv_1911_03401.vertical_rectangle_rat_separation` in `Quadrangles.lean`) are
  non-collinear energy quadruples whose sides $gu, hv$ are vertical and meet the projective
  $y$-axis at $[0:1:0]$. Both variants (`rootedQuadrangles` for finite $y$-intercepts, satisfying
  $\le$, and `projRootedQuadrangles` allowing parallel vertical sides, giving exact equality with
  non-collinear energy quadruples) are formalized in `Quadrangles.lean`.

## Source & Attribution

- **Title**: *An Energy Bound in the Affine Group*
- **Author(s)**: Giorgis Petridis, Oliver Roche-Newton, Misha Rudnev, Audie Warren
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1911.03401 (`arXiv:1911.03401v2`); DOI: https://doi.org/10.1093/imrn/rnaa130; International Mathematics Research Notices
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Role |
|:--- |:--- |
| `PaperLib/Combinatorics/PlanarIncidence/BeckExt.lean` | Reusable low-multiplicity pair-counting API (`AffineSubspace.lowMultiplicityLinePairs`), affine-subspace pushforward (`AffineSubspace.mapEquiv`), and proofs of Beck's planar pair-counting dichotomy and two-extremes theorem under standard Lean axioms |
| `Papers/arxiv_1911_03401/CosetGeometry.lean` | 1D affine group `F ≃ᵃ[F] F`, slope/intercept coordinates, planar lines, unipotent subgroup `U`, maximal tori `T(x)`, coset–line dictionary, group energies `E(A)` / `E*(A)`, Cauchy–Schwarz, and Shkredov's inequality `E*(A) ≤ E(A)` |
| `Papers/arxiv_1911_03401/GridIncidence.lean` | Proof under standard Lean axioms of Rudnev–Shkredov's affine-group grid incidence theorem over `ℝ` and `ZMod p` via dyadic weight-lifting |
| `Papers/arxiv_1911_03401/PointPlaneDecomposition.lean` | Slope-product fibers `𝒞_C`, `L¹`/`L^∞` bounds, Lemma 3.1, point–plane reduction, Lemma 3.2, and asymptotic `ZMod p` point–plane bound |
| `Papers/arxiv_1911_03401/AffineEnergy.lean` | Theorem 2.1, Cartesian product threshold, and Corollary 2.2 (, repaired `\min` bound + unmodified small-doubling dichotomy) |
| `Papers/arxiv_1911_03401/RichLinesElekes.lean` | Additive/multiplicative energy Cauchy–Schwarz, Theorem 2.3 over `ℝ` (`C = 12`) and `ZMod p` (`C = 16`), and Elekes' Theorem 1.2 |
| `Papers/arxiv_1911_03401/ProjectivePlaneShadow.lean` | Projective lines, cross-product spans/intersections, projective transformations, affine-chart dictionary, and projective/affine shadow APIs on `ℙ F (Fin 3 → F)` and `F × F` |
| `Papers/arxiv_1911_03401/LineShadows.lean` | Corollary 2.4 on `ℙ ℝ (Fin 3 → ℝ)` and amended Corollary 2.5 with `A.card ≠ 1` |
| `Papers/arxiv_1911_03401/Quadrangles.lean` | Rooted quadrangles `𝒬(P)`, exact bijection with non-collinear energy quadruples, amended Corollary 2.6 with explicit `K > 0`, and `|P|^{11/4}` remark |
| `Papers/arxiv_1911_03401/EuclideanPointPlane.lean` | Appendix proof of Rudnev's point–plane incidence bound in `ℝ³` directly from Beck's planar theorem |
| `Papers/arxiv_1911_03401/Errata.lean` | Compiling counterexamples under standard Lean axioms for the three repaired printed statements |
| `Papers/arxiv_1911_03401.lean` | Top-level paper umbrella re-exporting all modules |

## Source Correspondence

All paper declarations below live in `namespace Papers.arxiv_1911_03401`:

| Source item (`main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Eq. ,  (lines 69, 257) | `affineEnergy`, `prodEnergy`, `affineQuadruples` | Faithful |
| Eq.  (line 73) | `div_ncard_inv_mul_le_affineEnergy`, `div_ncard_mul_le_prodEnergy` | Faithful |
| Shkredov's inequality (line 75) | `prodEnergy_le_affineEnergy` | Faithful |
| Theorem 1.1  (, , lines 87–98) | `exists_const_gridIncidences_le_real`, `exists_const_gridIncidences_lines_le_real`, `exists_const_gridIncidences_le_zmod`, `exists_const_gridIncidences_lines_le_zmod` | Faithful |
| Theorem 1.2  (lines 101–108) | `exists_const_elekes_real`, `exists_const_elekes_lines_real` | Faithful |
| Eq.  (lines 114–116, 131) | `exists_const_affineEnergy_cartesian_le`, `exists_const_affineEnergy_cartesian_le_of_card_le` | Faithful |
| Theorem 2.1  (lines 124–130) | `exists_const_max_affineEnergy_prodEnergy_le`, `exists_const_max_affineEnergy_prodEnergy_le_of_coset` | Faithful |
| Corollary 2.2  (lines 146–152) | `exists_const_min_card_mul_inv_mul_ge_zmod`, `exists_const_large_coset_of_card_mul_eq_zmod` | First bound repaired (`+` → `\min`, counterexample in `Errata.lean`); second sentence faithful |
| Theorem 2.3  (, lines 157–166) | `exists_const_richLines_elekes_real`, `exists_const_richLines_elekes_lines_real`, `exists_const_richLines_elekes_zmod`, `exists_const_richLines_elekes_lines_zmod` | Faithful |
| Corollary 2.4  (lines 174–177) | `exists_const_max_card_projShadow_ge_of_const`, `exists_const_max_card_projShadow_ge` | Faithful |
| Corollary 2.5  (lines 196–199) | `exists_const_card_lineShadow_cartesian_ge`, `exists_const_card_projShadow_cartesian_ge` | Repaired (`A.card ≠ 1`, counterexample at `|A| = 1` in `Errata.lean`) |
| Corollary 2.6  (lines 235–239) | `exists_const_card_rootedQuadrangles_le`, `exists_const_card_projRootedQuadrangles_le`, `exists_const_card_rootedQuadrangles_le_of_sqrt` | Repaired (`≤` → `≪`, counterexample at `p = 241` in `Errata.lean`) |
| Lemma 3.1  (lines 260–277) | `affineEnergy_eq_sum_affineEnergyAt`, `leftInvEnergy_eq_sum_leftInvEnergyAt` | Faithful |
| Lemma 3.2  (, , , lines 288–331) | `exists_const_affineEnergyAt_le`, `exists_const_affineEnergyAt_le_of_nonVertical_vertical` | Faithful |
| Theorem 3.3  & Eq.  (lines 308–315) | `Projectivization.rudnev_point_plane_incidence`, `exists_const_hyperplaneIncidences_sub_div_le_zmod` | Faithful |
| Appendix  (, , lines 481–525) | `exists_const_pointPlaneIncidences_le_beck`, `exists_const_pointPlaneIncidences_euclidean3_le_beck` | Faithful |
