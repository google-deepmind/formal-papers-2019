# Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry (`arXiv:1902.09788v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ernest K. Ryu, Robert Hannah, and Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry* (`arXiv:1902.09788v4`, *Mathematical Programming*, 2021).

## Source & Attribution

- **Title**: *Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry*
- **Author(s)**: Ernest K. Ryu, Robert Hannah, Wotao Yin
- **Copyright**: Copyright © 2021 Ernest K. Ryu, Robert Hannah, Wotao Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.09788 (`arXiv:1902.09788v4`, submitted 2019-02-26, updated 2021-06-16); DOI: https://doi.org/10.1007/s10107-021-01639-w; *Mathematical Programming* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Statement discrepancies and clarified regime hypotheses identified while formalizing
`main.tex` (*Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry*, Ernest K.
Ryu, Robert Hannah, and Wotao Yin, `arXiv:1902.09788v4`) are recorded below, each accompanied by its
compiled v4 source location, mathematical explanation, compiling Lean 4 counterexample under
standard Lean axioms satisfying all remaining hypotheses, and sharp amended theorem(s).

---

### 1. Exponent $L^2$ in the forward-step Lipschitz step-size bound $\alpha \in (0, 2\mu / L)$ vs. $\alpha \in (0, 2\mu / L^2)$ (Section 4.2.2, Fact 4, lines 2171–2180)

1. **Source location** (`arXiv:1902.09788v4`, `main.tex`, Section 4.2.2, Fact 4, lines 2171–2180,
   step-size condition at line 2173):
   > *"Assume $A$ is $\mu$-strongly monotone and $L$-Lipschitz with $0 < \mu < L < \infty$. For
   > $\alpha \in (0, 2\mu / L)$, the iterates of (FS) converge exponentially to the zero $x^\star$
   > with rate $\|x^k - x^\star\| \le (1 - 2\alpha\mu + \alpha^2 L^2)^{k/2} \|x^0 - x^\star\|$."*
2. **Explanation**: While the single-step Lipschitz inequality
   $\|x^k - x^\star\| \le (1 - 2\alpha\mu + \alpha^2 L^2)^{k/2} \|x^0 - x^\star\|$ holds for every
   $\alpha > 0$, the contraction factor $\sqrt{1 - 2\alpha\mu + \alpha^2 L^2}$ is strictly less than
   $1$ if and only if $\alpha (\alpha L^2 - 2\mu) < 0$, i.e., $\alpha \in (0, 2\mu / L^2)$. When
   $L > 1$ and $\alpha \in [2\mu / L^2, 2\mu / L)$, $1 - 2\alpha\mu + \alpha^2 L^2 \ge 1$.
   Concretely, at $\mu = 1$, $L = 2$, and $\alpha = 3 / 4 \in (0, 2\mu / L) = (0, 1)$, complex
   multiplication by $1 + i \sqrt{3}$ on $\mathbb{R}^2$ is $1$-strongly monotone and $2$-Lipschitz
   with unique zero $x^\star = 0$, yet $I - \alpha A$ multiplies norms by $\sqrt{7 / 4} > 1$, so
   for every $x^0 \ne 0$, $\|x^k - 0\| = (7 / 4)^{k/2} \|x^0\| \to +\infty$ and $x^k$ diverges.
3. **Compiling Lean counterexample** (`Papers/arxiv_1902_09788/ForwardStep.lean`):
   - `Papers.arxiv_1902_09788.erratum_forwardStep_lipschitz_step_bound`
4. **Sharp amended theorems** (`Papers/arxiv_1902_09788/ForwardStep.lean`):
   - `Papers.arxiv_1902_09788.norm_forwardStepIter_sub_le_of_stronglyMonotone_of_lipschitz` (norm
     bound for all $\alpha > 0$)
   - `Papers.arxiv_1902_09788.sqrt_one_sub_two_mul_add_sq_mul_sq_lt_one`
   - `Papers.arxiv_1902_09788.existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz`
     (exponential convergence for $\alpha \in (0, 2\mu / L^2)$)

---

### 2. Homogeneous $\min\{h, g\}$ union representation and non-SRG-fullness of binary unions (Section 3.3, lines 1772–1774 & Section 4.1, line 1949)

1. **Source location** (`arXiv:1902.09788v4`, `main.tex`, Section 3.3, lines 1772–1774: *"If $h$ and
   $g$ represent SRG-full classes $\mathcal{A}$ and $\mathcal{B}$, then $\max\{h, g\}$ represents
   $\mathcal{A} \cap \mathcal{B}$ and $\min\{h, g\}$ represents $\mathcal{A} \cup \mathcal{B}$."*
   and Section 4.1, line 1949: *"A similar result holds with the union."*):
2. **Explanation**: Although $\mathcal{G}(\mathcal{A} \cup \mathcal{B}) =
   \mathcal{G}(\mathcal{A}) \cup \mathcal{G}(\mathcal{B})$ holds unconditionally, the union
   $\mathcal{A} \cup \mathcal{B}$ of SRG-full classes need not be SRG-full, and $\min\{h, g\}$
   (being nonnegative-homogeneous, hence representing an SRG-full class by Theorem 3.2) represents
   the SRG-full hull
   $\overline{\mathcal{A} \cup \mathcal{B}}^{\mathrm{SRG}} = \{A \mid \mathcal{G}(A) \subseteq
   \mathcal{G}(\mathcal{A} \cup \mathcal{B})\}$ rather than $\mathcal{A} \cup \mathcal{B}$.
   Concretely, $\mathcal{M}$ ($h(a, b, c) = -c$) and $-\mathcal{M}$ ($g(a, b, c) = c$) are SRG-full
   with $\mathcal{G}(\mathcal{M} \cup (-\mathcal{M})) = \overline{\mathbb{C}}$, and
   $A(x_1, x_2) = (x_1, -x_2)$ on $\mathbb{R}^2$ satisfies $\min(-c, c) = -|c| \le 0$ on all
   evaluation pairs while belonging to neither $\mathcal{M}$ nor $-\mathcal{M}$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1902_09788/ForwardStep.lean`):
   - `Papers.arxiv_1902_09788.not_representsClass_min_union_of_monotone`
   - `Papers.arxiv_1902_09788.monotoneClass_union_neg_ssubset_srgClosure`
4. **Sharp amended theorems** (`Papers/arxiv_1902_09788/ForwardStep.lean`):
   - `Papers.arxiv_1902_09788.classSRG_union`, `Papers.arxiv_1902_09788.finiteClassSRG_union`
   - `Papers.arxiv_1902_09788.srgClosure`, `Papers.arxiv_1902_09788.isSRGFull_srgClosure`
   - `Papers.arxiv_1902_09788.representsClass_srgClosure_union_of_min`

---

### 3. Sub-optimality of $B = 0$ in the Section 4.6 tight Douglas–Rachford lower-bound construction (Section 4.6, lines 4649–4706)

1. **Source location** (`arXiv:1902.09788v4`, `main.tex`, Section 4.6, lines 4702–4706):
   > *"Finally, if $B = 0$, then the fixed-point iteration
   > $z^{k+1} = \bigl(\tfrac{1}{2}I + \tfrac{1}{2}(2J_{\alpha A} - I)(2J_{\alpha B} - I)\bigr) z^k$
   > converges at the exact rate given by Fact 11."*
2. **Explanation**: For every $0 < \beta$, $0 < \mu < 1 / \beta$, and $\alpha > 0$, the extreme
   reflected-resolvent eigenvalue $z$ in lines 4649–4663 has $|z| = R =
   \sqrt{1 - \frac{4\alpha\mu}{1 + 2\alpha\mu + \alpha^2\mu/\beta}}$ and strictly positive imaginary
   part $\mathrm{Im}\, z = \frac{2\alpha\sqrt{(1 - \mu\beta)\mu/\beta}}{1 + 2\alpha\mu +
   \alpha^2\mu/\beta} > 0$. Setting $B = 0$ gives $2J_{\alpha B} - I = I$, so the Douglas–Rachford
   operator corresponds to complex multiplication by $\frac{1 + z}{2}$. Because $1$ and $z$ are not
   positively collinear ($\mathrm{Im}\, z > 0$), the strict triangle inequality yields
   $\bigl|\frac{1 + z}{2}\bigr| < \frac{1 + |z|}{2} = \frac{1}{2} + \frac{1}{2} R$ for all
   parameters. Replacing $B = 0$ by the skew-symmetric maximal monotone operator $B \in \mathcal{M}$
   whose reflected resolvent multiplies by $\bar{z} / |z|$ rotates $z$ onto $+R$ and achieves exact
   equality $\|z^k - z^\star\| = (\frac{1}{2} + \frac{1}{2} R)^k \|z^0 - z^\star\|$ for every $k$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1902_09788/Splitting.lean`):
   - `Papers.arxiv_1902_09788.appendixA5_erratum_zero_partner_strictly_faster`
4. **Sharp amended theorems** (`Papers/arxiv_1902_09788/Splitting.lean`):
   - `Papers.arxiv_1902_09788.appendixA5_extreme_operator_spec` (exact rate $R$ for
     $2J_{\alpha A} - I$)
   - `Papers.arxiv_1902_09788.appendixA5_sharp_repaired_partner` (exact rate
     $\frac{1}{2} + \frac{1}{2} R$ for Douglas–Rachford with skew-symmetric maximal monotone
     $B \in \mathcal{M}$)

---

### 4. Step-size condition $\alpha \le \gamma$ ($\alpha / \gamma \le 1$) in Theorem 5.2 Part 2 (Section 5.2, Theorem 5.2, lines 5002–5027 & line 5834)

1. **Source location** (`arXiv:1902.09788v4`, `main.tex`, Section 5.2, Theorem 5.2, lines 5002–5027
   and proof line 5834):
   > *"If $1 / \gamma > L$ and $\theta \in (0, 1)$, then $D_{\alpha, \theta}(\mathcal{A},
   > \mathcal{B}) \subseteq \mathcal{L}_R$ for
   > $R = \sqrt{1 - \frac{4\theta(1 - \theta)(1 - \gamma L)^2}{(1 + \gamma^2/\alpha^2)(1 + \alpha^2 L^2)}}$."*
   > Line 5029 proves the case $\alpha / \gamma < 1$ and $\alpha L < 1$, and line 5834 states:
   > *"The result for the cases $\alpha / \gamma \ge 1$ or $\alpha L \ge 1$ and for the operator
   > $D_{\alpha,\theta}(\mathcal{B},\mathcal{A})$ follows from similar reasoning."*
2. **Explanation**: Let $a = \alpha / \gamma$. For $A = \gamma^{-1} I \in
   \mathcal{M} \cap (\mathcal{L}_\gamma)^{-1}$, $2J_{\alpha A} - I = \frac{1 - a}{1 + a} I$. Since
   $$\frac{1 - a}{1 + a} - \frac{1 - a^2}{1 + a^2} = \frac{2a(a - 1)}{(1 + a)(1 + a^2)},$$
   when $a = \alpha / \gamma > 1$ ($\alpha > \gamma$) the circular boundary of
   $\mathcal{G}(2J_{\alpha \mathcal{A}} - I)$ bulges to the right of the vertical chord through
   $\cos \varphi_A = \frac{1 - a^2}{1 + a^2}$, violating the outer bound $\overline{S_A}$ used in
   lines 5150–5157. Concretely, at $(\gamma, L, \alpha, \theta) = (1, \frac{1}{20}, 2, \frac{1}{10})$
   ($1 / \gamma = 1 > \frac{1}{20} = L$, $\theta \in (0, 1)$) with $A = I$ and $B = 0$,
   $D_{\alpha, \theta}(A, B) = D_{\alpha, \theta}(B, A) = \frac{13}{15} I$, whose squared Lipschitz
   modulus $\frac{169}{225} \approx 0.7511$ exceeds $R^2 = \frac{9376}{12625} \approx 0.7427$.
   More generally, for every $0 < \gamma < \alpha$, sending $L \to 0^+$ and $\theta \to 0^+$ yields
   $w^2 - R^2 = 4\theta \bigl[\frac{a(a - 1)}{(1 + a^2)(1 + a)} + O(\theta + L)\bigr] > 0$.
   Conversely, when $\alpha \le \gamma$ (which together with $L < 1 / \gamma$ automatically implies
   $\alpha L < \alpha / \gamma \le 1$), both inclusions
   $D_{\alpha, \theta}(\mathcal{A}, \mathcal{B}) \subseteq \mathcal{L}_R$ and
   $D_{\alpha, \theta}(\mathcal{B}, \mathcal{A}) \subseteq \mathcal{L}_R$ hold sharply.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1902_09788/MetricSubregularity.lean`):
   - `Papers.arxiv_1902_09788.erratum_drsSubreg_rational_disproof`
   - `Papers.arxiv_1902_09788.erratum_drsSubreg_exists_not_subset_of_gt`
4. **Sharp amended theorems** (`Papers/arxiv_1902_09788/MetricSubregularity.lean`):
   - `Papers.arxiv_1902_09788.drs_subreg_contraction_subset_of_le`
   - `Papers.arxiv_1902_09788.drs_subreg_contraction_swapped_subset_of_le`
   - `Papers.arxiv_1902_09788.drs_subreg_contraction_tight`,
     `Papers.arxiv_1902_09788.drs_subreg_contraction_swapped_tight` (tightness for all
     $\alpha > 0$)

---

### 5. Generalized closed disks vs. Euclidean disks and half-planes under relational inversion (Appendix B, lines 6128–6134 & Theorem B.1, lines 6166–6197)

1. **Source location** (`arXiv:1902.09788v4`, `main.tex`, Appendix B, lines 6128–6134: *"$B_i$ is a
   disk or a half-space"* at line 6131, Theorem B.1 at lines 6166–6170, and proof line 6188):
2. **Explanation**: Under the literal Euclidean reading where each $B_i$ is a closed Euclidean disk
   $\{z \in \mathbb{C} \mid |z - z_0| \le r\}$ or a closed half-plane
   $\{z \in \mathbb{C} \mid \mathrm{Re}(\bar{v} z) + d \le 0\} \cup \{\infty\}$, every finite
   intersection $B_1 \cap \dots \cap B_k$ has a convex finite part in $\mathbb{C}$. However, for any
   $L > 0$, $\mathcal{L}_L$ has circle number $1$ while $(\mathcal{G}(\mathcal{L}_L))^{-1} =
   \{z \in \mathbb{C} \mid |z| \ge 1 / L\} \cup \{\infty\}$ (an exterior disk, cf. Section 2,
   Figure 2) has non-convex finite part in $\mathbb{C}$ and therefore naive circle number
   $\infty \ne 1$. Interpreting the generating regions on $\overline{\mathbb{C}}$ as generalized
   closed disks (closed disks, closed half-planes with $\infty$, and closed exterior disks
   $\{|z - z_0| \ge r\} \cup \{\infty\}$, consistent with Section 2) restores exact invariance under
   $\alpha \mathcal{A}$, $\mathcal{A} \alpha$, $I + \mathcal{A}$, and $\mathcal{A}^{-1}$ as well as
   Corollary 3 (lines 6198–6202).
3. **Compiling Lean counterexamples** (`Papers/arxiv_1902_09788/CircleNumber.lean`):
   - `Papers.arxiv_1902_09788.naiveCircleNumber_classInv_lipschitzClass_eq_top`
   - `Papers.arxiv_1902_09788.naiveCircleNumber_classInv_lipschitzClass_ne`
4. **Sharp amended theorems** (`Papers/arxiv_1902_09788/{GeneralizedDisks,CircleNumber}.lean`):
   - `Papers.arxiv_1902_09788.IsGeneralizedClosedDisk`,
     `Papers.arxiv_1902_09788.circleNumber`
   - `Papers.arxiv_1902_09788.circleNumber_classSmul`,
     `Papers.arxiv_1902_09788.circleNumber_classCompSmul`,
     `Papers.arxiv_1902_09788.circleNumber_classShiftId`,
     `Papers.arxiv_1902_09788.circleNumber_classInv`,
     `Papers.arxiv_1902_09788.circleNumber_applyClass`
   - `Papers.arxiv_1902_09788.not_exists_opMobiusMap_monotoneClass_eq_inter_lipschitzClass`

---

### 6. Exponent $L^2$ in the nonnegative-homogeneous representation $h(a, b, c) = a - L b$ vs. $h(a, b, c) = a - L^2 b$ of $\mathcal{L}_L$ (Section 3.3, Theorem 3.2 & fourth bullet, lines 1726–1771)

1. **Source location** (`arXiv:1902.09788v4`, `main.tex`, Section 3.3, Theorem 3.2 and bullet list,
   lines 1726–1771, fourth bullet at line 1769):
   > *"An operator class $\mathcal{A}$ is SRG-full if it is defined by
   > $A \in \mathcal{A} \Leftrightarrow h(\|u - v\|^2, \|x - y\|^2, \langle u - v, x - y \rangle)
   > \le 0$ ... Respectively, ... $\mathcal{L}_L$ is represented by $h = a - Lb$,"*
2. **Explanation**: Because Theorem 3.2 evaluates $h(a, b, c)$ on the squared norms
   $a = \|u - v\|^2$ and $b = \|x - y\|^2$, the inequality $a - L b \le 0$ ($L \ge 0$) is
   $\|u - v\|^2 \le L \|x - y\|^2$, which characterizes $\mathcal{L}_{\sqrt{L}}$ rather than
   $\mathcal{L}_L$. Consequently, for every $L > 0$ with $L \ne 1$, $h(a, b, c) = a - L b$ does not
   represent $\mathcal{L}_L$; the nonnegative-homogeneous function representing $\mathcal{L}_L$
   ($L \ge 0$) is $h(a, b, c) = a - L^2 b$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_1902_09788/ForwardStep.lean`):
   - `Papers.arxiv_1902_09788.not_representsClass_linear_lipschitzClass`
   - `Papers.arxiv_1902_09788.representsClass_linear_lipschitzClass_sqrt`
4. **Sharp amended theorem** (`PaperLib/Optimization/ScaledRelativeGraph/Representations.lean`):
   - `MonotoneOperator.representsClass_lipschitzClass`

## Scope

- Every definition, lemma, proposition, theorem, corollary, convergence `Fact`, and appendix result in `main.tex` (`arXiv:1902.09788v4`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or open-conjecture hypotheses.
- Reusable Scaled Relative Graph operator-class theory is developed in `PaperLib.Optimization.ScaledRelativeGraph.{Basic,Classes,Arc,Subdifferential,Representations,Composition}`, while all paper-specific theorems, iterative convergence analyses, sharpness/lower-bound constructions, circle-number invariants, metric-subregularity impossibility/contraction theorems, and infinite-dimensional witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ are isolated inside `namespace Papers.arxiv_1902_09788` across the 9 modules under `Papers/arxiv_1902_09788/`.

## Mathematical Overview

1. **Scaled Relative Graph Theory & Operator-Class Calculus (`PaperLib.Optimization.ScaledRelativeGraph`)**:
   - Extended complex plane `OnePoint ℂ` operations, zeroed vector angle `zeroedAngle` with spherical triangle inequalities (Appendix C, Fact 17), set-valued operator SRGs (`srg`, `finiteSRG`), universe-polymorphic bundled Hilbert-space operator classes (`HilbertOperator.{u}`, `classSRG`, `finiteClassSRG`, `IsSRGFull`), and nonnegative-homogeneous 3-variable class representations (`IsNonnegHomogeneous3`, `RepresentsClass`, `isSRGFull_of_representsClass`).
   - Exact SRGs of Lipschitz (`lipschitzClass`), $\theta$-averaged (`averagedClass`), monotone (`monotoneClass`), $\mu$-strongly monotone (`stronglyMonotoneClass`), $\beta$-cocoercive (`cocoerciveClass`), and convex subdifferential classes (`convexSubdiffClass`, `stronglyConvexSubdiffClass`, `smoothConvexSubdiffClass`, `stronglyConvexSmoothSubdiffClass`), non-SRG-fullness of subdifferential and maximal-monotone classes, strict SRG containment for $\partial \mathcal{F}_{\mu, \infty} \cap \partial \mathcal{F}_{0, L}$, intersection/scaling/translation/inversion/sum/composition SRG theorems (Theorems 4.1–4.5), and the cardioid SRG of $\mathcal{N}_{1/2} \mathcal{N}_{1/2} \subsetneq \mathcal{N}_{2/3}$ (Fact 16).
2. **Projection Formulas, Matrix Eigenvalue Containment, Stewart's Theorem & `nullClass` (`Papers/arxiv_1902_09788/Eigenvalues.lean`)**:
   - Orthogonal-projection formulas for $\mathrm{Re}\, z$ and $\mathrm{Im}\, z$ (Section 3.1, Equation (1)), covering-space homotopy proof of $\Lambda(A) \subseteq \mathcal{G}(A)$ for real $n \times n$ matrices when $n = 1$ or $n \ge 3$ (Theorem 3.1) with $n = 2$ counterexample and $n = 3$ non-real witness, Stewart's cevian identity (Appendix C), and the degenerate SRG-full class `nullClass` ($\mathcal{A}_{\mathrm{null}}$, Appendix A.3).
3. **Gradient Descent & Forward-Step Iterations (`Papers/arxiv_1902_09788/ForwardStep.lean`)**:
   - Binary SRG union laws, SRG-full hull `srgClosure` amending the Section 3.3 / Section 4.1 $\min\{h, g\}$ union claim, SRG averagedness and Krasnosel'skiĭ–Mann weak convergence of gradient descent (Section 4.2.1, Fact 1), tight forward-step SRG Lipschitz moduli and exponential convergence rates for $\partial \mathcal{F}_{\mu, L}$ (Facts 2–3), $\mathcal{M}_\mu \cap \mathcal{L}_L$ (Section 4.2.2, Facts 4–5, with disproof for $\alpha \in (0, 2\mu / L)$ and adjusted step-size regime $\alpha \in (0, 2\mu / L^2)$), and $\mathcal{M}_\mu \cap \mathcal{C}_\beta$ (Facts 6–7), plus joint infinite-dimensional non-vacuity witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$.
4. **Proximal Point, Douglas–Rachford Splitting, Alternating Projections & Lower Bounds (`Papers/arxiv_1902_09788/{SplittingCore,Splitting}.lean`)**:
   - Tight resolvent Lipschitz bound $\frac{1}{1 + \alpha\mu}$ (Section 4.3.2, Fact 9) and proximal-point convergence (Fact 8), Lions–Mercier weak convergence of Douglas–Rachford splitting via $\mathcal{G}(2J_{\alpha \mathcal{M}} - I) \subseteq \overline{B}(0, 1)$ (Section 4.3.3, Fact 10), tight reflected-resolvent contraction bounds on $\mathcal{M}_\mu \cap \mathcal{C}_\beta$ (Facts 11–12) and $\partial \mathcal{F}_{\mu, L}$ (Facts 13–14), Section 4.6 extreme $2 \times 2$ operator (disproving the $B = 0$ claim and constructing the skew-symmetric maximal-monotone partner achieving exact equality), $(2/3)$-averagedness and weak convergence of alternating convex projections (Section 4.5.1, Fact 15), and joint $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses.
5. **Generalized Closed Disks & Invariant Circle Numbers (`Papers/arxiv_1902_09788/{GeneralizedDisks,CircleNumber}.lean`)**:
   - Extended-complex quadratic regions and generalized closed disks on `OnePoint ℂ` (Section 2, Figure 2), disproof of naive Euclidean disk/half-plane circle-number invariance under inversion on $\mathcal{L}_L$, Möbius invariance of the generalized circle number (Appendix B, Theorem B.1), and impossibility of operator-Möbius bijections mapping $\mathcal{M}$ onto $\mathcal{M} \cap \mathcal{L}_L$ across Hilbert spaces or in dimension $\ge 2$ (Corollary 3), alongside a $1$-dimensional sharpness witness on $\mathbb{R}$.
6. **Insufficiency of Metric Subregularity for Linear Convergence (`Papers/arxiv_1902_09788/{MetricSubregularityCore,MetricSubregularity,MetricSubregularityWitnesses}.lean`)**:
   - Inverse-Lipschitz operator characterization and SRG (Section 5.1), extended-distance-guarded `IsMetricallySubregularAt` and calmness equivalence `isMetricallySubregularAt_iff_isCalmAt_opInv`, DRS strict-contraction impossibility theorems (Section 5.2, Theorem 5.1, Corollary 1, Theorem 5.2 Part 1, Corollary 2), sharp DRS contraction factor `drsSubregRate` when $1 / \gamma > L$ (Theorem 5.2 Part 2, with compiling disproofs when $\alpha > \gamma$ and sharp amended inclusion when $\alpha \le \gamma$), and infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses.

## Section-to-Module Mapping

| Paper Item (`main.tex`, `arXiv:1902.09788v4`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Inversive geometry & Fig. 2–3 (lines 710–933) | `Papers/arxiv_1902_09788/GeneralizedDisks.lean` | `quadRegion`, `IsGeneralizedClosedDisk`, `isGeneralizedClosedDisk_iff_cases`, `IsGeneralizedClosedDisk.invSet` |
| Sec. 3.1, Eq. (1) (lines 1082–1095) | `Papers/arxiv_1902_09788/Eigenvalues.lean` | `srgPoint_re_eq_sign_mul_norm_starProjection`, `srgPoint_im_eq_pm_norm_starProjection_orthogonal`, `abs_srgPoint_im_eq_norm_starProjection_orthogonal` |
| Sec. 3.1, Thm. 3.1 (lines 1197–1261) | `Papers/arxiv_1902_09788/Eigenvalues.lean` | `matrixComplexSpectrum_subset_finiteSRG`, `coe_image_matrixComplexSpectrum_subset_srg`, `not_matrixComplexSpectrum_subset_finiteSRG_two`, `exists_nonreal_eigenvalue_mem_finiteSRG_three` |
| Sec. 3.1, Lem. 1 (lines 1272–1400) | `PaperLib/Optimization/ScaledRelativeGraph/Representations.lean` | `complexMulOp`, `inftyOriginOp`, `srg_complexMulOp`, `finiteSRG_complexMulOp`, `srg_inftyOriginOp` |
| Sec. 3.2, Prop. 1 (lines 1417–1543) | `PaperLib/Optimization/ScaledRelativeGraph/Classes.lean` | `classSRG_lipschitzClass`, `classSRG_averagedClass`, `classSRG_monotoneClass`, `classSRG_stronglyMonotoneClass`, `classSRG_cocoerciveClass` |
| Sec. 3.2, Prop. 2 (lines 1547–1639) | `PaperLib/Optimization/ScaledRelativeGraph/Subdifferential.lean` | `classSRG_convexSubdiffClass`, `classSRG_stronglyConvexSubdiffClass`, `classSRG_smoothConvexSubdiffClass`, `classSRG_stronglyConvexSmoothSubdiffClass` |
| Sec. 3.3, Thm. 3.2, $\max/\min$ & non-SRG-fullness of $\partial \mathcal{F}$ (lines 1726–1884) | `PaperLib/Optimization/ScaledRelativeGraph/{Representations,Subdifferential}.lean`, `Papers/arxiv_1902_09788/ForwardStep.lean` | `IsNonnegHomogeneous3`, `RepresentsClass`, `isSRGFull_of_representsClass`, `representsClass_lipschitzClass`, `not_representsClass_linear_lipschitzClass`, `RepresentsClass.inter_max`, `representsClass_srgClosure_union_of_min`, `not_representsClass_min_union_of_monotone`, `not_isSRGFull_convexSubdiffClass`, `not_isSRGFull_stronglyConvexSmoothSubdiffClass` |
| Sec. 4.1, Thm. 4.1 & union remark (lines 1933–1974) | `PaperLib/Optimization/ScaledRelativeGraph/Classes.lean`, `Papers/arxiv_1902_09788/ForwardStep.lean` | `isSRGFull_inter`, `classSRG_inter_of_isSRGFull`, `classSRG_union`, `srgClosure`, `monotoneClass_union_neg_ssubset_srgClosure` |
| Sec. 4.2, Thm. 4.2 (lines 1985–2014) | `PaperLib/Optimization/ScaledRelativeGraph/{Basic,Classes,Representations}.lean` | `classSRG_classSmul`, `classSRG_classCompSmul`, `classSRG_classShiftId`, `IsSRGFull.classSmul`, `IsSRGFull.classCompSmul`, `IsSRGFull.classShiftId` |
| Sec. 4.2.1, Eq. (GD), Facts 1–3 (lines 2028–2146) | `Papers/arxiv_1902_09788/ForwardStep.lean` | `exists_tendsto_toWeakSpace_gradDescentIter_of_exists_isMinOn`, `existsUnique_isMinOn_and_tendsto_gradDescentIter`, `forwardStepClass_stronglyConvexSmoothSubdiffClass_lipschitz_tight` |
| Sec. 4.2.2, Eq. (FS), Facts 4–7 (lines 2153–2744; App. C, lines 6276–6601) | `Papers/arxiv_1902_09788/ForwardStep.lean` | `erratum_forwardStep_lipschitz_step_bound`, `existsUnique_zero_and_tendsto_forwardStepIter_of_lipschitz`, `forwardStepClass_stronglyMonotone_inter_lipschitz_tight`, `existsUnique_zero_and_tendsto_forwardStepIter_of_isCocoercive`, `forwardStepClass_stronglyMonotone_inter_cocoercive_tight` |
| Sec. 4.3.1–4.3.2, Thm. 4.3, Eq. (PP), Facts 8–9 (lines 2765–2954) | `PaperLib/Optimization/ScaledRelativeGraph/Classes.lean`, `Papers/arxiv_1902_09788/SplittingCore.lean` | `classSRG_classInv`, `IsSRGFull.classInv`, `existsUnique_zeroSet_and_tendsto_proxPointIter`, `classResolvent_stronglyMonotoneClass_subset_lipschitzClass`, `not_classResolvent_stronglyMonotoneClass_subset_lipschitzClass_of_lt` |
| Sec. 4.3.3, Eq. (DR), Facts 10–14 (lines 2958–3383; App. C, lines 6649–6998) | `Papers/arxiv_1902_09788/{SplittingCore,Splitting}.lean` | `exists_mem_fixedPoints_tendsto_toWeakSpace_douglasRachfordIter`, `existsUnique_fixedPoints_douglasRachfordStep_of_sm_coco`, `reflectedResolventClass_inter_subset_lipschitzClass`, `existsUnique_fixedPoints_douglasRachfordStep_subdiff`, `douglasRachfordStep_subdifferential_eq_proximalOp`, `reflectedResolventClass_stronglyConvexSmoothSubdiffClass_subset_lipschitzClass` |
| Sec. 4.4, Thm. 4.4 (lines 3396–3570) | `PaperLib/Optimization/ScaledRelativeGraph/Composition.lean` | `HasChordProperty`, `finiteClassSRG_add_subset_classAdd`, `finiteClassSRG_classAdd_eq`, `classSRG_classAdd_eq`, `finiteClassSRG_add_ssubset_classAdd_imagUnitClass` |
| Sec. 4.5, Thm. 4.5, Sec. 4.5.1, Eq. (AP), Facts 15–16 (lines 3578–4495; App. C, lines 6999–7668) | `PaperLib/Optimization/ScaledRelativeGraph/{Arc,Composition}.lean`, `Papers/arxiv_1902_09788/Splitting.lean` | `HasArcProperty`, `finiteClassSRG_mul_subset_classComp`, `finiteClassSRG_classComp_eq`, `classSRG_classComp_comm`, `exists_mem_inter_tendsto_toWeakSpace_altProjIter`, `cardioidSet`, `finiteClassSRG_classComp_averagedClass_half`, `classComp_averagedClass_half_ssubset_two_thirds` |
| Sec. 4.6, Tightness and constructing lower bounds (lines 4514–4710) | `Papers/arxiv_1902_09788/Splitting.lean` | `extremeOpComplex`, `appendixA5_extreme_operator_spec`, `appendixA5_erratum_zero_partner_strictly_faster`, `appendixA5_sharp_repaired_partner` |
| Sec. 5.1–5.2, Thm. 5.1, Cor. 1, Thm. 5.2, Cor. 2 (lines 4714–5844) | `Papers/arxiv_1902_09788/{MetricSubregularityCore,MetricSubregularity,MetricSubregularityWitnesses}.lean` | `IsMetricallySubregularAt`, `isMetricallySubregularAt_iff_isCalmAt_opInv`, `drs_impossibility_inv_lipschitz`, `exists_metrically_subregular_drs_not_contraction`, `drs_impossibility_inv_lipschitz_mono_lip`, `erratum_drsSubreg_rational_disproof`, `drs_subreg_contraction_subset_of_le`, `exists_metrically_subregular_mono_lip_drs_not_contraction`, `exists_l2_sharp_contraction_witness` |
| App. A.1 & A.3, Maximality, $\mathcal{A}_{\mathrm{null}}$ & strict subdiff intersection (lines 5950–6125) | `PaperLib/Optimization/ScaledRelativeGraph/{Classes,Subdifferential}.lean`, `Papers/arxiv_1902_09788/Eigenvalues.lean` | `not_isSRGFull_maximalMonotoneClass`, `nullClass`, `isSRGFull_nullClass`, `classSRG_inter_subdiffClass_ssubset_inter_classSRG` |
| App. B, Thm. B.1 & Cor. 3 (lines 6126–6209) | `Papers/arxiv_1902_09788/{GeneralizedDisks,CircleNumber}.lean` | `IsGeneralizedClosedDisk`, `naiveCircleNumber_classInv_lipschitzClass_eq_top`, `circleNumber_applyClass`, `not_exists_opMobiusMap_monotoneClass_eq_inter_lipschitzClass` |
| App. C, Fact 17 (Spherical triangle inequality, lines 6214–6274) & Stewart's theorem (lines 6605–6644) | `PaperLib/Optimization/ScaledRelativeGraph/Basic.lean`, `Papers/arxiv_1902_09788/Eigenvalues.lean` | `zeroedAngle_sub_le_and_le_add`, `stewart_cevian_identity`, `stewart_length_identity` |
