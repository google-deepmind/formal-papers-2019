# Urysohn Lemmas in Topological Vector Spaces (`arXiv:1902.08591v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: S. Ramkumar and C. Ganesa Moorthy
**Source**: [arXiv:1902.08591v1](https://arxiv.org/abs/1902.08591) (`main.tex`, submitted 2019-02-20)
**Lean module root**: `Papers.arxiv_1902_08591` (`Papers/arxiv_1902_08591/*.lean`)
**Dependencies**: `Mathlib`

## Source & Attribution

- **Title**: *Urysohn Lemmas in Topological Vector Spaces*
- **Author(s)**: S. Ramkumar, C. Ganesa Moorthy
- **Copyright**: Copyright © 2019 S. Ramkumar, C. Ganesa Moorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.08591 (`arXiv:1902.08591v1`, submitted 2019-02-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record three statement and proof discrepancies in S. Ramkumar and C. Ganesa Moorthy,
*Urysohn Lemmas in Topological Vector Spaces* (`arXiv:1902.08591v1`,
`main.tex`, submitted 2019-02-20), together with compiling Lean
counterexamples on canonical `Mathlib` carriers and amended theorems.

### 1. Proposition 7: Convex vs. Quasiconvex Complete Regularity

1. **Source location**:
   - `main.tex`, Section *Main Results*, Proposition 7
     (`lines 56–59`):
     > *"Every convex subset of a locally convex space is convex completely regular, when it
     > contains more than one point."*
     >
     > *"Proof: ... Define a map $f:A\to [0,1]$ by $f(y)=\min\{p(x-y),\ 1\}$. Then $f$ is
     > continuous convex mapping such that $f(x)=0$ and $f(y)=1$, for every $y\in A\backslash B$."*

2. **Note**:
   Truncating a convex seminorm distance $y \mapsto p(x - y)$ at $1$ preserves quasiconvexity (all
   sublevel sets are either seminorm balls intersected with $A$ or all of $A$), but does **not**
   preserve convexity: on $A = [0, 2] \subseteq \mathbb{R}$ (or $A = \mathbb{R}$) with $p(t) =
   \lvert t \rvert$ and $x = 0$, the map $f(y) = \min\{\lvert y \rvert, 1\}$ satisfies $f(0) = 0$,
   $f(1) = 1$, $f(2) = 1$, so $f(1) = 1 > \frac{1}{2} = \frac{1}{2} f(0) + \frac{1}{2} f(2)$.

   Moreover, no continuous **convex** function $f : A \to [0, 1]$ can separate $x = 0$ from
   $A \setminus B = [1, 2]$ for the open convex neighborhood $B = [0, 1)$ of $0$ in $A = [0, 2]$
   (or $B = (-1, 1)$ in $A = \mathbb{R}$), because $f(0) = 0$ and $f(1) = f(2) = 1$ immediately
   contradict $f(\frac{1}{2} \cdot 0 + \frac{1}{2} \cdot 2) \le \frac{1}{2} f(0) + \frac{1}{2}
   f(2) = \frac{1}{2}$. (In addition, literal image equality $f(A \setminus B) = \{1\}$ requires
   $B \subsetneq A$ even when $A$ has more than one point.)

3. **Compiling Lean counterexamples** (`Papers/arxiv_1902_08591/Errata.lean`):
   - `Papers.arxiv_1902_08591.not_convexOn_Icc_min_norm_one` and
     `Papers.arxiv_1902_08591.not_convexOn_min_norm_one`: disprove convexity of
     $y \mapsto \min(\lvert y \rvert, 1)$ on $[0, 2]$ and $\mathbb{R}$.
   - `Papers.arxiv_1902_08591.nontrivial_Icc_zero_two`,
     `Papers.arxiv_1902_08591.convex_Icc_zero_two`,
     `Papers.arxiv_1902_08591.not_isConvexCompletelyRegular_Icc_two`, and
     `Papers.arxiv_1902_08591.not_isConvexCompletelyRegular_univ`: show that both the nontrivial
     compact convex interval $[0, 2] \subseteq \mathbb{R}$ and $\mathbb{R}$ itself fail
     `IsConvexCompletelyRegular`.

4. **Amended statements** (`Papers/arxiv_1902_08591/Separation.lean`):
   - `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_of_convex`,
     `Papers.arxiv_1902_08591.WithSeminorms.isQuasiconvexCompletelyRegular_of_convex`, and
     `Papers.arxiv_1902_08591.exists_continuous_quasiconvex_point_sep_image`: prove that every
     convex subset of a locally convex space is **quasiconvex** completely regular
     (`IsQuasiconvexCompletelyRegular`, matching Definition 6 in `lines 53–55` and using the
     truncated continuous seminorm map $y \mapsto \min(q(x - y), 1)$).

### 2. First Urysohn lemma 8 and Second Urysohn lemma 10: Omitted Convexity of the Ambient Subset $A$

1. **Source locations**:
   - `main.tex`, First Urysohn lemma 8 (`lines 60–65`):
     > *"Let $A$ be a convex normal subset of a topological vector space $X$. Let $A_0$ be a non
     > empty closed convex subset of $A$ and $B$ be an open convex subset of $A$ containing $A_0$.
     > Then there is a continuous quasi convex function $f:A\to [0,1]$ such that $f(A_0)=\{0\}$
     > and $f(A\backslash B)=\{1\}$."*
   - `main.tex`, Second Urysohn lemma 10 (`lines 71–74`):
     > *"Let $A$ be a locally convex locally compact subset of a locally convex space. Suppose
     > further that $A$ is complete. Let $A_0$ be a compact convex subset of $A$, and $B$ be an
     > open convex subset of $A$ such that $A_0\subseteq B$. Then, there is a continuous function
     > $f:A\to [0,1]$ with compact support such that $f(A_0)=\{1\},\ f(A\backslash B)=\{0\}$, and
     > $1-f$ is a quasi convex function."*

2. **Note**:
   Definition 5 (`lines 46–52`) defines convexity and quasiconvexity for functions from a **convex**
   subset $A$ via convexity of sublevel sets $\{x \in A : f(x) < r\}$ (equivalently $\{x \in A:
   f(x) \le r\}$). However, Definition 3 (`line 36`) defines convex normality for arbitrary locally
   convex subsets $A \subseteq X$, and neither First Urysohn lemma 8 nor Second Urysohn lemma 10
   explicitly hypothesizes that $A$ is convex.

   For $A = [0, 1] \cup [2, 3] \subseteq \mathbb{R}$ (with $A_0 = \{0\}$ and $B = [0, 1]$), $A$ is
   locally convex, convex normal, compact (hence locally compact), and complete in the seminormed
   space $\mathbb{R}$, $A_0$ is nonempty, compact, closed, and convex, and $B$ is open and convex
   in $A$ with $A_0 \subseteq B$ and $A \setminus B = [2, 3] \neq \emptyset$. Yet **no** function
   $f : A \to [0, 1]$ satisfies Definition 5(ii) for $f$ or $1 - f$, since $\{x \in A: g(x) \le
   1\} = A$ is not convex. (In addition, `lines 63` and `74` of the proofs write $A \subseteq U_0$
   as a typographic slip for $A_0 \subseteq U_0$, and literal set-image equalities such as
   $f(A_0) = \{1\}$ and $f(A \setminus B) = \{0\}$ assume $A_0 \neq \emptyset$ and $B \subsetneq
   A$.)

3. **Compiling Lean counterexamples** (`Papers/arxiv_1902_08591/Errata.lean`):
   - `Papers.arxiv_1902_08591.twoIntervalUnion` ($[0, 1] \cup [2, 3] \subseteq \mathbb{R}$),
     `Papers.arxiv_1902_08591.not_convex_twoIntervalUnion`,
     `Papers.arxiv_1902_08591.isLocallyConvexSubset_twoIntervalUnion`,
     `Papers.arxiv_1902_08591.isConvexNormal_twoIntervalUnion`,
     `Papers.arxiv_1902_08591.locallyCompactSpace_twoIntervalUnion`,
     `Papers.arxiv_1902_08591.isComplete_twoIntervalUnion`, and
     `Papers.arxiv_1902_08591.withSeminorms_real`, together with `twoIntervalUnionA0` and
     `twoIntervalUnionB`.
   - `Papers.arxiv_1902_08591.not_exists_quasiconvexOn_twoIntervalUnion` and
     `Papers.arxiv_1902_08591.not_exists_one_sub_quasiconvexOn_twoIntervalUnion`: prove no function
     on `twoIntervalUnion` satisfies `QuasiconvexOn ℝ twoIntervalUnion`.

4. **Amended statements** (`Papers/arxiv_1902_08591/Urysohn.lean`):
   - `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one` and
     `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one_image`: prove
     First Urysohn lemma 8 with the explicit convexity assumption `Convex ℝ A` (generalized to
     arbitrary nonempty closed $A_0 \subseteq A$).
   - `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex`,
     `Papers.arxiv_1902_08591.WithSeminorms.exists_continuous_hasCompactSupport_quasiconvex`, and
     `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex_image`: prove Second
     Urysohn lemma 10 with `Convex ℝ A` restored (and omitting redundant `IsLocallyConvexSubset`,
     uniform completeness, and `A₀.Nonempty` hypotheses in the `EqOn` form).

### 3. Proofs of Proposition 4 and Lemma 9: Openness of Convex Hulls in Subspace Topology

1. **Source locations**:
   - `main.tex`, Proof of Proposition 4 (`lines 42–44`):
     > *"Since $A_0$ is compact, find a finite subset $\{x_1, x_2 \cdots x_n\}$ of $A_0$ such that
     > $A_0 \subseteq \bigcup_{i=1}^n (x_i + U_{x_i}) \cap A$. The convex hull $C$ of right hand
     > side of (1) is open in $A$ and it is contained in $B$."*
   - `main.tex`, Proof of Lemma 9 (`lines 69–70`):
     > *"Find a finite subset $\{x_1, x_2 \cdots x_n\}$ of $A_0$ such that $A_0 \subseteq
     > \bigcup_{i=1}^n (x_i + U_{x_i}) \cap A$. The convex hull $C$ of right hand side of (2) is
     > open in $A$ and it is contained in $B$."*

2. **Note**:
   Although the convex hull of an open subset of the ambient topological vector space $X$ is open
   in $X$, the convex hull of a union of relatively open subsets of a convex subset $A \subseteq X$
   need **not** be open in the subspace topology on $A$. On the compact convex set
   $$A = \left\{(x, y, z) \in \mathbb{R}^3 : x \in [0, 1],\; \lvert y \rvert \le 1,\;
   z \in [0, 1],\; y^2 \le \left(\tfrac{z}{4} + 1 - \lvert 2x - 1 \rvert\right) z\right\}$$
   with compact convex $A_0 = [0, 1] \times \{0\} \times \{1\} \subseteq B := A$, the three open
   convex symmetric neighborhoods $U_1 = U_2 = \{v : \lvert v_0 \rvert < \frac{1}{4}\}$ around
   $(0, 0, 1), (1, 0, 1)$ and $U_3 = \{v: \lvert v_0 \rvert < \frac{1}{3},\, \lvert v_1 \rvert <
   \frac{1}{2},\, \lvert v_2 \rvert < \frac{1}{2}\}$ around $(\frac{1}{2}, 0, 1)$ cover $A_0$ in
   $A$ with compact closures in $B$, yet every point in $O = \bigcup_{i=1}^3 (x_i + U_i) \cap A$
   (and hence in $\mathrm{conv}(O)$) satisfies $z \ge \frac{4}{3} y^2$, so
   $(\frac{1}{2}, 0, 0) \in \mathrm{conv}(O)$ is approached by
   $(\frac{1}{2}, t, t^2) \in A \setminus \mathrm{conv}(O)$ as $t \to 0^+$.
   (In addition, Proposition 4's proof restricts $A_0$ to be convex, whereas Definition 3 requires
   only that $A_0$ is nonempty and closed.)

3. **Compiling Lean counterexample** (`Papers/arxiv_1902_08591/Errata.lean`):
   - `Papers.arxiv_1902_08591.parabolaHornSet`, `Papers.arxiv_1902_08591.convex_parabolaHornSet`,
     `Papers.arxiv_1902_08591.isCompact_parabolaHornSet`,
     `Papers.arxiv_1902_08591.parabolaHornA0_subset_cover`,
     `Papers.arxiv_1902_08591.convexHull_parabolaHornCover_subset`, and
     `Papers.arxiv_1902_08591.not_isOpen_convexHull_cover_parabolaHornSet`.

4. **Repaired proofs for the intact statements** (`Papers/arxiv_1902_08591/Separation.lean`):
   - `Papers.arxiv_1902_08591.isConvexNormal_of_isCompact_convex` (Proposition 4, for arbitrary
     nonempty closed $A_0$) and `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure`
     (Lemma 9) avoid the openness claim by constructing a single uniform symmetric convex open
     neighborhood $W$ of $0$ in $X$ and taking $C = (K + W) \cap A$ (with
     $K = \mathrm{cl}_A(\mathrm{conv}(A_0))$ in Proposition 4 and $K = A_0$ in Lemma 9), which is
     automatically open in $A$ as a union of translates of $W$ intersected with $A$.

## Canonical Carriers

Built directly on `Mathlib` types (`LocallyConvexSpace`, `WithSeminorms`, `SeminormFamily`, `Seminorm`, `Convex`, `ConvexOn`, `QuasiconvexOn`, `Urysohns.CU`, `C(A, ℝ)`, `HasCompactSupport`, `EuclideanSpace ℝ (Fin n)`, and subtype subspace topologies). All declarations live in `namespace Papers.arxiv_1902_08591` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Statement Notes

This formalization covers all definitions, propositions, lemmas, and theorems of `main.tex` (`arXiv:1902.08591v1`, `lines 26–74`) across four leaf modules (`2,633` lines total):

- **Amended and refuted statements**: Proposition 7 (`lines 56–59`) fails in its literal convex form and is formalized in amended form as quasiconvex complete regularity (`Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_of_convex`), while First Urysohn lemma 8 (`line 61`) and Second Urysohn lemma 10 (`line 72`) restore the convexity hypothesis `Convex ℝ A` required by Definition 5 (`lines 46–52`). Each discrepancy is accompanied by compiling Lean counterexamples on genuine carriers in `Papers/arxiv_1902_08591/Errata.lean` and documented in `## Formalization Notes`.
- **Generalizations**: Proposition 4 (`Papers.arxiv_1902_08591.isConvexNormal_of_isCompact_convex`) and First Urysohn lemma 8 (`Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one`) hold without assuming `A₀` is convex or that `X` is Hausdorff. Lemma 9 (`Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure`) and Second Urysohn lemma 10 (`Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex`) generalize the source hypotheses by omitting `IsLocallyConvexSubset A`, uniform completeness of `A`, and `A₀.Nonempty` (specialized back to `WithSeminorms p` alongside general `LocallyConvexSpace ℝ X` statements), and express constant boundary values via `Set.EqOn` with separate literal-image variants under nonemptiness hypotheses.

To build this formalization:

```bash
lake build Papers_arxiv_1902_08591
```

## Module Structure & Source Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Definition 1 (`lines 26–29`): locally convex subset of a TVS | `Preliminaries.lean` | `Papers.arxiv_1902_08591.IsLocallyConvexSubset`, `Papers.arxiv_1902_08591.isLocallyConvexSubset_def`, `Papers.arxiv_1902_08591.isLocallyConvexSubset_iff`, `Papers.arxiv_1902_08591.isLocallyConvexSubset_univ_iff`, `Papers.arxiv_1902_08591.isLocallyConvexSubset_of_convex`, `Papers.arxiv_1902_08591.hasBasis_isOpen_convex_of_convex`, `Papers.arxiv_1902_08591.not_isLocallyConvexSubset_axes` |
| Definition 2 (`lines 30–33`): convex regular subset | `Preliminaries.lean` | `Papers.arxiv_1902_08591.IsConvexRegular`, `Papers.arxiv_1902_08591.isConvexRegular_def`, `Papers.arxiv_1902_08591.isConvexRegular_iff`, `Papers.arxiv_1902_08591.IsConvexRegular.isLocallyConvexSubset`, `Papers.arxiv_1902_08591.isConvexRegular_of_convex`, `Papers.arxiv_1902_08591.isConvexRegular_unitSquare` |
| Definition 3 (`lines 34–37`): convex normal subset | `Preliminaries.lean` | `Papers.arxiv_1902_08591.IsConvexNormal`, `Papers.arxiv_1902_08591.isConvexNormal_def`, `Papers.arxiv_1902_08591.isConvexNormal_iff`, `Papers.arxiv_1902_08591.IsConvexNormal.isLocallyConvexSubset`, `Papers.arxiv_1902_08591.IsConvexNormal.isConvexRegular` |
| Proposition 4 (`lines 38–44`): compact convex set in a locally convex TVS is convex normal (with repaired proof; see `## Formalization Notes`) | `Separation.lean` | `Papers.arxiv_1902_08591.isConvexNormal_of_isCompact_convex`, `Papers.arxiv_1902_08591.WithSeminorms.isConvexNormal_of_isCompact_convex`, `Papers.arxiv_1902_08591.isConvexNormal_closedUnitBall_finTwo` |
| Definition 5 (`lines 46–52`): convex and quasiconvex functions on a convex subset `A` (including `< r` vs `≤ r` equivalence) | `Preliminaries.lean` | `Papers.arxiv_1902_08591.subspaceExtend`, `Papers.arxiv_1902_08591.convexOn_subspaceExtend_iff`, `Papers.arxiv_1902_08591.quasiconvexOn_iff_convex_lt`, `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_iff`, `Papers.arxiv_1902_08591.quasiconvexOn_subspaceExtend_iff_lt` |
| Definition 6 (`lines 53–55`): convex and quasiconvex completely regular subsets | `Preliminaries.lean` | `Papers.arxiv_1902_08591.IsConvexCompletelyRegular`, `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular`, `Papers.arxiv_1902_08591.IsConvexCompletelyRegular.isQuasiconvexCompletelyRegular`, `Papers.arxiv_1902_08591.IsQuasiconvexCompletelyRegular.isConvexRegular` |
| Proposition 7 (`lines 56–59`, amended to quasiconvex complete regularity; see `## Formalization Notes`) | `Separation.lean` | `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_of_convex`, `Papers.arxiv_1902_08591.WithSeminorms.isQuasiconvexCompletelyRegular_of_convex`, `Papers.arxiv_1902_08591.exists_continuous_quasiconvex_point_sep_image`, `Papers.arxiv_1902_08591.isQuasiconvexCompletelyRegular_closedHalfPlane_finTwo` |
| First Urysohn lemma 8 (`lines 60–65`, with `Convex ℝ A` restored and generalized to closed `A₀`; see `## Formalization Notes`) | `Urysohn.lean` | `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one`, `Papers.arxiv_1902_08591.IsConvexNormal.exists_continuous_quasiconvex_zero_one_image`, `Papers.arxiv_1902_08591.IsConvexNormal.isQuasiconvexCompletelyRegular`, `Papers.arxiv_1902_08591.firstUrysohn_closedUnitBall_finTwo` |
| Lemma 9 (`lines 66–70`, generalized without `IsLocallyConvexSubset`, completeness, or `A₀.Nonempty`; see `## Formalization Notes`) | `Separation.lean` | `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure`, `Papers.arxiv_1902_08591.WithSeminorms.exists_isOpen_convex_isCompact_closure`, `Papers.arxiv_1902_08591.exists_isOpen_convex_isCompact_closure_closedHalfPlane_finTwo` |
| Second Urysohn lemma 10 (`lines 71–74`, with `Convex ℝ A` restored and generalized; see `## Formalization Notes`) | `Urysohn.lean` | `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex`, `Papers.arxiv_1902_08591.WithSeminorms.exists_continuous_hasCompactSupport_quasiconvex`, `Papers.arxiv_1902_08591.exists_continuous_hasCompactSupport_quasiconvex_image`, `Papers.arxiv_1902_08591.secondUrysohn_closedHalfPlane_finTwo` |
| Counterexamples for source statement and proof discrepancies | `Errata.lean` | `Papers.arxiv_1902_08591.not_convexOn_min_norm_one`, `Papers.arxiv_1902_08591.not_isConvexCompletelyRegular_Icc_two`, `Papers.arxiv_1902_08591.not_isConvexCompletelyRegular_univ`, `Papers.arxiv_1902_08591.isConvexNormal_twoIntervalUnion`, `Papers.arxiv_1902_08591.not_exists_quasiconvexOn_twoIntervalUnion`, `Papers.arxiv_1902_08591.not_exists_one_sub_quasiconvexOn_twoIntervalUnion`, `Papers.arxiv_1902_08591.convex_parabolaHornSet`, `Papers.arxiv_1902_08591.isCompact_parabolaHornSet`, `Papers.arxiv_1902_08591.not_isOpen_convexHull_cover_parabolaHornSet` |
