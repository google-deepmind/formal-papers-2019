# Extension Property of Continuous Functions in a Riemannian Manifold with a Pole

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Absos Ali Shaikh and Chandan Kumar Mondal, *"Extension property of continuous functions in a Riemannain manifold with a pole"* (`arXiv:1907.02682v3`).

## Formalization Notes

The notes below document statement and proof-step discrepancies encountered while formalizing `fixedpoint.tex` (`arXiv:1907.02682v3`, submitted 2019-07-05) in Lean 4. Each item pairs a compiling Lean counterexample on genuine Euclidean or Riemannian carriers in `namespace Papers.arxiv_1907_02682` with a proof of the corresponding amended statement. Note that the paper's main result, Theorem 1.3 (, `fixedpoint.tex:62–64`), holds verbatim under its stated hypotheses (`thm1_3`).

---

### 1. Boundary Codomain Typo in Theorem 1.1, Theorem 1.2, Corollary 1.2.1, and Intermediate Step of Theorem 1.3

- **Source location**: `fixedpoint.tex` (`arXiv:1907.02682v3`), Theorem 1.1 (, lines 51–53), Theorem 1.2 (, lines 55–57), Corollary 1.2.1 (, lines 58–60; numbered under `\newtheorem{corollary}{Corollary}[theorem]` on line 18), and Proof of Theorem 1.3 (line 103).
- **Note**: Theorem 1.1 writes the target of the extension $G$ as the boundary circle $S$ (*"there exists a map $G : D \to S$ such that $G|_S = f$ and in particular $G$ has no fixed point on $\mathrm{Int}(D)$"*), and Theorem 1.2, Corollary 1.2.1, and line 103 similarly write $\psi : C \to \partial C$, $\xi : T \to \partial T$, and $g' : V_0 \to \partial V_0$. By contrast, line 50, line 79 (*"define the function $G : D \to D$"*), and Theorem 1.3 (lines 62–64 and 112–113, *"extended to a continuous function from $V$ to $V$ without any interior fixed point"*) formulate the extension with the full domain as codomain, matching Brown and Greene (*Amer. Math. Monthly* **101**(1) (1994), 39–47). Under the boundary-codomain reading, taking $f = \mathrm{id}_S$ on $S = S(0, 1) \subseteq \mathbb{R}^2$ (which fixes $(1, 0) \in S$) would require a continuous retraction of the closed unit disc $D = \overline{B}(0, 1)$ onto $S$, contradicting Brouwer's no-retraction theorem.
- **Lean counterexamples**:
  - `Papers.arxiv_1907_02682.not_exists_continuous_retraction_closedBall_sphere` and `Papers.arxiv_1907_02682.thm1_1_codomain_sphere_counterexample` (`DiscExtension.lean`)
  - `Papers.arxiv_1907_02682.thm1_2_codomain_frontier_counterexample` and `Papers.arxiv_1907_02682.cor1_1_codomain_frontier_counterexample` (`PlanarConvex.lean`)
  - `Papers.arxiv_1907_02682.thm1_3_proof_step_codomain_counterexample` (`MainTheorem.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1907_02682.brown_greene_closedBall`, `Papers.arxiv_1907_02682.brown_greene_closedBall_interior`, and `Papers.arxiv_1907_02682.thm1_1_repaired` (`DiscExtension.lean`)
  - `Papers.arxiv_1907_02682.thm1_2_repaired_compact`, `Papers.arxiv_1907_02682.thm1_2_repaired`, and `Papers.arxiv_1907_02682.cor1_1_repaired` (`PlanarConvex.lean`)

---

### 2. Discontinuity at the Origin of the Radial-Rotation Formula in the Proof of Theorem 1.1

- **Source location**: `fixedpoint.tex` (`arXiv:1907.02682v3`), Section 2, Proof of Theorem 1.1 (lines 68–80).
- **Note**: For a boundary self-map $f : S \to S$ fixing $p \in S$ and a continuous bijection $i : [0, 1] \to [0, 2\pi]$ with $i(0) = 0$ and $i(1) = 2\pi$, lines 78–80 rotate each concentric circle $S_t$ ($t \in (0, 1]$) clockwise by $i(t)$, project radially onto $S$ to obtain $q''_t \in S$, set $G(q_t) = f(q''_t)$, and set $G(o) = p$ at the center $o = 0$. Because $G(D \setminus \{0\}) \subseteq S$, for $f = \mathrm{id}_S$ and $p = (1, 0)$ the values along the negative radial ray $q_t = (-t, 0)$ ($t \to 0^+$) rotate $-p$ by $i(t) \to 0$ and therefore converge to $-p = (-1, 0) \neq (1, 0) = G(0)$, so $G$ is discontinuous at $0$ for every continuous schedule $i$ with $i(0) = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_1907_02682.not_continuousAt_zero_paperRadialRotationMap` and `Papers.arxiv_1907_02682.not_continuous_paperRadialRotationMap` (`DiscExtension.lean`)
- **Amended Lean construction and theorem**:
  - `Papers.arxiv_1907_02682.brownGreeneExtension`, `Papers.arxiv_1907_02682.continuous_brownGreeneExtension`, `Papers.arxiv_1907_02682.brownGreeneExtension_eq_on_sphere`, and `Papers.arxiv_1907_02682.brownGreeneExtension_no_interior_fixedPt` (`DiscExtension.lean`), implementing the Brown–Greene chordal homotopy $G(z) = (1 - s(z)^2) p + s(z)^2 f(u(z))$ in arbitrary real inner product spaces.

---

### 3. Closedness Hypothesis in Theorem 1.2

- **Source location**: `fixedpoint.tex` (`arXiv:1907.02682v3`), Theorem 1.2 (, lines 55–57) and Section 2, Proof of Theorem 1.2 (lines 83–95).
- **Note**: Theorem 1.2 states *"Let $C$ be a convex subset of the Euclidean plane"* without explicitly assuming $C$ is closed (while line 84 cites Zamfirescu `[ZAM80]` for circumscribed circles of compact convex curves). If $C \subseteq \mathbb{R}^2$ is convex but not closed, $\partial C$ need not lie in $C$: on the convex punctured closed disc $C = \overline{B}(0, 1) \setminus \{(-1, 0)\}$, complex squaring $f(u, v) = (u^2 - v^2, 2uv)$ on $\partial C = S^1$ is continuous and fixes $(1, 0) \in C \cap \partial C$, yet sends $(0, 1) \in C \cap \partial C$ to $(-1, 0) \notin C$, so no self-map $\psi : C \to C$ can agree with $f$ on $C \cap \partial C$. Once `IsClosed C` is included, the extension property holds for **all** closed convex subsets $C \subseteq \mathbb{R}^2$, both bounded and unbounded.
- **Lean counterexample**:
  - `Papers.arxiv_1907_02682.thm1_2_nonclosed_convex_counterexample` (`PlanarConvex.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1907_02682.thm1_2_repaired_compact` (compact convex subsets of $\mathbb{R}^2$) and `Papers.arxiv_1907_02682.thm1_2_repaired` (all closed convex subsets of $\mathbb{R}^2$, bounded or unbounded, `PlanarConvex.lean`).

---

### 4. Star-Body Radial Continuity Hypothesis in Corollary 1.2.1

- **Source location**: `fixedpoint.tex` (`arXiv:1907.02682v3`), Corollary 1.2.1 (, lines 58–60) and Section 2, Proof of Corollary 1.2.1 (lines 97–99).
- **Note**: Corollary 1.2.1 assumes only that $T \subseteq \mathbb{R}^2$ is star-shaped, and line 98 applies radial boundary bijection from the focus $O \in \mathrm{Int}(T)$. Even when $T$ is compact, star-shaped at $O = 0$, and satisfies $0 \in \mathrm{Int}(T)$, radial projection onto $\partial T$ need not be continuous or injective if the radial function of $T$ is discontinuous. On the compact planar star-shaped set $T = \overline{B}(0, 1) \cup ([1, 2] \times \{0\})$ (which satisfies `IsCompact T`, `StarConvex ℝ 0 T`, and `0 ∈ interior T`, with $\mathrm{Int}(T) = B(0, 1)$), the continuous boundary map $f : \partial T \to \partial T$ equal to $-x$ on $S^1$ and traversing the upper semicircle and radial stick to fix $(2, 0) \in \partial T$ forces **every** continuous extension $\xi : T \to T$ to admit a fixed point inside $B(0, 1) = \mathrm{Int}(T)$. Strengthening star-convexity to a star body (`Convex.IsStarBody ((· - o) '' T)`, i.e., compact star-shaped with $o \in \mathrm{Int}(T)$ and continuous radial function) yields a genuine ambient radial homeomorphism and restores the extension property.
- **Lean counterexample**:
  - `Papers.arxiv_1907_02682.cor1_1_starConvex_not_isStarBody_counterexample` (`PlanarConvex.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_1907_02682.cor1_1_repaired`, `Papers.arxiv_1907_02682.extension_of_isStarBody`, and `Papers.arxiv_1907_02682.extension_of_translate_isStarBody` (`PlanarConvex.lean`).

---

### 5. Boundary-Pole Case ($o \in \partial V$) in the Proof of Theorem 1.3

- **Source location**: `fixedpoint.tex` (`arXiv:1907.02682v3`), Theorem 1.3 (, lines 62–64) and Section 2, Proof of Theorem 1.3 (lines 102–113).
- **Note**: Theorem 1.3 assumes $o \in V$ (allowing $o \in \partial V$), whereas lines 102–103 apply radial star-body homeomorphism to $V_0 = \exp_o^{-1}(V) \subseteq T_o M$ at focus $0 = \exp_o^{-1}(o)$, which requires $0 \in \mathrm{Int}(V_0)$ (equivalently $o \in \mathrm{Int}(V)$) when $\mathrm{Int}(V) \neq \emptyset$. No hypothesis repair is needed in Theorem 1.3 itself: when $\mathrm{Int}(V) = \emptyset$, $\partial V = V$ directly; when $\mathrm{Int}(V) \neq \emptyset$, choosing any interior base point $p_0 \in \mathrm{Int}(V)$ and using completeness from `IsPole I M o`, absence of conjugate points strictly before a minimizing endpoint, geodesic convexity of $V$, and manifold invariance of domain shows that the minimizing tangent preimage $W_0 = \{v \in T_{p_0} M \mid \exp_{p_0}(v) \in V \land \mathrm{dist}(p_0, \exp_{p_0}(v)) = \|v\|\}$ is a star body homeomorphic to $(V, \partial V, \mathrm{Int}(V))$ (`exists_starBody_homeomorph_of_isGeodesicallyConvex`). Thus `thm1_3` holds under the exact hypotheses of Theorem 1.3 (`thm1_3_euclidean_boundary_pole_nonvacuous`), while `thm1_3_of_pole_mem_interior` formalizes the direct $V_0 = \exp_o^{-1}(V)$ argument under weak geodesic convexity when $o \in \mathrm{Int}(V)$.

## Source & Attribution

- **Title**: *Extension property of continuous functions in a Riemannain manifold with a pole*
- **Author(s)**: Absos Ali Shaikh, Chandan Kumar Mondal
- **Copyright**: Copyright © 2019 Absos Ali Shaikh, Chandan Kumar Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1907.02682 (`arXiv:1907.02682v3`, `arXiv:1907.02682v3`, submitted 2019-07-05); *Differential Geometry - Dynamical Systems*, 22 (2020), 248–251
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, preliminary property, theorem, and corollary of the compiled source `fixedpoint.tex` (`arXiv:1907.02682v3`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — zero custom axioms or external pillar assumptions). All paper-specific declarations reside in `namespace Papers.arxiv_1907_02682` and use smooth boundaryless Riemannian manifolds (`IsManifold I ∞ M`, `IsRiemannianManifold I M`), Riemannian exponential maps (`TauCeti.Manifold.riemannianExp`), metric geodesic segments (`TauCeti.IsGeodesicSegment`), Euclidean inner product spaces (`EuclideanSpace ℝ (Fin 2)`), and star bodies (`Convex.IsStarBody`).

Where intermediate statements in the source write the boundary ($S$, $\partial C$, $\partial T$) rather than the domain ($D$, $C$, $T$) as the target of the extension or omit closedness / radial-continuity hypotheses, `## Formalization Notes` documents both compiling counterexamples to the literal wording and complete proofs of the sharp amended theorems. The paper's main result (Theorem 1.3, ) holds verbatim as stated (`thm1_3`, and in arbitrary finite dimension in `thm1_3_general_dim`), including the boundary-pole case $o \in \partial V$.

## Section & Theorem Mapping

| Source Location (`fixedpoint.tex`) | Mathematical Content | Module | Key Declarations (`Papers.arxiv_1907_02682`) |
|:--- |:--- |:--- |:--- |
| Section 1, line 48 | Classical Brouwer fixed-point theorem on the closed unit ball | `DiscExtension.lean` | `exists_isFixedPt_closedBall`, `not_exists_continuous_retraction_closedBall_sphere` |
| Section 1, lines 49–50 | Geodesic convexity, Riemannian poles, completeness, and minimality/uniqueness of radial geodesics from a pole | `PoleGeometry.lean` | `IsGeodesicallyConvex`, `isGeodesicallyConvex_iff_convex`, `IsPole`, `isPole_iff_isNormalDomain_univ`, `IsPole.completeSpace`, `IsPole.properSpace`, `IsPole.dist_riemannianExp_eq_norm`, `IsPole.isGeodesicSegment_maximalGeodesic`, `IsPole.eqOn_maximalGeodesic_of_isGeodesicSegment` |
| Section 1,  (Theorem 1.1, lines 51–53) & Section 2 (lines 68–80) | Brown–Greene unit-disc interior-fixed-point-free extension; codomain-$S$ counterexample and radial-rotation origin discontinuity | `DiscExtension.lean` | `brownGreeneExtension`, `brown_greene_closedBall`, `brown_greene_closedBall_interior`, `thm1_1_repaired`, `thm1_1_codomain_sphere_counterexample`, `paperRadialRotationMap`, `not_continuousAt_zero_paperRadialRotationMap` |
| Section 1,  (Theorem 1.2, lines 55–57) & Section 2 (lines 83–95) | Planar convex boundary-to-domain extension without interior fixed points (compact and general closed bounded/unbounded cases); codomain-$\partial C$ and non-closed counterexamples | `PlanarConvex.lean` | `thm1_2_repaired_compact`, `thm1_2_repaired`, `thm1_2_codomain_frontier_counterexample`, `thm1_2_nonclosed_convex_counterexample` |
| Section 1,  (Corollary 1.2.1, lines 58–60) & Section 2 (lines 97–99) | Star-body boundary-to-domain extension without interior fixed points; codomain-$\partial T$ and disc-with-stick counterexamples | `PlanarConvex.lean` | `extension_of_isStarBody`, `extension_of_translate_isStarBody`, `cor1_1_repaired`, `cor1_1_codomain_frontier_counterexample`, `cor1_1_starConvex_not_isStarBody_counterexample` |
| Section 1,  (Theorem 1.3, lines 62–64) & Section 2 (lines 102–113) | Main extension theorem on $2$-dimensional (and general finite-dimensional) Riemannian manifolds with a pole; pole-centered weak-convexity companion and flat/hyperbolic closed-disc witnesses | `PoleGeometry.lean`, `MainTheorem.lean` | `exists_starBody_homeomorph_of_isGeodesicallyConvex`, `isStarBody_preimage_riemannianExp_of_isPole`, `thm1_3`, `thm1_3_general_dim`, `thm1_3_of_pole_mem_interior`, `thm1_3_euclidean_interior_pole_nonvacuous`, `thm1_3_euclidean_boundary_pole_nonvacuous`, `thm1_3_hyperbolicPlane_pole_witness`, `thm1_3_hyperbolicPlane_boundary_pole_witness` |
