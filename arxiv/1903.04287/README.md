# Affine and Projective Planes Linked with Projective Lines over Certain Rings of Lower Triangular Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by **Edyta Bartnicka** and **Metod Saniga** (`arXiv:1903.04287v2`).

## Formalization Notes

The notes below record verified statement discrepancies in the compiled source of Edyta Bartnicka and
Metod Saniga, *Affine and Projective Planes Linked with Projective Lines over Certain Rings of
Lower Triangular Matrices* (`arXiv:1903.04287v2`, file
`Affine_and_Projective_Planes_Linked_with_Projective_Lines_over_Certain_Rings_of_Lower_Triangular_Matrices.tex`).

All nine statement discrepancies share a single algebraic origin: in Theorems 2
and 6 and Proposition 3 (`lines 641–665`), cyclic submodules are represented by
left-unit-normalized canonical matrix pairs, whereas several corollaries and Proposition 4 state
entrywise matrix conditions on generating pairs without explicitly repeating that canonical
normalization hypothesis. Multiplying a generating pair on the left by an invertible lower
triangular matrix in $T_2(q)^\times$ or $T_3(q)^\times$ preserves the generated cyclic submodule
while rescaling or shearing the unnormalized matrix entries. For each item below, we provide both a
compiling finite-field counterexample to the literal unnormalized reading and sharp repaired
theorems covering both canonical representatives and arbitrary unnormalized generators.

---

### 1. Corollary 1 (, lines 322–328 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T(q)(X, Y)$ and $T(q)(W, Z)$ of
  $\mathbb{P}(T(q))$ belong to distinct point sets of Theorem 2 if and only if
  $w_{22} \neq x_{22}$ or $z_{22} \neq y_{22}$ (equivalently, to the same point set if and only if
  $w_{22} = x_{22}$ and $z_{22} = y_{22}$).
- **Note**: Left multiplication by $\mathrm{diag}(1, u) \in T(q)^\times$ ($u \in \mathbb{F}_q^\times$)
  preserves $T(q)(X, Y)$ while scaling $(x_{22}, y_{22}) \mapsto (u x_{22}, u y_{22})$. Over
  $\mathbb{F}_3$ (`ZMod 3`), $(X, Y) = (I_2, 0)$ and $(W, Z) = (\mathrm{diag}(2, 2), 0)$ generate
  the same point of the first point set of $\mathbb{P}(T(3))$, yet $(x_{22}, y_{22}) = (1, 0) \neq
  (2, 0) = (w_{22}, z_{22})$.
- **Lean counterexample**: `Papers.arxiv_1903_04287.not_forall_ternionSamePointSet_iff_diag_eq_zmodThree`
  (`Papers/arxiv_1903_04287/TernionSubmodules.lean`).
- **Amended statements**:
  - Canonical representatives: `Papers.arxiv_1903_04287.ternionSamePointSet_mkPoint_iff_of_canonical`.
  - Arbitrary unimodular pairs (proportionality $(w_{22}, z_{22}) = u (x_{22}, y_{22})$ for some
    $u \in F^\times$): `Papers.arxiv_1903_04287.ternionSamePointSet_mkPoint_iff_exists_unit`.

---

### 2. Corollary 2(1) (, lines 468–472 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T(q)(X, Y)$ and $T(q)(W, Z)$
  represent lines of the same ternion affine plane if and only if $x_{22} = w_{22}$ and
  $y_{22} = z_{22}$.
- **Note**: As in Corollary 1, scaling $(X, Y)$ on the left by $\mathrm{diag}(u, u)$ or
  $\mathrm{diag}(1, u) \in T(q)^\times$ ($u \neq 1$ for $q \ge 3$) preserves the line submodule
  while multiplying $(x_{22}, y_{22})$ by $u$. Over $\mathbb{F}_3$, $(I_2, 0)$ and
  $(\mathrm{diag}(2, 2), 0)$ represent the same line of `ternionAffineLineSet 1 0`, yet
  $x_{22} = 1 \neq 2 = w_{22}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_same_ternionAffinePlane_iff_diag_eq_zmodThree`
  (`Papers/arxiv_1903_04287/TernionPlanes.lean`).
- **Amended statements**:
  - Canonical representatives: `Papers.arxiv_1903_04287.exists_mem_ternionAffineLineSet_iff_of_canonical`.
  - Arbitrary unimodular pairs: `Papers.arxiv_1903_04287.exists_mem_ternionAffineLineSet_iff_exists_unit`.

---

### 3. Corollary 2(2) (, lines 473–478 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T(q)(X, Y)$ and $T(q)(W, Z)$ with
  $(w_{22}, z_{22}) = (x_{22}, y_{22})$ represent parallel lines of a ternion affine plane if and
  only if $x_{11} = w_{11}$ and $y_{11} = z_{11}$.
- **Note**: Left multiplication by $\mathrm{diag}(u, 1) \in T(q)^\times$ ($u \in \mathbb{F}_q^\times$)
  preserves both $T(q)(X, Y)$ and $(x_{22}, y_{22})$ while scaling $(x_{11}, y_{11}) \mapsto
  (u x_{11}, u y_{11})$. Over $\mathbb{F}_3$, $(I_2, 0)$ and $(\mathrm{diag}(2, 1), 0)$ share
  $(2, 2)$ entries $(1, 0)$ and generate the same (hence parallel) line, yet
  $x_{11} = 1 \neq 2 = w_{11}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_parallel_ofUnimodular_iff_diag_eq_zmodThree`
  (`Papers/arxiv_1903_04287/TernionPlanes.lean`).
- **Amended statements**:
  - Canonical representatives: `Papers.arxiv_1903_04287.parallel_ofUnimodular_iff_of_canonical`.
  - Arbitrary unimodular pairs (proportionality $(w_{11}, z_{11}) = u (x_{11}, y_{11})$ for some
    $u \in F^\times$): `Papers.arxiv_1903_04287.parallel_ofUnimodular_iff_exists_unit`.

---

### 4. Corollary 2(3) (, lines 479–483 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T(q)(X, Y)$ and $T(q)(W, Z)$
  sharing all four diagonal entries $(x_{11}, y_{11}, x_{22}, y_{22})$ represent distinct parallel
  lines if and only if $x_{21} \neq w_{21}$ or $y_{21} \neq z_{21}$.
- **Note**: Even over $\mathbb{F}_2$ (where $\mathbb{F}_2^\times = \{1\}$), left
  multiplication by the unit $I_2 + b E_{21} \in T(q)^\times$ fixes all four diagonal entries and
  preserves $T(q)(X, Y)$ while shifting $(x_{21}, y_{21}) \mapsto (x_{21} + b x_{11},
  y_{21} + b y_{11})$. Over $\mathbb{F}_2$, $(I_2, 0)$ and $(I_2 + E_{21}, 0)$ satisfy
  $x_{21} = 0 \neq 1 = w_{21}$ yet generate the exact same line.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_ne_and_parallel_ofUnimodular_iff_subdiag_ne_zmodTwo`
  (`Papers/arxiv_1903_04287/TernionPlanes.lean`).
- **Amended statements**:
  - Canonical representatives: `Papers.arxiv_1903_04287.ne_and_parallel_ofUnimodular_iff_of_canonical`.
  - Arbitrary unimodular pairs ($(w_{21} - x_{21}) y_{11} \neq (z_{21} - y_{21}) x_{11}$):
    `Papers.arxiv_1903_04287.ne_and_parallel_ofUnimodular_iff`.

---

### 5. Corollary 3, First Sentence (, lines 924–930 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T_3(q)(X, Y)$ and $T_3(q)(W, Z)$
  of $\mathbb{P}(T_3(q))$ belong to the same point set of Theorem 6 if and only
  if $w_{22} = x_{22}$ and $z_{22} = y_{22}$.
- **Note**: Left multiplication by $\mathrm{diag}(1, u, 1) \in T_3(q)^\times$ ($u \in \mathbb{F}_q^\times$)
  preserves $T_3(q)(X, Y)$ while scaling $(x_{22}, y_{22}) \mapsto (u x_{22}, u y_{22})$. Over
  $\mathbb{F}_3$, $(I_3, 0)$ and $(\mathrm{diag}(1, 2, 1), 0)$ generate the same point in the first
  point set of $\mathbb{P}(T_3(3))$, yet $w_{22} = 2 \neq 1 = x_{22}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_orderThreeSamePointSet_iff_diag_eq_zmodThree`
  (`Papers/arxiv_1903_04287/OrderThreeProjectiveLine.lean`).
- **Amended statements**:
  - Canonical representatives: `Papers.arxiv_1903_04287.orderThreeSamePointSet_mkPoint_iff_of_canonical`.
  - Arbitrary unimodular pairs: `Papers.arxiv_1903_04287.orderThreeSamePointSet_mkPoint_iff_exists_unit`.

---

### 6. Corollary 3, Second Sentence (, lines 931–936 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T_3(q)(X, Y)$ and $T_3(q)(W, Z)$
  with $(w_{22}, z_{22}) = (x_{22}, y_{22})$ belong to the same point subset of $\mathbb{P}(T_3(q))$
  if and only if $w_{32} = x_{32}$, $w_{33} = x_{33}$, $z_{32} = y_{32}$, and $z_{33} = y_{33}$.
- **Note**: Left multiplication by $I_3 + c E_{32} \in T_3(q)^\times$ fixes $(x_{22}, y_{22})$
  and $(x_{33}, y_{33})$ and preserves $T_3(q)(X, Y)$ while shifting $(x_{32}, y_{32}) \mapsto
  (x_{32} + c x_{22}, y_{32} + c y_{22})$. Over $\mathbb{F}_2$, $(I_3, 0)$ and $(I_3 + E_{32}, 0)$
  have $(w_{22}, z_{22}) = (x_{22}, y_{22}) = (1, 0)$ and generate the same point in the first
  subset, yet $w_{32} = 1 \neq 0 = x_{32}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_orderThreeSamePointSubset_iff_entries_eq_zmodTwo`
  (`Papers/arxiv_1903_04287/OrderThreeProjectiveLine.lean`).
- **Amended statements**:
  - Canonical representatives:
    `Papers.arxiv_1903_04287.orderThreeSamePointSubset_mkPoint_iff_of_canonical`,
    `Papers.arxiv_1903_04287.orderThreeSamePointSubset_mkPoint_iff_of_canonical_of_diag_eq`.
  - Arbitrary unimodular pairs (left `TernionRing F` unit equivalence of lower-right $2 \times 2$
    blocks): `Papers.arxiv_1903_04287.orderThreeSamePointSubset_mkPoint_iff_exists_unit`.

---

### 7. Proposition 4 (, lines 938–956 of `arXiv:1903.04287v2`)

- **Compiled statement**: For an outlier-avoiding non-free cyclic submodule $T_3(q)(P, R)$ with
  vanishing $(1, 1)$ entries and a point $T_3(q)(X, Y) \in \mathbb{P}(T_3(q))$ with $(X, Y)$ in the
  canonical form of Theorem 6, $T_3(q)(P, R) \subset T_3(q)(X, Y)$ holds if and
  only if $(x_{22}, x_{32}, x_{33}, y_{22}, y_{32}, y_{33}) =
  (p_{22}, p_{32}, p_{33}, r_{22}, r_{32}, r_{33})$ together with the linear column-$1$ equations of
  items 2–3.
- **Note**: While $(X, Y)$ is restricted to the canonical form of Theorem 6, $(P, R)$ is
  written with general entries without explicitly restricting $(P, R)$ to the canonical lower-right
  $2 \times 2$ normalizations of Proposition 3. Left multiplication of $(P, R)$ by
  $\mathrm{embedLowerRight2}(u)$ ($u \in T_2(q)^\times$) preserves $T_3(q)(P, R)$ while transforming
  its lower-right $2 \times 2$ blocks by $u$. Over $\mathbb{F}_2$, $P = E_{22} + E_{32} + E_{33}$,
  $R = 0$, $X = I_3$, $Y = 0$ satisfy $T_3(2)(P, R) \subset T_3(2)(X, Y)$ with $(X, Y)$ canonical
  and $T_3(2)(P, R)$ outlier-avoiding non-free, yet $x_{32} = 0 \neq 1 = p_{32}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_orderThreeOutlierAvoiding_le_iff_zmodTwo`
  (`Papers/arxiv_1903_04287/OrderThreeContainment.lean`).
- **Amended statements**:
  - Canonical $(P, R)$ and $(X, Y)$: `Papers.arxiv_1903_04287.orderThreeCanonicalAffine_le_iff`.
  - Unnormalized $(P, R)$ via $u \in (T_2(F))^\times$:
    `Papers.arxiv_1903_04287.orderThreeOutlierAvoiding_le_canonical_iff_exists_unit`,
    `Papers.arxiv_1903_04287.orderThreeOutlierAvoiding_le_canonical_iff_exists_unit_of_avoiding`.

---

### 8. Corollary 5(1) (, lines 1123–1131 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T_3(q)(X, Y)$ and $T_3(q)(W, Z)$
  represent lines of affine planes of the same subset if and only if
  $(w_{22}, w_{32}, w_{33}, z_{22}, z_{32}, z_{33}) =
  (x_{22}, x_{32}, x_{33}, y_{22}, y_{32}, y_{33})$.
- **Note**: Inherited directly from Corollary 3: without
  restricting $(X, Y)$ and $(W, Z)$ to canonical representatives of Theorem 6, left multiplication
  by $I_3 + E_{32} \in T_3(2)^\times$ maps $(I_3, 0)$ to $(I_3 + E_{32}, 0)$, generating the exact
  same affine line in the first subset while changing $w_{32} = 1 \neq 0 = x_{32}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_sameSubset_orderThreeAffineLine_iff_entries_eq_zmodTwo`
  (`Papers/arxiv_1903_04287/OrderThreeAffinePlanes.lean`).
- **Amended statements**:
  - Canonical representatives:
    `Papers.arxiv_1903_04287.sameSubset_orderThreeAffineLine_iff_of_canonical`.
  - Arbitrary unimodular pairs:
    `Papers.arxiv_1903_04287.sameSubset_orderThreeAffineLine_iff_exists_unit`.

---

### 9. Corollary 5(3), Second Sentence (, lines 1157–1168 of `arXiv:1903.04287v2`)

- **Compiled statement**: Two unimodular free cyclic submodules $T_3(q)(X, Y)$ and $T_3(q)(W, Z)$
  sharing lower-right $2 \times 2$ blocks represent parallel lines of an affine plane if and only if
  $T_3(q)(W, Z) = T_3(q)(X_{w_{31}}, Y_{z_{31}})$ (replacing $(x_{31}, y_{31})$ by
  $(w_{31}, z_{31})$); *"They are distinct exactly if, $w_{31} \neq x_{31}$ or
  $z_{31} \neq y_{31}$."*
- **Note**: The first sentence holds unconditionally for all unimodular pairs sharing
  lower-right $2 \times 2$ blocks (`parallel_orderThreeAffineLine_iff`). However, the second
  sentence requires canonical normalization (unlike Part 2, Part 3 omits the Theorem 6 canonical
  form condition): left multiplication by the unit $I_3 + c E_{31} \in T_3(q)^\times$ fixes all
  entries outside $(3, 1)$ while shifting $(x_{31}, y_{31}) \mapsto (x_{31} + c x_{11},
  y_{31} + c y_{11})$. Over $\mathbb{F}_2$, $(X, Y) = (I_3, 0)$ and $(W, Z) = (I_3 + E_{31}, 0)$
  generate the same line in `OrderThreeAffineLine 0 1 0 1 0 0 0 0` yet $w_{31} = 1 \neq 0 = x_{31}$.
- **Lean counterexample**:
  `Papers.arxiv_1903_04287.not_forall_ne_of_parallel_orderThreeAffineLine_iff_zmodTwo`
  (`Papers/arxiv_1903_04287/OrderThreeAffinePlanes.lean`).
- **Amended statements**:
  - Canonical representatives:
    `Papers.arxiv_1903_04287.ne_of_parallel_orderThreeAffineLine_iff_of_canonical`.
  - Arbitrary unimodular pairs ($(w_{31} - x_{31}) y_{11} \neq (z_{31} - y_{31}) x_{11}$):
    `Papers.arxiv_1903_04287.ne_cyclicSubmodule_replace31_iff`.

---

### Minor Proof-Text and Notation Notes (No Statement Impact)

- **Theorem 5 proof (lines 607, 612)**: Line 607 writes `$x_{22}=y_{22}=0$ or $x_{22}=y_{22}=0$`
  for `$x_{22}=y_{22}=0$ or $x_{33}=y_{33}=0$`; line 612 writes `$x_{21}x_{22}^{-1}x_{32}$` under
  `$x_{22}=0, y_{22}\neq 0$` for `$x_{21}y_{22}^{-1}y_{32}$`.
- **Proposition 3 proof (lines 713, 721, 860)**: Minor index/numbering slips inside intermediate
  eliminations (`-r_{31}` for `-p_{31}` at line 713, `y_{33}=0` for `r_{33}=0` at line 721, and
  `3.2.2` for `3.3.2` at line 860).
- **Corollary 5(2) (, lines 1140–1153)**: The displayed matrix pairs denote
  the two outlier-avoiding submodules' $(2, 1)$ and $(3, 1)$ entries by
  $(s_{21}, s'_{21}, s_{31}, s'_{31})$ and $(s_{21}, s'_{21}, v_{31}, v'_{31})$, whereas the four
  linear equations immediately below denote those same existential entries by
  $(p_{21}, r_{21}, p_{31}, r_{31})$ and $(p_{21}, r_{21}, s_{31}, v_{31})$. Harmonized in
  `sameAffinePlane_orderThreeAffineLine_iff_of_canonical`.
- **Theorem 9 proof (line 1339)**: Writes `$y'_{21} \neq r_{21} - p_{21} y_{11}$` where
  `$y'_{21} = r_{21} - p_{21} y_{11}$` is intended (consistent with lines 1264 and 1340).

## Source & Attribution

- **Title**: *Affine and projective planes linked with projective lines over certain rings of lower triangular matrices*
- **Author(s)**: Edyta Bartnicka, Metod Saniga
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1903.04287 (`arXiv:1903.04287v2`, formalized version `arXiv:1903.04287v2`); DOI: https://doi.org/10.1016/j.laa.2019.10.012; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

Every compiled definition, remark, proposition, theorem, corollary, worked example, and finite-field
figure configuration (`Figure 1` over $\mathbb{F}_2$ and `Figure 2` over $\mathbb{F}_3$) of
`arXiv:1903.04287v2` is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no imported megatheorems and no conditional or conjectural
hypotheses.

- **Shared mathematical carriers**:
  - Lower-triangular matrix subrings $T_n(R) = L_n(R)$, diagonal projections, strictly
    lower-triangular ideals, unit characterizations, and Jacobson radicals over arbitrary unital
    rings (`PaperLib/LinearAlgebra/Matrix/LowerTriangularSubring.lean`,
    `Matrix.lowerTriangularSubring`).
  - Combinatorial affine planes, parallelism, directions, projective completions, and affine/projective
    orders (`PaperLib/Combinatorics/Configuration/AffinePlane.lean`,
    `Configuration.AffinePlane`, `Configuration.ProjectivePlane`).
- **Namespace isolation**: All paper-specific declarations reside inside
  `namespace Papers.arxiv_1903_04287` and are re-exported by `Papers/arxiv_1903_04287.lean`.

---

## Section-to-Module Mapping

| Paper Section & Results (`arXiv:1903.04287v2`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| General ring theory of $L_n(R)$, strictly lower ideals $N_n(R)$, units & Jacobson radical | `PaperLib/LinearAlgebra/Matrix/LowerTriangularSubring.lean` | `Matrix.lowerTriangularSubring`, `Matrix.lowerTriangularOrderDualEquiv`, `Matrix.isUnit_lowerTriangularSubring_iff`, `Matrix.jacobson_lowerTriangularSubring_eq_strictLowerIdeal`, `Matrix.card_lowerTriangularSubring` |
| **Section 2**: Preliminaries, Remark 1, Definition 1, $|\mathbb{P}(T_n(q))|$ & outlier characterizations | `Papers/arxiv_1903_04287/ProjectiveLine.lean` | `cyclicSubmodule`, `IsFreeCyclicSubmodule`, `isFreeCyclicSubmodule_tfae`, `IsUnimodularPair`, `LowerTriangularProjectiveLine`, `card_lowerTriangularProjectiveLine`, `IsOutlier`, `IsFreeCyclicSubmodule.exists_isOutlier_iff_exists_not_isUnimodularPair`, `isoCoordAffinePlaneOfSlopeIntercept`, `isoCompletionOfSlopeIntercept` |
| **Section 3**: Theorem 1, Remark 2, Propositions 1–2, Theorem 2, Corollary 1, Example 1 | `Papers/arxiv_1903_04287/TernionSubmodules.lean` | `card_isFreeCyclicSubmodule_isOutlier` ($q + 1$), `not_isFreeCyclicSubmodule_card_trichotomy`, `card_eq_card_iff_jacobson_xor_affine`, `isTernionAffineOrderQSubmodule_iff_not_le_outlier`, `iUnion_ternionProjLineSet_eq_univ` ($q(q + 1)^2$ points), `ternionSamePointSet_mkPoint_iff_of_canonical`, `ternionSamePointSet_mkPoint_iff_exists_unit` |
| **Section 3**: Theorem 3, Corollary 2, Theorem 4, Figure 1 ($q = 2$) | `Papers/arxiv_1903_04287/TernionPlanes.lean` | `ternionAffinePlane`, `ternionAffinePlane_order`, `card_ternionAffinePointSet_eq` ($q + 1$ planes), `ternionAffinePlaneMutualIso`, Corollary 2 canonical & unit-normalized criteria, `ternionProjectivePlane`, `ternionProjectivePlane_order`, `ZMod 2` & `ZMod 3` witnesses |
| **Section 4**: Lower-right $2 \times 2$ block projection & Proposition 3 (lines 641–870) | `Papers/arxiv_1903_04287/OrderThreeOutliers.lean` | `OrderThreeRing`, `lowerRight2RingHom`, `embedLowerRight2`, `IsOrderThreeOutlierAvoidingNonFree`, `setOf_isOrderThreeOutlierAvoidingNonFree_eq`, `card_isOrderThreeOutlierAvoidingNonFree` ($(q + 1)^2 q^5$) |
| **Section 4**: Theorem 5 (, lines 541–637) | `Papers/arxiv_1903_04287/OrderThreeOutlierFree.lean` | `orderThreeOutlierFirstSet`, `orderThreeOutlierParamSet`, `shearSwapEquiv`, `setOf_isFreeCyclicSubmodule_isOutlier_three_eq`, `card_isFreeCyclicSubmodule_isOutlier_three` ($(q + 1)^2 (2q^2 + q + 1)$) |
| **Section 4**: Theorem 6 (, lines 872–922) & Corollary 3 (, lines 924–936) | `Papers/arxiv_1903_04287/OrderThreeProjectiveLine.lean` | `orderThreeProjLineSubsetFamily`, `pairwise_disjoint_orderThreeProjLineSubsetFamily`, `existsUnique_orderThreeCanonicalUnimodularPair`, `card_orderThreeProjLine` ($(q + 1)^3 q^3$), `orderThreeSamePointSet_mkPoint_iff_exists_unit`, `orderThreeSamePointSubset_mkPoint_iff_exists_unit` |
| **Section 4**: Proposition 4, Corollary 4, Example 2 | `Papers/arxiv_1903_04287/OrderThreeContainment.lean` | `orderThreeCanonicalAffine_le_iff`, `orderThreeOutlierAvoiding_le_canonical_iff_exists_unit`, `exists_mem_orderThreeProjLineSubsetFamily_and_exclusive`, `not_exists_orderThreeOutlierAvoiding_le_and_le_iff`, `isOrderThreeOutlierAvoidingNonFree_and_le_firstSubset1_inl_iff` |
| **Section 4**: Theorem 7 (, core affine plane structure) | `Papers/arxiv_1903_04287/OrderThreeAffineBase.lean` | `OrderThreeAffinePoint`, `OrderThreeAffineLine`, `orderThreeAffinePointSet_unit_mul`, `existsUnique_orderThreeCanonicalAffinePointSet`, `orderThreeAffinePlaneIso`, `orderThreeAffinePlane`, `orderThreeAffinePlane_order` |
| **Section 4**: Theorem 7 (counts & mutual isomorphism) & Corollary 5 | `Papers/arxiv_1903_04287/OrderThreeAffinePlanes.lean` | `card_points_on_orderThreeAffineLine`, `card_orderThreeAffinePointSet_eq` ($q^3(q + 1)^2$ planes), `orderThreeAffinePlaneMutualIso`, `sameSubset_orderThreeAffineLine_iff_exists_unit`, `sameAffinePlane_orderThreeAffineLine_iff_of_canonical`, `parallel_orderThreeAffineLine_iff`, `ne_of_parallel_orderThreeAffineLine_iff_of_canonical` |
| **Section 4**: Theorem 8 (lines 1172–1215, projective completion) | `Papers/arxiv_1903_04287/OrderThreeProjectivePlanes.lean` | `orderThreeInfinityPoint`, `orderThreeInfinityLine`, `orderThreeInfinityLine_isFree_and_outlier`, `OrderThreeProjectivePoint`, `OrderThreeProjectiveLine`, `orderThreeProjectivePlaneIso`, `orderThreeProjectivePlane`, `orderThreeProjectivePlane_order` |
| **Section 4**: Theorem 9 (lines 1217–1369, $2$-affine planes) & Figure 2 ($q = 3$) | `Papers/arxiv_1903_04287/OrderThreeTwoAffinePlanes.lean` | `OrderThreeTwoAffinePoint`, `OrderThreeTwoAffineLine`, `orderThreeTwoAffinePlaneIso`, `orderThreeTwoAffinePlane`, `orderThreeTwoAffinePlane_order`, `card_orderThreeSubsetTwoAffinePointSet_eq` ($q(q + 1)^2$ $2$-affine planes), `ZMod 3` (Figure 2) & `ZMod 2` witnesses |

---
