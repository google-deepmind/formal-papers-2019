# Formalization of `arXiv:1909.11184v3` — *Fuzzy Generalizations Of Automorphism and Inner Automorphism of Groups*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Source Paper**: Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal, *Fuzzy Generalizations
Of Automorphism and Inner Automorphism of Groups* (`main.tex`, `arXiv:1909.11184v3`, submitted
2019-09-20, revised 2024-05-17; listed in arXiv metadata under its earlier v1 title *A Note on Fuzzy
Automorphism and Inner Automorphism of Groups*).  
**Lean Module Root**: `Papers.arxiv_1909_11184`
(`Papers/arxiv_1909_11184/{Preliminaries,FuzzyAut,InducedInnerAut}.lean`).

## Source & Attribution

- **Title**: *Fuzzy Generalizations Of Automorphism and Inner Automorphism of Groups*
- **Author(s)**: Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal
- **Source**: [https://arxiv.org/abs/1909.11184](https://arxiv.org/abs/1909.11184)
  (`arXiv:1909.11184v3`, submitted 2019-09-20, revised 2024-05-17)
- **Copyright**: Copyright © 2019–2024 Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal
  (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**:
  [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1909_11184/**/*.lean`)
  and this `README.md` are an AI-generated formalization adapted from the source preprint: informal
  definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked
  proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and statement
  discrepancies with their sharp repairs are recorded in `## Formalization Notes`. Nothing in this
  formalization implies endorsement by, or affiliation with, the original authors or copyright
  holders.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:1909.11184v3`, revised
2024-05-17).

### 1. Definition 4.1 & Lemma 5.2 — "Class Preserving" Biconditional (`main.tex:232-234`, `main.tex:268-275`)

- **Source statement**:
  - Definition 4.1 (`main.tex:233`): *"A fuzzy map $f : G \cdots \to G$ is said to be a class
    preserving map if $f(x, y) = 1$ if and only if $y = a^{-1} x a$ for some $a \in G$."*
  - Lemma 5.2 (`main.tex:269`): *"For any $g \in G$, $f_g^\mu$ is a one-one onto class preserving
    fuzzy homomorphism."*
- **Note**: Under the literal biconditional
  $\forall x, y \in G,\; (f(x, y) = 1 \iff \exists a \in G,\; y = a^{-1} x a)$, any element
  $x \in G$ having at least two distinct conjugates $y_1 \neq y_2$ forces
  $f(x, y_1) = 1 = f(x, y_2)$, contradicting the uniqueness of the fuzzy image in Definition 2.2
  (`main.tex:84`). Consequently, no fuzzy map on a non-abelian group satisfies the literal
  biconditional, and Lemma 5.2 fails under that reading whenever $G$ is non-abelian. The proof of
  Lemma 5.2 (`main.tex:272-273`) instead establishes $f_g^\mu(x, y) = 1 \iff y = g^{-1} x g$ for
  fixed $g$, i.e., that for each $x$ the unique fuzzy image lies in the conjugacy class of $x$.
- **Lean counterexamples**:
  - `Papers.arxiv_1909_11184.not_exists_isLiteralClassPreserving_perm_fin_three`
    (`Papers/arxiv_1909_11184/FuzzyAut.lean`): no fuzzy map on
    $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ satisfies
    `Papers.arxiv_1909_11184.IsLiteralClassPreserving`.
  - `Papers.arxiv_1909_11184.not_isLiteralClassPreserving_inducedInner_perm_fin_three`
    (`Papers/arxiv_1909_11184/InducedInnerAut.lean`): refutes the literal predicate on the induced
    map $f_{(0\,1)}^\mu$ over $S_3$ with the three-valued normal fuzzy subgroup
    `NormalFuzzySubgroup.permFinThreeAlt`.
- **Formalized statement**: Using `Papers.arxiv_1909_11184.IsClassPreserving`
  ($\forall x, y \in G,\; f(x, y) = 1 \implies \exists a \in G,\; y = a^{-1} x a$, proven
  equivalent to $\forall x \in G,\; \exists a \in G,\; \forall y \in G,\; (f(x, y) = 1 \iff y =
  a^{-1} x a)$ in `Papers.arxiv_1909_11184.isClassPreserving_iff_exists_conj_image`), Lemma 5.2
  holds unconditionally for every group $G$
  (`Papers.arxiv_1909_11184.inducedInnerAut_isClassPreserving`).

### 2. Lemma 5.5 (Proof Step) — Right-Hand Side Typo (`main.tex:293`)

- **Source proof step** (`main.tex:293`):
  After correctly deriving $(I_e^\mu \circ f_g^\mu)(x, y) = f_g^\mu(x, y)$, the next display writes
  $(I_e^\mu \circ f_g^\mu) \equiv I_e^\mu$ rather than $(I_e^\mu \circ f_g^\mu) \equiv f_g^\mu$.
- **Note**: Whenever $g \notin Z(G)$, $I_e^\mu \circ f_g^\mu = f_g^\mu$ has fuzzy image
  $x \mapsto g^{-1} x g \neq x$, so $I_e^\mu \circ f_g^\mu \not\equiv I_e^\mu$.
- **Counterexample and formalization**:
  `Papers.arxiv_1909_11184.not_inducedIdentity_comp_equiv_inducedIdentity_perm_fin_three`
  (`Papers/arxiv_1909_11184/InducedInnerAut.lean`) refutes $I_e^\mu \circ f_{(0\,1)}^\mu \equiv
  I_e^\mu$ on $S_3$, while `Papers.arxiv_1909_11184.inducedIdentity_comp_inducedInnerAut` proves the
  exact pointwise identity $I_e^\mu \circ f_g^\mu = f_g^\mu$ matching the statement of Lemma 5.5.

### 3. Theorem 5.2 — Undefined Symbols and Absent Proof (`main.tex:311-313`)

- **Source statement** (`main.tex:311-313`): *"For a group $G$, $G / N_G(\mu)$ is isomorphic to a
  subgroup of $A_F(G, \mu)$."*
- **Note**: Neither $N_G(\mu)$ nor $A_F(G, \mu)$ is defined anywhere in `main.tex`, and no proof
  accompanies the statement. The preceding sentence (`main.tex:310`) introduces a fuzzy analogue of
  Cayley's theorem, which is already developed with full definitions and proofs in Section 4 as
  Lemma 4.1, Theorem 4.1, and Theorem 4.2 ($G \cong A_F^\mu(G)$, formalized in
  `Papers/arxiv_1909_11184/FuzzyAut.lean`). Because the symbols $N_G(\mu)$ and $A_F(G, \mu)$ lack
  definitions in `main.tex`, no Lean declaration is synthesized for this fragment.

### 4. Theorem 5.4 — Unconditional $G \cong_F \mathrm{Inn}_F(G, \mu)$ (`main.tex:325-332`)

- **Source statement** (`main.tex:326`): *"For a group $G$, we have $G \underset{F}{\cong}
  \mathrm{Inn}_F(G, \mu)$."*
- **Source proof construction** (`main.tex:329`): *"Define a map $\theta : G \cdots \to
  \mathrm{Inn}_F(G, \mu)$ by $(a, f_b^\mu) \mapsto \mu(a^{-1} b^{-1})$."*
- **Note**:
  1. **Ill-definedness of $\theta$ when $Z(G) \neq \{1\}$**: By Theorem 5.3 (`main.tex:316-323`),
     $f_{b_1}^\mu = f_{b_2}^\mu$ holds whenever $b_1^{-1} b_2 \in Z(G)$
     (`Papers.arxiv_1909_11184.inducedInnerAut_eq_iff`). Taking $b_1 = 1$ and
     $b_2 = z \in Z(G) \setminus \{1\}$, one has $f_1^\mu = f_z^\mu = I_e^\mu$ in
     $\mathrm{Inn}_F(G, \mu)$, yet $\mu(1^{-1} \cdot 1^{-1}) = \mu(1) = 1$ whereas
     $\mu(1^{-1} z^{-1}) = \mu(z^{-1}) \neq 1$ (since $\mu(x) = 1 \iff x = 1$).
  2. **Failure of the theorem statement**: By Theorem 2.1(1) (`main.tex:119`) and Definition 2.3
     (`main.tex:89`), any fuzzy isomorphism $G \cong_F \mathrm{Inn}_F(G, \mu)$ induces a classical
     group isomorphism $G \cong \mathrm{Inn}_F(G, \mu)$, while Theorem 5.3 gives
     $\mathrm{Inn}_F(G, \mu) \cong G / Z(G)$. For any group with $G \not\cong G / Z(G)$—in
     particular every nontrivial finite group with nontrivial center—no fuzzy isomorphism between
     $G$ and $\mathrm{Inn}_F(G, \mu)$ exists.
- **Lean counterexamples**:
  - `Papers.arxiv_1909_11184.not_wellDefined_theta_of_center_ne_bot`
    (`Papers/arxiv_1909_11184/InducedInnerAut.lean`): polymorphic proof that for *any* group $G$
    with $Z(G) \neq \bot$ and *any* normal fuzzy subgroup $\mu$ satisfying $\mu(x) = 1 \iff x = 1$,
    there exist $b_1, b_2 \in G$ with $f_{b_1}^\mu = f_{b_2}^\mu$ and
    $\mu(1^{-1} b_1^{-1}) \neq \mu(1^{-1} b_2^{-1})$.
  - `Papers.arxiv_1909_11184.not_isFuzzyIsomorphic_dihedral_four_inducedInnerAut`: refutes
    $G \cong_F \mathrm{Inn}_F(G, \mu)$ on the non-abelian dihedral group $D_4$ ($|D_4| = 8$,
    $|D_4 / Z(D_4)| = 4$) equipped with the three-valued normal fuzzy subgroup
    `Papers.arxiv_1909_11184.dihedralFourCenterNormal`.
  - `Papers.arxiv_1909_11184.not_isFuzzyIsomorphic_zmod_two_inducedInnerAut`: refutes
    $G \cong_F \mathrm{Inn}_F(G, \mu)$ on $\mathbb{Z}/2\mathbb{Z}$ for every admissible $\mu$.
- **Amended statements**:
  - Under the centerless hypothesis `Subgroup.center G = ⊥`, the representative $b$ in
    $f_b^\mu \in \mathrm{Inn}_F(G, \mu)$ is unique, the formula
    $\theta(a, f_b^\mu) = \mu(a^{-1} b^{-1})$ is well-defined (`Papers.arxiv_1909_11184.thetaRel`),
    and it yields a fuzzy isomorphism $G \cong_F \mathrm{Inn}_F(G, \mu)$
    (`Papers.arxiv_1909_11184.thetaFuzzyIso`,
    `Papers.arxiv_1909_11184.isFuzzyIsomorphic_inducedInnerAut_of_center_eq_bot`), witnessed
    non-trivially on $S_3$ with `NormalFuzzySubgroup.permFinThreeAlt`
    (`Papers.arxiv_1909_11184.permFinThree_joint_witness`).
  - For arbitrary groups $G$, `Papers.arxiv_1909_11184.isFuzzyIsomorphic_inducedInnerAut_iff`
    establishes the exact equivalence $G \cong_F \mathrm{Inn}_F(G, \mu) \iff G \cong G / Z(G)$.

## Scope & Mathematical Summary

Every well-posed definition, remark, lemma, and theorem across Sections 2, 3, 4, and 5 of
`main.tex` (`arXiv:1909.11184v3`) is formalized in `namespace Papers.arxiv_1909_11184` over
`unitInterval` ($[0, 1]$), `Mathlib`'s group theory (`Group`, `Subgroup`, `QuotientGroup`,
`Subgroup.center`, `MulAut`, `Equiv.Perm`), and the reusable libraries
`PaperLib.GroupTheory.FuzzyGroup` and `PaperLib.GroupTheory.Automorphism.Outer`. All proofs use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`,
custom `axiom`, or `native_decide`. Discrepancies in Definition 4.1 / Lemma 5.2, the proof of
Lemma 5.5, the undefined symbols in Theorem 5.2, and the missing centerless hypothesis in
Theorem 5.4 are documented with machine-checked counterexamples and sharp repairs in
`## Formalization Notes`.

## Module Structure

- **Reusable Theory (`PaperLib/GroupTheory/FuzzyGroup/`)**:
  - `FuzzyMap.lean`: fuzzy relations, supremum composition `FuzzyMap.compRel`, bundled fuzzy maps
    `FuzzyMap`, fuzzy-image equivalence `FuzzyMap.Equiv` (`≡`), injectivity, surjectivity,
    bijectivity, inverse fuzzy maps `FuzzyMap.inv`, and non-crisp sharpness witnesses.
  - `FuzzySubgroup.lean`: Rosenfeld fuzzy subgroups `FuzzySubgroup`, normal fuzzy subgroups
    `NormalFuzzySubgroup`, level-cut subgroups `alphaCut`, two-valued and three-valued embeddings
    (`NormalFuzzySubgroup.ofNormal`, `NormalFuzzySubgroup.ofNormalWithMid`), and $S_3$ witnesses.
  - `FuzzyHom.lean`: fuzzy homomorphisms `FuzzyHom`, induced group homomorphisms
    `FuzzyHom.toMonoidHom`, normal kernels `FuzzyHom.ker`, fuzzy isomorphisms `FuzzyIso`, inverse
    isomorphism `FuzzyIso.symm`, and `FuzzyIso.nonempty_iff_nonempty_mulEquiv`.
- **Paper Formalization (`Papers/arxiv_1909_11184/`, `namespace Papers.arxiv_1909_11184`)**:
  - [`Preliminaries.lean`](Papers/arxiv_1909_11184/Preliminaries.lean) (Section 2, `main.tex:78-131`): Definitions 2.1–2.8,
    Remark 2.1, Theorem 2.1 (`fuzzyHom_basic_properties`), and Theorem 2.2
    (`fuzzyHom_ker_normal_and_injective_iff`).
  - [`FuzzyAut.lean`](Papers/arxiv_1909_11184/FuzzyAut.lean) (Sections 3–4, `main.tex:134-255`): fuzzy automorphisms
    `FuzzyAut`, Lemmas 3.1–3.6, the quotient groups $A_F(S)$ (`FuzzyPermGroup`,
    `FuzzyPermGroup.toPerm`) and $\mathrm{Aut}_F(G)$ (`FuzzyAutGroup`, `FuzzyAutGroup.toMulAut`,
    `main.tex:203`), Lemma 4.1 (`inducedPermRel_isFuzzyPerm`, `inducedPerm`), Theorem 4.1
    (`InducedFuzzyPerm`, `InducedFuzzyPerm.instGroup`, `InducedFuzzyPerm.toFuzzyPermGroup`),
    Theorem 4.2 / Cayley Theorem (`cayleyHom`, `cayleyMulEquiv`, plus non-normal $S_3$ witness
    `permFinThreeNonNormalFuzzySubgroup`), Definition 4.1 (`IsClassPreserving`, `IsFuzzyInnerAut`,
    plus counterexample `not_exists_isLiteralClassPreserving_perm_fin_three`), and Lemmas 4.2–4.4
    establishing $\mathrm{Inn}_F(G) \trianglelefteq \mathrm{Aut}_F(G)$ (`fuzzyInnerAutSubgroup`,
    `fuzzyInnerAutSubgroup_normal`, `fuzzyInnerAutSubgroupMulEquivInnerAut`).
  - [`InducedInnerAut.lean`](Papers/arxiv_1909_11184/InducedInnerAut.lean) (Section 5, `main.tex:257-332`): induced fuzzy
    inner automorphisms $f_g^\mu$ (`inducedInnerAut`), Lemmas 5.1–5.6, Remark 5.1, Theorem 5.1
    (`InducedInnerAut`, `InducedInnerAut.instGroup`, `InducedInnerAut.toFuzzyInnerAutSubgroup`),
    Theorem 5.3 (`quotientCenterMulEquivInducedInnerAut`: $G / Z(G) \simeq^*
    \mathrm{Inn}_F(G, \mu)$), Theorem 5.4 counterexamples on $D_4$ and $\mathbb{Z}/2\mathbb{Z}$,
    repaired centerless Theorem 5.4 (`thetaFuzzyIso`), full iff characterization
    (`isFuzzyIsomorphic_inducedInnerAut_iff`), and the joint non-vacuity witness
    `permFinThree_joint_witness` on $S_3$.

## Intended-Domain Non-Vacuity & Sharpness

- **Non-normal fuzzy subgroup Cayley witness (`permFinThreeNonNormalFuzzySubgroup`)**: On
  $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$, the three-valued non-normal fuzzy subgroup taking
  $1$ at $1$, $1/2$ at $(0\,1)$, and $0$ elsewhere witnesses Lemma 4.1, Theorem 4.1, and Theorem 4.2
  (`cayleyMulEquiv`) without assuming normality of $\mu$.
- **Three-valued non-abelian witness (`permFinThree_joint_witness`)**: On
  $S_3 = \mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ equipped with `NormalFuzzySubgroup.permFinThreeAlt`
  (assigning $1$ at $1$, $1/2$ on $A_3 \setminus \{1\}$, and $0$ on odd permutations),
  $Z(S_3) = \bot$, $\mathrm{Inn}_F(S_3, \mu)$ is non-abelian, $S_3 / Z(S_3) \simeq^*
  \mathrm{Inn}_F(S_3, \mu)$, and `thetaFuzzyIso` is a non-crisp fuzzy isomorphism taking values
  $\{0, 1/2, 1\}$.
- **Centerless hypothesis sharpness**: On the non-abelian group $D_4 = \mathrm{DihedralGroup}\ 4$
  with three-valued central fuzzy normal subgroup `dihedralFourCenterNormal`,
  $G \cong_F \mathrm{Inn}_F(G, \mu)$ fails (`not_isFuzzyIsomorphic_dihedral_four_inducedInnerAut`)
  and the formula $(a, f_b^\mu) \mapsto \mu(a^{-1} b^{-1})$ is not well-defined
  (`not_wellDefined_theta_of_center_ne_bot`).

## Building & Checking

```bash
lake build Papers_arxiv_1909_11184
```
