# On the Information Content of the Difference from Hamiltonian Evolution (`arXiv:1902.04598v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Buliga's variational and convex-analytic formulation of dissipative Hamiltonian mechanics, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations refer to the compiled LaTeX source `main.tex` of Marius Buliga, *On the information content of the difference from hamiltonian evolution*, `arXiv:1902.04598v1`.

### 1. Attainment condition in Proposition 1.3 (Eqs. (6)–(7), lines 233–250)

- **Source statement**: Proposition 1.3 states that `I = -ln π` satisfies Definition 1.2 (lines 191–199) if and only if `b(z, z', z'') = I(z, z', z'') + ⟪z', z''⟫` (Eq. (6)) satisfies convexity and lower semicontinuity in the 2nd and 3rd arguments (a) and the subdifferential-zero equivalence `z' ∈ ∂b(z, z', ·)(z'') ⇔ z'' ∈ ∂b(z, ·, z'')(z') ⇔ I(z, z', z'') = 0` (b) (Eq. (7)).
- **Note**: The forward implication holds unconditionally (`isBipotentialB_of_isAdmissibleLikelihood`), and the reverse implication holds whenever `I(z, z', ·)` and `I(z, ·, z'')` attain their global infima whenever not identically `+∞` (`isAdmissibleLikelihood_of_isBipotentialB`). Under `IsBipotentialB`, any finite slice minimizer automatically satisfies the corresponding subdifferential condition and hence forces `I = 0` (`π = 1`). Without this infimum-attainment hypothesis, a likelihood whose information content has a strictly positive unattained infimum can satisfy conditions (a) and (b) while failing the existence of a `{0, 1}` maximum required by Definition 1.2(b): in particular, condition (b) holds vacuously (`False ↔ False ↔ False`) whenever `z' ∉ ∂b(z, z', ·)(z'')`, `z'' ∉ ∂b(z, ·, z'')(z')`, and `I > 0` everywhere, even when every slice subdifferential is nonempty.
- **Counterexample (`biposync_counterexample` in [`Papers/arxiv_1902_04598/BipotentialPrinciple.lean`](Papers/arxiv_1902_04598/BipotentialPrinciple.lean))**: On `X = Y = ℝ` with the standard multiplication pairing, lifting `nonAttainingLikelihood` gives the smooth positive likelihood
  `π(z, z', z'') = (1 / 2) * exp(-exp(-q') - exp(-q''))`,
  which has `I(z, z', z'') = ln 2 + exp(-q') + exp(-q'') > ln 2 > 0`. The function `b(z, z', z'') = I(z, z', z'') + q' p'' + q'' p'` satisfies `IsBipotential` in both slices: each slice `w ↦ b(z, w, z'')` (resp. `w ↦ b(z, z', w)`) is finite, smooth (`C^∞`), and convex on `ℝ × ℝ`, so condition (a) holds non-vacuously and every slice subdifferential is the nonempty singleton `{(q'', p'' - exp(-q'))}` (resp. `{(q', p' - exp(-q''))}`), while condition (b) holds vacuously because `z'' ∉ ∂b(z, ·, z'')(z')`, `z' ∉ ∂b(z, z', ·)(z'')`, and `I > ln 2 > 0` everywhere; yet `max_{z''} π(z, z', z'')` does not exist (its supremum is `(1 / 2) * exp(-exp(-q')) ∈ (0, 1/2)`).

### 2. Effective-domain condition in Corollary 1.4 (Eqs. (9)–(10), lines 263–275)

- **Source statement**: Corollary 1.4 considers the separable information content `I(z, z', z'') = Φ(z') + Φ*(z'') - ⟪z', z''⟫` (Eq. (9)) for `Φ ∈ Γ₀(X × Y)` and concludes that maximizing `π(z, ż, ·)` is equivalent to the symplectic Brezis–Ekeland–Nayroles inclusion `η ∈ ∂Φ(ż)` (Eq. (10)).
- **Note**: When `ż ∉ dom Φ` (for instance, `Φ = χ_{0}` and `ż = (1, 0)`, proved in `maximizesLikelihood_separable_outside_dom_counterexample`), `Φ(ż) = +∞`, so the slice `I(z, ż, ·)` is identically `+∞`, `π(z, ż, ·) ≡ 0`, and every `η ∈ X × Y` trivially maximizes `π(z, ż, ·)` even though `η ∉ ∂Φ(ż)`. Conversely, whenever `ż ∈ dom Φ` (with `Φ ∈ Γ₀(X × Y)` on locally convex spaces under dual representation), the Fenchel–Moreau theorem `Φ** = Φ` ensures `inf_{z''} I(z, ż, z'') = 0`, so maximizing `π(z, ż, ·)` forces `I(z, ż, η) = 0` and is unconditionally equivalent to `η ∈ ∂Φ(ż)` (including at boundary points of `dom Φ` where `∂Φ(ż) = ∅`, on which both sides are false). In `maximizesLikelihood_separable_iff`, we make explicit the sharp effective-domain hypothesis `ż ∈ effectiveDomain Φ` together with `Φ ∈ Γ₀(X × Y)` and dual representation.

### 3. Slice likelihood-1 attainment in the gap functional minimization (Eq. (5), lines 201–206)

- **Source statement**: Definition 1.2(b) requires `max_{z''} π(z, z', z'') ∈ {0, 1}`, and Eq. (5) introduces the gap functional `G(c) = ∫_0^T I(c(t), ċ(t), η(t)) dt`, stating that a dissipative evolution minimizes `G` with minimum value `0`.
- **Note**: Because Definition 1.2(b) permits the identically zero slice `max_{z''} π(z, z', z'') = 0` (where `I ≡ +∞`), a trajectory whose velocity slices fall in the `max = 0` branch trivially satisfies likelihood maximization with `G(c) = +∞` rather than `0`. In `isDissipativeEvolution_infoContentGapFunctional_min`, we state explicitly the slice attainment condition `∀ t ∈ [0, T], ∃ z'', π(c₀(t), ċ₀(t), z'') = 1`, selecting the non-degenerate `max = 1` branch along `c₀` so that `I = 0` pointwise and `G(c₀) = 0 ≤ G(c)`.

### 4. Minor notation notes

- **Velocity component order (Definition 1.1, line 176)**: In Definition 1.1, the inline display `ż = (ṗ, q̇)` reverses the component order of `z = (q, p) ∈ X × Y`; the evolution system in Eq. (2) (lines 164–167) uses the consistent order `ż = (q̇, ṗ)`.
- **Velocity-gap indicator in unilateral contact (unnumbered display at line 409)**: The unnumbered display equation at `main.tex` line 409 writes `I(z, ż, η) = χ_M(q) + χ_{N(q | M)}(η_p) + (χ_{N(q | M)})*(q̇) - ⟪ż, η⟫` without explicitly displaying the term `+ χ_{0}(η_q)` (included explicitly in the analogous Rayleigh dissipation formula on line 290 and used in the first equation `q̇ = ∂_p H(q, p, t)` of Eq. (16) on lines 418–425, alongside the complementarity conditions in Eq. (17) on lines 427–436). In `unilateralContactInfoContent`, we include `indicatorEReal ({0} : Set X) η.1` (with `I = ⊤` for `q ∉ M`) so that `I ≥ 0` holds for all `η = (η_q, η_p) ∈ X × Y` and `I = 0` characterizes Eqs. (16)–(17).

## Source & Attribution

- **Title**: *On the information content of the difference from hamiltonian evolution*
- **Author(s)**: Marius Buliga (Institute of Mathematics of the Romanian Academy)
- **Copyright**: Copyright © 2019 Marius Buliga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1902.04598 (`arXiv:1902.04598v1`); arXiv math-ph (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The formalization covers all definitions, propositions, corollaries, and mechanical applications in the compiled preprint (`main.tex`, `arXiv:1902.04598v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Dual pairings, symplectic phase space, gradients, convex analysis, and variational cones (Section 3, lines 451–530)**: bilinear pairings `B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ` on real topological vector spaces, phase-space self-duality `⟪(q₁, p₁), (q₂, p₂)⟫ = B q₁ p₂ + B q₂ p₁`, linear conjugation `phaseConj (q, p) = (q, -p)`, symplectic form `ω(z₁, z₂) = B q₁ p₂ - B q₂ p₁ = ⟪phaseConj z₁, z₂⟫`, directional-derivative gradients `DH` and symplectic gradients `XH = phaseConj (DH)`, the class `Γ₀(X)`, extended-real indicators `χ_A`, `n`-monotonicity and cyclic monotonicity of subdifferential graphs, Fenchel inequality/reciprocity, and Fréchet normal / positive Bouligand tangent cone foundations (`frechetNormalCone`, `posTangentConeAt`).
- **Dissipative Hamiltonian principle and bipotentials (Section 1, Eqs. (1)–(10), lines 141–276)**: dissipative evolution `ż = XH(z, t) + phaseConj η` (equivalently `phaseConj ż = DH(z, t) + η`, componentwise `q̇ = ∂_p H + η_q`, `-ṗ = ∂_q H + η_p`) maximizing likelihood `π(z, ż, ·)` (Definition 1.1, Eqs. (2)–(3)), the antitone correspondence `I(z, z', z'') = infoContent (π z) z' z''` (Eq. (4)), admissibility conditions (`IsAdmissibleLikelihood`, Definition 1.2), global minimization of the `ℝ≥0∞`-valued Lebesgue integrated information content gap functional `G(c)` along dissipative trajectories (Eq. (5), `isDissipativeEvolution_infoContentGapFunctional_min`), specialization to pure Hamiltonian dynamics (Eq. (1), `I = χ_{0}`), bipotential equivalence (Proposition 1.3, Eqs. (6)–(7), `IsBipotentialB`) under slice infimum attainment (together with the counterexample `biposync_counterexample` lifted from `nonAttainingLikelihood` for unattained infima; see `## Formalization Notes`), separable bipotentials `fenchelBipotential (phasePairing B) Φ` (Eq. (8)), and the symplectic Brezis–Ekeland–Nayroles principle `η ∈ ∂Φ(ż)` (Corollary 1.4, Eqs. (9)–(10), `maximizesLikelihood_separable_iff`).
- **Mechanical applications (Section 2, Eqs. (11)–(17), lines 278–438)**:
  1. *Viscosity / Rayleigh dissipation* (Eq. (11)): conjugate `Φ*(q'', p'') = χ_{0}(q'') + φ*(p'')` and viscous equations `q̇ = ∂_p H`, `-ṗ = ∂_q H + η_p`, `η_p ∈ ∂φ(q̇)`.
  2. *Elasto-plasticity* (Eqs. (12)–(13)): extended phase space `(X × X_I) × (Y × Y_I)`, conjugate formula, general evolution system (Eq. (12)), and Hilbert-space reduction `q̇ = ∂_p K(p)`, `ṗ = f(t) - σ`, `q̇_I ∈ ∂φ(σ)` (Eq. (13)).
  3. *Damage* (Eqs. (14)–(15)): state constraint `d ∈ [0, 1]`, dissipation potential `φ(ḋ) = χ_{[0, +∞)}(ḋ) + Y₀ ḋ`, conjugate `φ*(η_r) = χ_{(-∞, Y₀]}(η_r)`, and coupled evolution and complementarity system `q̇ = ∂_p K`, `ḋ = ∂_r k`, `-ṗ = (1 - d) ∂_q E - f(t)`, `-ṙ = -E(q) + η_r`, `0 ≤ ḋ`, `η_r ≤ Y₀`, `(η_r - Y₀) ḋ = 0` (`damage_evolution_system`).
  4. *Unilateral contact* (unnumbered display at line 409; Eqs. (16)–(17)): polar cone conjugacy `(χ_K)* = χ_{K^∘}`, coupled evolution and complementarity system `q̇ = ∂_p H`, `-ṗ = ∂_q H + η_p`, `q ∈ M`, `q̇ ∈ T(q | M)`, `η_p ∈ N(q | M)`, `⟨q̇, η_p⟩ = 0` (`unilateralContact_evolution_system`), and polar duality `N(q | M)^∘ = T(q | M)` for convex sets `M`.
  5. *Linearly damped harmonic oscillator*: concrete instantiation on `ℝ × ℝ` with `H(q, p, t) = (p² + q²)/2` and `φ(v) = (γ/2) v²` (`γ > 0`).

## Section-to-Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 3 (lines 451–530) | [`Papers/arxiv_1902_04598/Basic.lean`](Papers/arxiv_1902_04598/Basic.lean) (`Papers.arxiv_1902_04598.Basic`) | `phasePairing`, `phaseConj`, `symplecticForm`, `IsGradientAt`, `IsSymplecticGradientAt`, `IsGammaZero`, `indicatorEReal`, `IsCyclicallyMonotonePairing`, `fenchelGap`, `fenchelGap_eq_zero_iff`, `evalPairing`, `frechetNormalCone`, `posTangentConeAt_eq_closure_cone_of_convex` |
| Section 1 (Eqs. (1)–(10), lines 141–276) | [`Papers/arxiv_1902_04598/BipotentialPrinciple.lean`](Papers/arxiv_1902_04598/BipotentialPrinciple.lean) (`Papers.arxiv_1902_04598.BipotentialPrinciple`) | `IsBipotential`, `IsLikelihoodPair`, `IsDissipativeEvolution`, `infoContentOfLikelihood`, `IsAdmissibleLikelihood`, `infoContentGapFunctional`, `isDissipativeEvolution_infoContentGapFunctional_min`, `isAdmissibleLikelihood_pureHamiltonian`, `isBipotentialB_of_isAdmissibleLikelihood`, `isAdmissibleLikelihood_of_isBipotentialB`, `biposync_counterexample`, `maximizesLikelihood_separable_iff` |
| Section 2 (Eqs. (11)–(17), lines 278–438) | [`Papers/arxiv_1902_04598/MechanicalApplications.lean`](Papers/arxiv_1902_04598/MechanicalApplications.lean) (`Papers.arxiv_1902_04598.MechanicalApplications`) | `fenchelConjugate_rayleighPotential`, `fenchelConjugate_elastoplasticPotential`, `elastoplastic_hilbert_reduction`, `damage_evolution_system`, `unilateralContact_evolution_system`, `polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex`, `dampedOscillator_witness` |

### Core Result Correspondence

| Compiled TeX item | TeX labels | Source span | Lean declarations |
|:--- |:--- |:--- |:--- |
| Definition 1.1 (Eqs. (2)–(3)) | `mainproblem`, `hamiltongap`, `likely` | `main.tex:159-178` | `Papers.arxiv_1902_04598.IsDissipativeEvolution`, `Papers.arxiv_1902_04598.isDissipativeEvolution_of_partial_hasFDerivAt`, `Papers.arxiv_1902_04598.MaximizesLikelihood` |
| Definition 1.2 | `likelyprop` | `main.tex:191-199` | `Papers.arxiv_1902_04598.IsAdmissibleLikelihood`, `Papers.arxiv_1902_04598.isAdmissibleLikelihood_def` |
| Proposition 1.3 (Eqs. (6)–(7)) | `biposync`, `bipoic`, `bipoequiv` | `main.tex:233-250` | `Papers.arxiv_1902_04598.bipotentialOfInfoContent`, `Papers.arxiv_1902_04598.IsBipotentialB`, `Papers.arxiv_1902_04598.isBipotentialB_of_isAdmissibleLikelihood`, `Papers.arxiv_1902_04598.isAdmissibleLikelihood_of_isBipotentialB`, `Papers.arxiv_1902_04598.biposync_counterexample` |
| Corollary 1.4 (Eqs. (9)–(10)) | `corsben`, `sepaic`, `sbennew` | `main.tex:263-275` | `Papers.arxiv_1902_04598.separableInfoContent`, `Papers.arxiv_1902_04598.maximizesLikelihood_separable_iff`, `Papers.arxiv_1902_04598.maximizesLikelihood_separable_outside_dom_counterexample` |
