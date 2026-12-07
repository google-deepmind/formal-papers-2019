# Enriched Categories and Tropical Mathematics (`arXiv:1909.07620v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Soichiro Fujii, *Enriched categories and tropical mathematics* (`arXiv:1909.07620v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_1909_07620`.

## Formalization Notes

The notes below record mathematical statement and formula discrepancies identified in the compiled LaTeX source (`0paper.tex`, `arXiv:1909.07620v2`: Soichiro Fujii, *Enriched categories and tropical mathematics*, 2019) during formalization in Lean 4, together with the verified Lean counterexamples and amended statements.

### 1. Legendre–Fenchel biconjugate order direction and $-\infty$-dichotomy (`ex:Legendre_Fenchel`, lines 790 and 977–979)

- **Source location**: `0paper.tex`, Section 3, `ex:Legendre_Fenchel`, line 790 (and revisited in Section 4, lines 977–979).
- **Note**:
  1. Line 790 states that for any function $f\colon \mathbb{R}^n \to [-\infty, \infty]$, its biconjugate $(f^\ast)^\ast$ is *"the least (with respect to the pointwise order $\leq$) lower-semicontinuous convex function above $f$"*. Under the pointwise order $\le$ on $\mathbb{R}^n \to [-\infty,\infty]$, $(f^\ast)^\ast$ satisfies $(f^\ast)^\ast \le f$ (`fenchelConjugate_flip_fenchelConjugate_le`) and is the **greatest** lower-semicontinuous convex minorant **below** $f$ (up to item 2 below), rather than the least one above $f$ (the phrasing reverses the pointwise order $\le$ with the reversed order $\ge$ of $\overline{\mathbb{R}}_{\mathrm{min},+}$).
  2. Both line 790 and the Section 4 restatement at lines 977–979 omit the degenerate $-\infty$ dichotomy on the extended codomain $[-\infty, \infty]$: any function $f\colon \mathbb{R}^n \to [-\infty, \infty]$ taking $-\infty$ at some point satisfies $f^\ast \equiv +\infty$ and hence $(f^\ast)^\ast \equiv -\infty$, so $(f^\ast)^\ast \ne f$ whenever $f$ attains both $-\infty$ and a value strictly above $-\infty$, even if $f$ is lower semicontinuous and convex.
- **Lean counterexamples**:
  - `QMat.lfCounterSpike` (`Matrices.lean`): the spike function $f(0)=1$, $f(x)=0$ ($x \ne 0$) on `EuclideanSpace ℝ (Fin 1)` satisfies `¬ (lfCounterSpike ≤ (lfCounterSpike⋆)⋆)` (`QMat.not_lfCounterSpike_le_biconjugate`).
  - `QMat.lfCounterBotPoint` (`Matrices.lean` and `IsbellExamples.lean`): the point indicator $f(0)=-\infty$, $f(x)=+\infty$ ($x \ne 0$) on `EuclideanSpace ℝ (Fin 1)` is convex (`QMat.lfCounterBotPoint_convex`) and lower semicontinuous (`QMat.lfCounterBotPoint_lowerSemicontinuous`), yet `(lfCounterBotPoint⋆)⋆ ≠ lfCounterBotPoint` (`QMat.lfCounterBotPoint_biconjugate_ne`) and it does not lie in the row image of `IsbellHull (QMat.euclideanPairingMat 1)` (`IsbellHull.not_mem_range_row_euclideanPairingMat_lfCounterBotPoint`).
- **Amended formalization**:
  - `QMat.fenchelBiconjugate_isGreatest_lsc_convex_below` (`Matrices.lean`): $(f^\star)^\star$ is the greatest pointwise function below $f$ that is lower semicontinuous, has convex real epigraph, and satisfies `(∀ x, h x ≠ ⊥) ∨ h = ⊥`.
  - `IsbellHull.mem_range_row_euclideanPairingMat_iff` (`IsbellExamples.lean`): exact equivalence between membership in the row projection of `IsbellHull (QMat.euclideanPairingMat n)`, being a Fenchel conjugate, being a biconjugate fixed point, and lower-semicontinuous convexity together with `(∀ x, f x ≠ ⊥) ∨ f = ⊥`.

### 2. Dual-action symbol in the proof of `prop:comp_semimod_duality` (line 1081)

- **Source location**: `0paper.tex`, Section 5, proof of `prop:comp_semimod_duality`, line 1081.
- **Note**: In listing the axioms for the dual right complete semimodule $\mathcal{M}^{\mathrm{op}} = (M, \succeq_{\mathcal{M}}, \searrow_{\mathcal{M}})$, line 1081 prints the copower $\ast_{\mathcal{M}}$ instead of the power $\searrow_{\mathcal{M}}$ in the two supremum-to-infimum equations: $(\bigvee_{i\in I} x_i) \ast_{\mathcal{M}} m = \bigwedge_{i\in I} (x_i \ast_{\mathcal{M}} m)$ and $x \ast_{\mathcal{M}} (\bigwedge_{i\in I} m_i) = \bigwedge_{i\in I} (x \ast_{\mathcal{M}} m_i)$. The copower $\ast_{\mathcal{M}}$ preserves arbitrary suprema in both arguments rather than turning suprema into infima.
- **Lean counterexample**: `not_sSup_smul_eq_iInf_truthVal` (`Semimodules.lean`), on `TruthVal` acting on itself: `(sSup {⊥, ⊤}) • (⊤ : TruthVal) = ⊤ ≠ ⊥ = ⨅ x ∈ ({⊥, ⊤} : Set TruthVal), x • ⊤`.
- **Amended formalization**: `CompleteSemimodule.sSup_smPower`, `CompleteSemimodule.smPower_sInf`, and `DualSemimodule.instIsRightCompleteSemimodule` (`Semimodules.lean`) prove the dual identities for `CompleteSemimodule.smPower` ($\searrow_{\mathcal{M}}$), matching the statement of `prop:comp_semimod_duality`.

### 3. Swapped residuation operations in the definition of $\mathrm{Isb}(\mathcal{C})$ (lines 1284 and 1288)

- **Source location**: `0paper.tex`, Section 6, explicit definition of the MacNeille completion $\mathrm{Isb}(\mathcal{C})$, lines 1284 and 1288.
- **Note**: Lines 1284 and 1288 define the hom-object $\mathrm{Isb}(\mathcal{C})((X, Y), (X', Y'))$ by
  $$\bigwedge_{c \in \mathcal{C}} X'_{\ast, c} \searrow X_{\ast, c} \qquad\text{and}\qquad \bigwedge_{c \in \mathcal{C}} Y'_{c, \ast} \swarrow Y_{c, \ast},$$
  swapping $\searrow$ and $\swarrow$ relative to `def:comp_semimod_to_Qcat` ($\mathcal{M}(m, m') = m' \swarrow_{\mathcal{M}} m$) and `prop:Isbell_hull_as_hull`. Under this swap:
  1. Even when $\mathcal{Q}$ is commutative, both printed formulas reverse the order and compute $\mathrm{Isb}(\mathcal{C})((X', Y'), (X, Y))$ instead of $\mathrm{Isb}(\mathcal{C})((X, Y), (X', Y'))$.
  2. When $\mathcal{Q}$ is noncommutative, the two printed formulas are not even equal to one another.
- **Lean counterexamples**:
  - `macNeillePrintedRowFormula_ne_hom_truthVal` (`MacNeilleCompletion.lean`): on the two-element preorder `TruthVal`-category on `Bool` (`false ≤ true`), there exist `p₀ < p₁` in `IsbellHull C.toQMat` with `C.isbellCompletion.hom p₀ p₁ = 1`, while the literal printed row formula `⨅ c, p'.row_{*, c} ⇨ᵣ p.row_{*, c}` evaluates to `⊥ ≠ 1`.
  - `macNeillePrintedRowFormula_ne_printedColFormula_binRel` (`MacNeilleCompletion.lean`): on the one-object `BinRel Bool`-category `binRelIdCat` (`hom () () = 1`), there exist `p, p' : IsbellHull binRelIdCat.toQMat` for which `⨅ c, p'.row_{*, c} ⇨ᵣ p.row_{*, c}` and `⨅ c, p.col_{c, *} ⇨ₗ p'.col_{c, *}` are distinct relations.
- **Amended formalization**: `QCategory.isbellCompletion_hom_eq_row` (`⨅ c, p.row_{*, c} ⇨ₗ p'.row_{*, c}`, i.e. $X'_{\ast, c} \swarrow X_{\ast, c}$) and `QCategory.isbellCompletion_hom_eq_col` (`⨅ c, p'.col_{c, *} ⇨ᵣ p.col_{c, *}`, i.e. $Y'_{c, \ast} \searrow Y_{c, \ast}$) in `MacNeilleCompletion.lean`, matching `IsbellHull.smHom_eq_row` and `IsbellHull.smHom_eq_col` in `IsbellHull.lean` and consistent with the enriched Yoneda isomorphism `QCategory.yonedaIso` and the directed tight-span $\ell_\infty$ metric `QCategory.isbellCompletion_nnrMin_hom_toENNReal_eq_row`.

## Source & Attribution

- **Title**: *Enriched categories and tropical mathematics*
- **Author(s)**: Soichiro Fujii
- **Copyright**: Copyright © 2019 Soichiro Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1909.07620 (`arXiv:1909.07620v2`); arXiv math.CT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, corollaries, examples, and proofs in Sections 2–6 of `0paper.tex` (up to `\end{document}` at line 1301; Section 1 is an expository introduction and `\begin{comment}` blocks are excluded). All declarations are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`s.

Three minor statement/proof/formula discrepancies in the compiled source text—the convex-envelope order direction and $-\infty$-dichotomy in `ex:Legendre_Fenchel`, the dual-action symbol in the proof of `prop:comp_semimod_duality`, and the swapped residuation arrows in the explicit definition of $\mathrm{Isb}(\mathcal{C})$—are documented with compiling counterexamples and repaired Lean theorems in `## Formalization Notes`.

## Canonical Upstream Carriers Reused

- **Quantales**: `IsQuantale`, `Quantale.le_leftMulResiduation_iff`, `Quantale.le_rightMulResiduation_iff` (`Mathlib.Algebra.Order.Quantale`), `Set.isQuantale` (`PaperLib.Algebra.Order.InvolutiveQuantale`), and `AddQuantale.rightAddResiduation` / `EReal.rightAddResiduation_eq` (`TauCeti.Data.EReal.Quantale`).
- **Convex analysis & inner product spaces**: `EuclideanSpace ℝ (Fin n)` and `innerₗ` (`Mathlib.Analysis.InnerProductSpace.PiL2`), plus `TauCeti.fenchelConjugate` and `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_iff` (`TauCeti.Analysis.Convex.FenchelMoreau`).
- **Order & metric spaces**: `Order.Frame` (`Mathlib.Order.CompleteBooleanAlgebra`), `Concept` (`Mathlib.Order.Concept`), `DedekindCut` (`Mathlib.Order.Completion`), `PseudoEMetricSpace`, `MetricSpace`, and `IsUltrametricDist` (`Mathlib.Topology.MetricSpace.Ultra.Basic`).

## Module Map

Root entrypoint: [`Papers/arxiv_1909_07620.lean`](Papers/arxiv_1909_07620/)

| Module | Source Scope | Main Formalized Content |
|:--- |:--- |:--- |
| [`Quantales.lean`](Papers/arxiv_1909_07620/Quantales.lean) | Section 2 (L230–427) | Idempotent-semiring order, poset adjoint functor theorem, three quantale residuation adjunctions, idempotent-semifield triviality, `RMax` (`mul_table`, `residuation_table`, `unique_sSup_preserving_ext_add`), and `RMin` (`negOrderIso`, `negMulEquiv`). |
| [`QuantaleExamples.lean`](Papers/arxiv_1909_07620/QuantaleExamples.lean) | Section 2 (L429–445) | Lawvere quantale `NNRMin`, nonpositive max-plus quantale `NPRMax`, impossibility of a quantale on `([0, ∞], ≤)` extending `+`, and discrete variants `ZMax`, `ZMin`, `NNZMin`. |
| [`LocaleAndRelationQuantales.lean`](Papers/arxiv_1909_07620/LocaleAndRelationQuantales.lean) | Section 2 (L447–492) | Frame/locale and complete-linear-order quantales, `NNRMinMax`, `TruthVal`, free quantale `Set M` commutativity, and `BinRel A`. |
| [`AdjFixedPoint.lean`](Papers/arxiv_1909_07620/AdjFixedPoint.lean) | Section 4 (L909–960) | Abstract adjunction fixed points `AdjFixedPoint f u`, induced partial order, adjoints `leftMk ⊣ fst` and `snd ⊣ rightMk`, infima/suprema formulas, and induced complete lattices. |
| [`Matrices.lean`](Papers/arxiv_1909_07620/Matrices.lean) | Section 3 (L495–792) | `QMat`, composition, matrix quantales, `rightExt`/`rightLift` adjunctions, transpose/vector/scalar operations, `QMat TruthVal A A ≃* BinRel A`, and Legendre–Fenchel via `RMin`-matrices + repaired convex envelope (`lfCounterSpike`, `lfCounterBotPoint`). |
| [`Semimodules.lean`](Papers/arxiv_1909_07620/Semimodules.lean) | Section 5 (L1025–1099) | `RevQuantale`, `IsLeftCompleteSemimodule`, `IsRightCompleteSemimodule`, `smHom`/`smPower`, duality `DualSemimodule`, `RevOpQuantale`, products, and `not_sSup_smul_eq_iInf_truthVal`. |
| [`Subsemimodules.lean`](Papers/arxiv_1909_07620/Subsemimodules.lean) | Section 5 (L1101–1112) | `IsLeftCompleteSubsemimodule`, `IsRightCompleteSubsemimodule`, generated subsemimodules, induced complete-semimodule structures, and dual correspondence. |
| [`IsbellHull.lean`](Papers/arxiv_1909_07620/IsbellHull.lean) | Sections 4–5 (L858–974, L1113–1144) | `IsbellHull Z`, maximal under-approximation characterization, `CompleteLattice`, `toAdjFixedPointOrderIso`, generated subsemimodule realization, `IsLeftCompleteSemimodule Q (IsbellHull Z)`, and `smHom_eq_col`/`smHom_eq_row`. |
| [`IsbellExamples.lean`](Papers/arxiv_1909_07620/IsbellExamples.lean) | Sections 4–5 (L977–1023, L1145–1156) | Willerton Legendre–Fenchel characterization, powerset adjunctions, `orderIsoConcept`, `orderIsoDedekindCut`, `GeneralizedMetricSpace` / directed tight span, commutative transpose duality, and unprojectivized tropical polytopes. |
| [`QCategories.lean`](Papers/arxiv_1909_07620/QCategories.lean) | Section 6 (L1170–1271) | `QCategory` and `equivQMat`, `TruthVal`/`NNRMin`/`NNRMinMax` equivalences with all three Lawvere strict-generality witnesses, `ofSemimodule`, preorder/skeletality/copowers/powers/completeness, and Stubbe's bijection. |
| [`MacNeilleCompletion.lean`](Papers/arxiv_1909_07620/MacNeilleCompletion.lean) | Sections 4, 6 (L1019–1022, L1274–1297) | `isbellCompletion`, repaired hom formulas, counterexamples to the swapped source displays, directed tight-span `ℓ_∞` metric, enriched Yoneda `yonedaIso`, and Isbell-hull realization theorems. |
