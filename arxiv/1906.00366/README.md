# Partition Function of the Cyclic Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Steven S Poon, *"Partition function of the cyclic group"* (`arXiv:1906.00366`), formalized inside `namespace Papers.arxiv_1906_00366` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Partition function of the cyclic group*
- **Author(s)**: Steven S Poon
- **Copyright**: `\Copyright{The author. Released under the CC BY license (International 4.0).}`
- **Source**: https://arxiv.org/abs/1906.00366 (`arXiv:1906.00366v1`); arXiv math.CO (dated May 29, 2019; submitted 2019-06-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, theorem, and figure verification in `stevenspoon2019partition.tex` (`arXiv:1906.00366`) is proved unconditionally under standard Lean axioms with zero `sorry`s and zero extra axioms:

- **Theorem 1 (`Thm:CmPartixForm1`)**: exact Ramanujan-sum closed form for the cyclic group distinct-part partition count $Q_{m,t}(n)$ (`cycPartixCount_eq_ramanujanSum`, `cycPartixCount_eq_ramanujanSum_field`).
- **Urn Model (`Prop:UrnProbability`)**: probability distribution of modular sums of $t$-ball draws without replacement from $\{0, \dots, m - 1\}$ (`urnSumPMF_apply`, `urnDraw_prob_rat`).
- **Ferrers Diagram Decomposition (`Prop:ModPartixFuncNewForm`)**: root-of-unity polynomial expansion, row-weight decomposition via $A(m, t)$ (`altAFunction`), and positivity/boundary properties (`cycPartixCount_eq_sum_altAFunction`, `altAFunction_props`).
- **Theorem 2 (`Thm:PartixMax`) & Figure 1 (`fig:Diagram6`)**: complete characterization of maximizers $n \in \mathbb{Z}/m\mathbb{Z}$ of $Q_{m,t}(n)$ via $2$-adic valuations (`isMax_cycPartixCount_iff`, `isMax_cycPartixCount_iff_padicValNat`), constancy criterion (`cycPartixCount_const_iff_coprime`), and exact verification of `blockdiagram6.pdf` ($m = 6$).
- **Theorem 3 (`Thm:NecklacePartixBijection`) & Figure 2 (`fig:Necklace8`)**: exact four-case correspondence between $Q_{m,t}(n)$ and frequency-restricted binary necklaces (`cycPartixCount_eq_necklaceDivCount_cases`, `cycPartixCount_eq_necklaceDivCount_padicValNat`), identity-element corollaries for odd and even $m$, and row-by-row verification of `necklace8.pdf` ($m = 8$, total $36$, partitions of $0$ equal to $32$, $4$ excluded necklaces).

General background on necklace rotational frequencies, cutting–stitching equivalences, and the Moreau–Meštrović fixed-weight aperiodic necklace formula (cited as `[Mestrovic]` in the paper) is proved from first principles under standard Lean axioms in `PaperLib.Combinatorics.Words.NecklacePeriod` (`PaperLib/Combinatorics/Words/NecklacePeriod.lean`), building on `PaperLib.Combinatorics.Words.Necklace` and `PaperLib.NumberTheory.DirichletCharacter.RamanujanSum`.

See [Formalization Notes](#formalization-notes) for three minor discrepancies in intermediate display formulas from the preprint (`arXiv:1906.00366`), each accompanied by a Lean counterexample and exact repaired statement.

## Section-to-Module Map

| Paper Section / Figure | Main Formalized Content | Lean Module |
| :--- | :--- | :--- |
| §1.1, §2.1 (`Def:IntPartixFunc`, `Def:ModPartixFunc`, `Prop:ModPartixConv`) | $q_{m,t}(n)$, $Q_{m,t}(n)$, $Q^*_{m,t}(n)$, convolution, $\ddot{Q}_{m,t,s}(n)$, $\ddot{Q}^*_{m,t,s}(n)$ | `Papers/arxiv_1906_00366/Defs.lean` |
| §3.2 (`Def:AFunction`, `Prop:MobiusInvVar`, `Prop:RamanujanSumExp`) | $A(m, t)$, signed Möbius inversion, Ramanujan-sum divisor expansion | `Papers/arxiv_1906_00366/RamanujanTransform.lean` |
| §2.2–2.3 (`Def:FPolynomial`, `Prop:FGenIntPartix`, `Prop:DivisorEndo`, `Prop:FNewForm`, `Prop:FNewForm2`) | $F_m(x, y, z)$, divisor endomorphism fibers, root-of-unity evaluations | `Papers/arxiv_1906_00366/GeneratingPoly.lean` |
| §1.1, §2.2, §2.4–2.6 (`Prop:FJDFTPair`, `Prop:JNewForm`, `Prop:ModPartixSkipStarNewForm`, `Prop:ModPartixSkipNewForm`, `Thm:CmPartixForm1`) | DFT pair $J_{m,t,s}(u)$, $\Upsilon_{s,t}(\alpha, \beta)$, Theorem 1, divisibility matrix $M_m$ | `Papers/arxiv_1906_00366/MainFormula.lean` |
| §3.1 (`Prop:UrnProbability`) | Urn sample space, $\sum Q_{m,t}(n) = \binom{m}{t}$, `urnSumPMF` distribution | `Papers/arxiv_1906_00366/UrnModel.lean` |
| §3.2 (`Prop:ModPartixFuncNewForm`) | Cyclotomic vanishing, Ferrers-row formula, $A(m, t)$ properties, symmetry | `Papers/arxiv_1906_00366/FerrersDiagram.lean` |
| §3.2–3.3, Fig. 1 (`Thm:PartixMax`, `fig:Diagram6`) | Maximizers of $Q_{m,t}(n)$, constancy criterion, $m = 6$ block diagram | `Papers/arxiv_1906_00366/MaxPartition.lean` |
| §4.1 (`Def:NecklaceFreqFunc`, `Prop:NecklaceFreqFuncNewForm`, `Prop:NecklaceFreqFuncNewForm2`) | Frequency-restricted necklace counts $\lvert\mathcal{N}_{m,t,\langle n \rangle}\rvert$ | `Papers/arxiv_1906_00366/NecklaceCount.lean` |
| §4.2–4.3, Fig. 2 (`Thm:NecklacePartixBijection`, `fig:Necklace8`) | Subtraction formula, Theorem 3 (four cases), $n = 0$ corollaries, $m = 8$ table | `Papers/arxiv_1906_00366/NecklaceBijection.lean` |
| Root re-export | Umbrella export of all paper modules | `Papers/arxiv_1906_00366.lean` |

## Formalization Notes

This note records minor mathematical discrepancies observed in intermediate formulas and proof steps of Steven S Poon, *"Partition function of the cyclic group"* (`stevenspoon2019partition.tex`, `arXiv:1906.00366`), together with Lean counterexamples and exact repaired identities.

1. **Section 2.5 ( proof, line 317): parameter and modulus indices in the intermediate sum.**
   - **Source text**: Re-indexing the inverse DFT sum over divisors $d \mid m$ with $u = j d$ and $\gcd(m, u) = d$, the proof displays
     $$\ddot{Q}_{m,t,s}^*(n) = (1/m)\sum_{d\mid m}\Upsilon_{s,t}(m/d, m)\sum_{j\in(\mathbb{Z}/d\mathbb{Z})^\times}\lambda_{m/d}^{-jn}.$$
   - **Discrepancy**: For $u = j d$ with $\gcd(m, u) = d$, one has $\gcd(m, u) = d$ (not $m$) and $j$ runs over $(\mathbb{Z}/(m/d)\mathbb{Z})^\times$ (not $(\mathbb{Z}/d\mathbb{Z})^\times$); the correct intermediate expression is
     $$\frac{1}{m}\sum_{d\mid m}\Upsilon_{s,t}\!\left(\frac{m}{d}, d\right)\sum_{j\in(\mathbb{Z}/(m/d)\mathbb{Z})^\times}\lambda_{m/d}^{-jn} = \frac{1}{m}\sum_{d\mid m}\Upsilon_{s,t}\!\left(\frac{m}{d}, d\right) c_{m/d}(n),$$
     which upon replacing $d$ by $m/d$ yields the stated proposition formula.
   - **Lean counterexample**: `Papers.arxiv_1906_00366.skipPartixStarCount_proof_display_ne` (`Papers/arxiv_1906_00366/MainFormula.lean`) at $m = 2$, $t = 1$, $s = 3$, $n = 1$, where $\ddot{Q}^*_{2,1,3}(1) = 1$ while the displayed expression evaluates to $0$.
   - **Repaired / verified statement**: `Papers.arxiv_1906_00366.skipPartixStarCount_eq_ramanujanSum` (`Papers/arxiv_1906_00366/MainFormula.lean`), verifying Proposition `Prop:ModPartixSkipStarNewForm` verbatim.

2. **Section 2.6 (, line 348): omitted $u = m$ term in $\mathbf{M_m q} = \mathbf{q'}$.**
   - **Source text**: Defining $\mathbf{q} = (Q_{m,0}(n), Q_{m,1}(n), \dots, Q_{m,m-1}(n))$ ($0 \le v \le m - 1$), $\mathbf{q'} = (\ddot{Q}_{m,0,1}(n), \dots, \ddot{Q}_{m,0,m}(n))$ ($1 \le s \le m$), and the $m \times m$ divisibility matrix $(M_m)_{s,v} = [s \mid v]$, the text writes $\mathbf{M_m q} = \mathbf{q'}$.
   - **Discrepancy**: The sum $\ddot{Q}_{m,0,s}(n) = \sum_{0 \le u \le m,\, s \mid u} Q_{m,u}(n)$ also includes $u = m$ whenever $s \mid m$, contributing $[s \mid m]\, Q_{m,m}(n)$ (which equals $1$ when $n \equiv \sum_{j=0}^{m-1} j \pmod m$). Note that $\det(M_m) = (-1)^{m-1}$ holds as stated, and the primary proof of Theorem 1 via $s = m + 1$ (line 342) is unaffected.
   - **Lean counterexample**: `Papers.arxiv_1906_00366.divisibilityMatrix_two_mulVec_ne` (`Papers/arxiv_1906_00366/MainFormula.lean`) at $m = 2$, $n = 1 \in \mathbb{Z}/2\mathbb{Z}$, $s = 1$, where $(M_2 \mathbf{q})_1 = 1 \ne 2 = \ddot{Q}_{2,0,1}(1)$ because $Q_{2,2}(1) = 1$.
   - **Repaired / verified statement**: `Papers.arxiv_1906_00366.divisibilityMatrix_mulVec_add` (`Papers/arxiv_1906_00366/MainFormula.lean`), proving $(M_m \mathbf{q})_s + [s \mid m]\, Q_{m,m}(n) = \ddot{Q}_{m,0,s}(n)$ alongside `divisibilityMatrix_det` ($\det(M_m) = (-1)^{m-1}$).

3. **Section 3.2 ( proof, line 445): inner divisor index in the proof display.**
   - **Source text**: Applying `Prop:RamanujanSumExp` in the proof of `Prop:ModPartixFuncNewForm`, the inner summation is written over $d_2 \mid (m/d_1, t)$:
     $$Q_{m,t}(n) = \sum_{d_1 \mid (m, t)} [d_1 \mid n]\,\frac{d_1}{m} \sum_{d_2 \mid (m/d_1, t)} \mu(d_2)(-1)^{t(d_1 d_2 + 1)/(d_1 d_2)}\binom{m/(d_1 d_2)}{t/(d_1 d_2)}.$$
   - **Discrepancy**: Since `Prop:RamanujanSumExp` applies to divisors of $\gcd(m, t)$, the inner index is $d_2 \mid (m, t)/d_1 = (m/d_1, t/d_1)$ rather than $d_2 \mid (m/d_1, t)$. When $d_2 \mid (m/d_1, t)$ fails to divide $t / d_1$, the term $t / (d_1 d_2)$ is non-integral (and even under integer floor division the displayed formula disagrees with $Q_{m,t}(n)$).
   - **Lean counterexample**: `Papers.arxiv_1906_00366.modPartixFuncNewForm_proof_display_ne` (`Papers/arxiv_1906_00366/FerrersDiagram.lean`) at $m = 4$, $t = 2$, $n = 0$, where $d_1 = 2, d_2 = 2$ enters with $2 \cdot 2 \nmid 2$ and integer floor division yields $1/2 \ne 1 = Q_{4,2}(0)$.
   - **Repaired / verified statement**: `Papers.arxiv_1906_00366.cycPartixCount_eq_sum_altAFunction` (`Papers/arxiv_1906_00366/FerrersDiagram.lean`), verifying both identities of Proposition `Prop:ModPartixFuncNewForm` verbatim.
