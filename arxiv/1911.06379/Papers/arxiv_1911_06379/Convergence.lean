module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa, Mauricio
   Delbracio, Pablo Musé, Pauline Tan, "Solving Inverse Problems by Joint Posterior Maximization
   with a VAE Prior", arXiv:1911.06379, https://arxiv.org/abs/1911.06379v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan, "Solving Inverse Problems by Joint Posterior
Maximization with a VAE Prior", arXiv:1911.06379 (v1), https://arxiv.org/abs/1911.06379v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1911_06379.Algorithms

/-!
# Convergence Guarantees for JPMAP Algorithms 1–3 (Theorem 1, Propositions 1 and 2)

Formalization of Appendix A Theorem 1 (`thm:Gorski2007`, `newdemo.tex:15-38`),
Section 2.2 Proposition 1 (`thm:convergence-exact`, `body.tex:167-180`,
`newdemo.tex:123-151`), and Proposition 2 (`thm:convergence-approx`,
`body.tex:256-267`, `newdemo.tex:159-244`) of Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`).

The general Gorski–Pfeuffer–Klamroth (2007) Alternate Convex Search convergence theory and its
non-biconvex extension are formalized in
`PaperLib.Optimization.FirstOrder.AlternatingMinimization.AlternateConvexSearch` and specialized
here to `jpmapEnergy1Prod` and Algorithms 1–3.

## Main declarations

* `Papers.arxiv_1911_06379.gorski_acs_part1_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_part2_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_xz_part1_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_xz_part2_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_convergence_xz_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_convergence_thm1`: 1-to-1 recalls of Appendix A Theorem 1
  (`thm:Gorski2007`) Parts 1–2 (weak continuity hypotheses) and combined Parts 1–3 from
  `PaperLib.Optimization`.
* `Papers.arxiv_1911_06379.mem_sublevel_jpmapExactSeq`,
  `Papers.arxiv_1911_06379.mem_sublevel_jpmapExactSeqInit`,
  `Papers.arxiv_1911_06379.convergence_exact_part1`,
  `Papers.arxiv_1911_06379.convergence_exact_part2`,
  `Papers.arxiv_1911_06379.convergence_exact_part3`,
  `Papers.arxiv_1911_06379.convergence_exact`,
  `Papers.arxiv_1911_06379.convergence_exact_init`: Proposition 1 (`thm:convergence-exact`) for
  Algorithm 1 under the sharp latent growth condition `hcoerc`.
* `Papers.arxiv_1911_06379.mem_sublevel_jpmapApproxSeq`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2_part1`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2_part2`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2_part3`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2`: Proposition 2 (`thm:convergence-approx`) for
  Algorithm 2 under `hcoerc`.
* `Papers.arxiv_1911_06379.mem_sublevel_jpmapFastSeq`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3_part1`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3_part2`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3_part3`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3`: Proposition 2 (`thm:convergence-approx`) for
  Algorithm 3 under `hcoerc`.

## Source correspondence

* Appendix A, Theorem 1 (`thm:Gorski2007`, `newdemo.tex:15-38`) ↔
  `Papers.arxiv_1911_06379.gorski_acs_part1_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_part2_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_xz_part1_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_xz_part2_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_convergence_xz_thm1`,
  `Papers.arxiv_1911_06379.gorski_acs_convergence_thm1`.
* Section 2.2, Proposition 1 (`thm:convergence-exact`, `body.tex:167-180`,
  `newdemo.tex:123-151`) ↔ `Papers.arxiv_1911_06379.mem_sublevel_jpmapExactSeq`,
  `Papers.arxiv_1911_06379.mem_sublevel_jpmapExactSeqInit`,
  `Papers.arxiv_1911_06379.convergence_exact_part1`,
  `Papers.arxiv_1911_06379.convergence_exact_part2`,
  `Papers.arxiv_1911_06379.convergence_exact_part3`,
  `Papers.arxiv_1911_06379.convergence_exact`,
  `Papers.arxiv_1911_06379.convergence_exact_init`.
* Section 2.2, Proposition 2 (`thm:convergence-approx`, `body.tex:256-267`,
  `newdemo.tex:159-244`) ↔ `Papers.arxiv_1911_06379.mem_sublevel_jpmapApproxSeq`,
  `Papers.arxiv_1911_06379.mem_sublevel_jpmapFastSeq`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2_part1`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2_part2`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2_part3`,
  `Papers.arxiv_1911_06379.convergence_approx_alg2`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3_part1`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3_part2`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3_part3`,
  `Papers.arxiv_1911_06379.convergence_approx_alg3`.

## Formalization Notes

* In `body.tex:409`, the conclusion remarks cite Lemma 2 (`z-convexity`) where
  Assumption 1 (`exact-approximation`) is intended. See `README.md#formalization-notes`.
-/

public section

open Filter PaperLib.Optimization Set
open _root_.Optimization
open scoped Topology

namespace Papers.arxiv_1911_06379

/-! ### Theorem 1: Convergence of Alternate Convex Search -/

section Theorem1Recall

/-- **Theorem 1, Part 1** (`thm:Gorski2007`, `newdemo.tex:15-19`; Gorski, Pfeuffer, and
Klamroth 2007, Theorem 4.9(1)) for eventual `z`-then-`x` Alternate Convex Search under weak
continuity hypotheses (without differentiability, biconvexity, or uniqueness). -/
theorem gorski_acs_part1_thm1 {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsEventuallyACSSeqOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty :=
  gorski_acs_part1 hX hZ hJ hacs hK hseqK

/-- **Theorem 1, Part 2** (`thm:Gorski2007`, `newdemo.tex:20-23`; Gorski, Pfeuffer, and
Klamroth 2007, Theorem 4.9(2)) for eventual `z`-then-`x` Alternate Convex Search under weak
continuity hypotheses (without differentiability or biconvexity). -/
theorem gorski_acs_part2_thm1 {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsEventuallyACSSeqOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K) :
    (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) :=
  gorski_acs_part2 hX hZ hJ hacs hK hseqK

/-- **Theorem 1, Part 1** (`thm:Gorski2007`, `newdemo.tex:6-7, 15-19`) for `x`-then-`z` Alternate
Convex Search under weak continuity hypotheses (without differentiability, biconvexity, or
uniqueness). -/
theorem gorski_acs_xz_part1_thm1 {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsACSSeqXZOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty := by
  let seq' : ℕ → E₂ × E₁ := fun n ↦ (seq n).swap
  let J' : E₂ × E₁ → ℝ := J ∘ Prod.swap
  have hJ' : ContinuousOn J' (Z ×ˢ X) :=
    hJ.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  obtain ⟨hanti, hv, _⟩ := gorski_acs_part1 hZ hX hJ' hacs.swap.isEventuallyACSSeqOn
    (hK.image continuous_swap) fun n ↦ ⟨seq n, hseqK n, rfl⟩
  exact ⟨hanti, hv, clusterSet_nonempty_of_isCompact hK (Eventually.of_forall hseqK)⟩

/-- **Theorem 1, Part 2** (`thm:Gorski2007`, `newdemo.tex:6-7, 20-23`) for `x`-then-`z` Alternate
Convex Search under weak continuity hypotheses (without differentiability or biconvexity). -/
theorem gorski_acs_xz_part2_thm1 {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hJ : ContinuousOn J (X ×ˢ Z)) (hacs : IsACSSeqXZOn J X Z seq)
    (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K) :
    (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) := by
  let seq' : ℕ → E₂ × E₁ := fun n ↦ (seq n).swap
  let J' : E₂ × E₁ → ℝ := J ∘ Prod.swap
  have hJ' : ContinuousOn J' (Z ×ˢ X) :=
    hJ.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  obtain ⟨hopt', hval'⟩ := gorski_acs_part2 hZ hX hJ' hacs.swap.isEventuallyACSSeqOn
    (hK.image continuous_swap) fun n ↦ ⟨seq n, hseqK n, rfl⟩
  have hacc : ∀ p ∈ clusterSet seq, p.swap ∈ clusterSet seq' := fun p hp ↦ by
    simpa [seq', Function.comp_def] using hp.continuousAt_comp continuous_swap.continuousAt
  refine ⟨fun p hp ↦ ?_, fun p hp q hq ↦ hval' p.swap (hacc p hp) q.swap (hacc q hq)⟩
  have h := hopt' p.swap (hacc p hp)
  exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- **Theorem 1 (Combined Parts 1–3)** (`thm:Gorski2007`, `newdemo.tex:6-7, 15-38`; Gorski,
Pfeuffer, and Klamroth 2007, Theorem 4.9 and Corollary 4.10) for `x`-then-`z` Alternate Convex
Search on closed sets `X ⊆ E₁` and `Z ⊆ E₂`. -/
theorem gorski_acs_convergence_xz_thm1 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hdiff : Differentiable ℝ J) (hbiconvex : IsBiconvexOn J X Z)
    (hacs : IsACSSeqXZOn J X Z seq) (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J X p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Z p.1) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty ∧ (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) ∧
      IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) ∧
      (∀ p ∈ clusterSet seq, p ∈ interior (X ×ˢ Z) → IsStationaryPoint J p) :=
  gorski_acs_convergence_xz hX hZ hdiff hbiconvex hacs hK hseqK huniqX huniqZ

/-- **Theorem 1 (Combined Parts 1–3)** (`thm:Gorski2007`, `newdemo.tex:15-38`) for `z`-then-`x`
eventual Alternate Convex Search sequences matching the update order in Algorithms 1–3. -/
theorem gorski_acs_convergence_thm1 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {J : E₁ × E₂ → ℝ} {X : Set E₁} {Z : Set E₂}
    {seq : ℕ → E₁ × E₂} {K : Set (E₁ × E₂)} (hX : IsClosed X) (hZ : IsClosed Z)
    (hdiff : Differentiable ℝ J) (hbiconvex : IsBiconvexOn J X Z)
    (hacs : IsEventuallyACSSeqOn J X Z seq) (hK : IsCompact K) (hseqK : ∀ n, seq n ∈ K)
    (huniqX : ∀ p ∈ clusterSet seq, HasUniqueXMinOn J X p.2)
    (huniqZ : ∀ p ∈ clusterSet seq, HasUniqueZMinOn J Z p.1) :
    Antitone (fun n ↦ J (seq n)) ∧
      (∃ v : ℝ, Filter.Tendsto (fun n ↦ J (seq n)) Filter.atTop (nhds v)) ∧
      (clusterSet seq).Nonempty ∧ (∀ p ∈ clusterSet seq, IsPartialOptOn J X Z p) ∧
      (∀ p ∈ clusterSet seq, ∀ q ∈ clusterSet seq, J p = J q) ∧
      IsConnected (clusterSet seq) ∧ IsCompact (clusterSet seq) ∧
      (∀ p ∈ clusterSet seq, p ∈ interior (X ×ˢ Z) → IsStationaryPoint J p) :=
  gorski_acs_convergence hX hZ hdiff hbiconvex hacs hK hseqK huniqX huniqZ

end Theorem1Recall

/-! ### Proposition 1: Convergence of Algorithm 1 -/

section Proposition1

variable {n m k : ℕ}

/-- Every iterate $(x_t, z_t)$ of Algorithm 1 under Assumption 1 (`ExactApproximation`) lies in
the initial sublevel set $\{p \mid J_1(p) \le J_1(x_0, z_0)\}$ (`newdemo.tex` line 133). -/
theorem mem_sublevel_jpmapExactSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    jpmapExactSeq M dec enc x₀ z₀ t ∈
      {p | jpmapEnergy1Prod M dec p ≤ jpmapEnergy1 M dec x₀ z₀} := by
  simpa only [Set.mem_ofPred_eq, jpmapExactSeq_zero, jpmapEnergy1Prod_apply] using
    antitone_jpmapEnergy1_jpmapExactSeq hExact x₀ z₀ (Nat.zero_le t)

/-- Every iterate of the $x_0$-only Algorithm 1 sequence `jpmapExactSeqInit` under Assumption 1
lies in the sublevel set `{p | J_1(p) ≤ J_1(x₀, zMin enc x₀)}`. -/
theorem mem_sublevel_jpmapExactSeqInit {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    jpmapExactSeqInit M dec enc x₀ t ∈
      {p | jpmapEnergy1Prod M dec p ≤ jpmapEnergy1 M dec x₀ (zMin enc x₀)} := by
  rw [jpmapExactSeqInit_def]
  exact mem_sublevel_jpmapExactSeq hExact x₀ (zMin enc x₀) t

/-- **Proposition 1, Part 1** (`thm:convergence-exact`, `body.tex` lines 167–173,
`newdemo.tex` lines 125–136): under Assumption 1 and the latent coercivity growth condition
`hcoerc`, `{J_1(x_t, z_t)}` converges monotonically and `{(x_t, z_t)}` has at least one
accumulation point. -/
theorem convergence_exact_part1 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeq M dec enc x₀ z₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeq M dec enc x₀ z₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapExactSeq M dec enc x₀ z₀)).Nonempty :=
  gorski_acs_part1 isClosed_univ isClosed_univ
    (continuous_jpmapEnergy1Prod M dec).continuousOn
    (hExact.isACSSeqOn_jpmapExactSeq x₀ z₀).isEventuallyACSSeqOn
    (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
    (mem_sublevel_jpmapExactSeq hExact x₀ z₀)

/-- **Proposition 1, Part 2** (`thm:convergence-exact`, `body.tex` lines 174–175,
`newdemo.tex` lines 138–150): under Assumption 1 and `hcoerc`, all accumulation points of
Algorithm 1 are partial optima of $J_1$ with identical energy. -/
theorem convergence_exact_part2 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    (∀ p ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
      IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
        ∀ q ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) := by
  obtain ⟨hoptOn, hval⟩ :=
    gorski_acs_part2 isClosed_univ isClosed_univ
      (continuous_jpmapEnergy1Prod M dec).continuousOn
      (hExact.isACSSeqOn_jpmapExactSeq x₀ z₀).isEventuallyACSSeqOn
      (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
      (mem_sublevel_jpmapExactSeq hExact x₀ z₀)
  exact ⟨fun p hp ↦ (isPartialOptOn_univ_iff (jpmapEnergy1Prod M dec) p).mp (hoptOn p hp), hval⟩

/-- **Proposition 1, Part 3** (`thm:convergence-exact`, `body.tex` lines 176–179,
`newdemo.tex` lines 138–150): under Assumption 1, `hcoerc`, and differentiability of $J_1$, all
accumulation points of Algorithm 1 are stationary points of $J_1$ and form a connected, compact
set. -/
theorem convergence_exact_part3 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hDiff : Differentiable ℝ (jpmapEnergy1Prod M dec))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    (∀ p ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
      IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      IsConnected (clusterSet (jpmapExactSeq M dec enc x₀ z₀)) ∧
      IsCompact (clusterSet (jpmapExactSeq M dec enc x₀ z₀)) := by
  obtain ⟨_, _, _, _, hstat, _, hconn, hcomp⟩ :=
    gorski_acs_convergence_univ hDiff hExact.isBiconvexOn_univ
      (hExact.isACSSeqOn_jpmapExactSeq x₀ z₀)
      (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
      (mem_sublevel_jpmapExactSeq hExact x₀ z₀)
      (fun p _ ↦ hasUniqueXMinOn_univ_jpmapEnergy1Prod M dec p.2)
      (fun p _ ↦ hExact.hasUniqueZMinOn_univ_jpmapEnergy1Prod p.1)
  exact ⟨hstat, hconn, hcomp⟩

/-- **Proposition 1 (Combined Convergence of Algorithm 1)** (`thm:convergence-exact`,
`body.tex` lines 167–180, `newdemo.tex` lines 123–151). -/
theorem convergence_exact {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hDiff : Differentiable ℝ (jpmapEnergy1Prod M dec))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeq M dec enc x₀ z₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeq M dec enc x₀ z₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapExactSeq M dec enc x₀ z₀)).Nonempty ∧
      (∀ p ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
        IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
        IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
        ∀ q ∈ clusterSet (jpmapExactSeq M dec enc x₀ z₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) ∧
      IsConnected (clusterSet (jpmapExactSeq M dec enc x₀ z₀)) ∧
      IsCompact (clusterSet (jpmapExactSeq M dec enc x₀ z₀)) :=
  gorski_acs_convergence_univ hDiff hExact.isBiconvexOn_univ
    (hExact.isACSSeqOn_jpmapExactSeq x₀ z₀)
    (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
    (mem_sublevel_jpmapExactSeq hExact x₀ z₀)
    (fun p _ ↦ hasUniqueXMinOn_univ_jpmapEnergy1Prod M dec p.2)
    (fun p _ ↦ hExact.hasUniqueZMinOn_univ_jpmapEnergy1Prod p.1)

/-- **Proposition 1 (`x₀`-Only Initialization)** (`thm:convergence-exact`, `body.tex`
lines 155, 167–180) for `jpmapExactSeqInit`, matching Algorithm 1's single input `x₀`. -/
theorem convergence_exact_init {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hDiff : Differentiable ℝ (jpmapEnergy1Prod M dec))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeqInit M dec enc x₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeqInit M dec enc x₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapExactSeqInit M dec enc x₀)).Nonempty ∧
      (∀ p ∈ clusterSet (jpmapExactSeqInit M dec enc x₀),
        IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapExactSeqInit M dec enc x₀),
        IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapExactSeqInit M dec enc x₀),
        ∀ q ∈ clusterSet (jpmapExactSeqInit M dec enc x₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) ∧
      IsConnected (clusterSet (jpmapExactSeqInit M dec enc x₀)) ∧
      IsCompact (clusterSet (jpmapExactSeqInit M dec enc x₀)) := by
  rw [show jpmapExactSeqInit M dec enc x₀ = jpmapExactSeq M dec enc x₀ (zMin enc x₀) from
    funext (jpmapExactSeqInit_def M dec enc x₀)]
  exact convergence_exact hExact hcoerc hDiff x₀ (zMin enc x₀)

end Proposition1

/-! ### Proposition 2: Convergence of Algorithms 2 and 3 -/

section Proposition2

variable {n m k : ℕ}

/-- Every iterate of Algorithm 2 under Assumption 2(A) lies in the initial sublevel set
`{p | J_1(p) ≤ J_1(x₀, z₀)}` (`newdemo.tex` lines 165–166). -/
theorem mem_sublevel_jpmapApproxSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    jpmapApproxSeq M dec enc gd x₀ z₀ t ∈
      {p | jpmapEnergy1Prod M dec p ≤ jpmapEnergy1 M dec x₀ z₀} := by
  simpa only [Set.mem_ofPred_eq, jpmapApproxSeq_zero, jpmapEnergy1Prod_apply] using
    antitone_jpmapEnergy1_jpmapApproxSeq h2A x₀ z₀ (Nat.zero_le t)

/-- Every iterate of Algorithm 3 under Assumption 2(A) lies in the initial sublevel set
`{p | J_1(p) ≤ J_1(x₀, z₀)}` (`newdemo.tex` lines 165–166). -/
theorem mem_sublevel_jpmapFastSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (nMin : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    jpmapFastSeq M dec enc gd nMin x₀ z₀ t ∈
      {p | jpmapEnergy1Prod M dec p ≤ jpmapEnergy1 M dec x₀ z₀} := by
  simpa only [Set.mem_ofPred_eq, jpmapFastSeq_zero, jpmapEnergy1Prod_apply] using
    antitone_jpmapEnergy1_jpmapFastSeq h2A nMin x₀ z₀ (Nat.zero_le t)

/-- **Proposition 2 for Algorithm 2, Part 1** (`thm:convergence-approx`,
`body.tex` lines 256–260, `newdemo.tex` lines 162–166). -/
theorem convergence_approx_alg2_part1 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapApproxSeq M dec enc gd x₀ z₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapApproxSeq M dec enc gd x₀ z₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀)).Nonempty :=
  gorski_acs_part1 isClosed_univ isClosed_univ
    (continuous_jpmapEnergy1Prod M dec).continuousOn
    (h2A.isACSSeqOn_jpmapApproxSeq x₀ z₀).isEventuallyACSSeqOn
    (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
    (mem_sublevel_jpmapApproxSeq h2A x₀ z₀)

/-- **Proposition 2 for Algorithm 2, Part 2** (`thm:convergence-approx`,
`body.tex` lines 261–262, `newdemo.tex` lines 168–182). -/
theorem convergence_approx_alg2_part2 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
      IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
        ∀ q ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) := by
  obtain ⟨hoptOn, hval⟩ :=
    gorski_acs_part2 isClosed_univ isClosed_univ
      (continuous_jpmapEnergy1Prod M dec).continuousOn
      (h2A.isACSSeqOn_jpmapApproxSeq x₀ z₀).isEventuallyACSSeqOn
      (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
      (mem_sublevel_jpmapApproxSeq h2A x₀ z₀)
  exact ⟨fun p hp ↦ (isPartialOptOn_univ_iff (jpmapEnergy1Prod M dec) p).mp (hoptOn p hp), hval⟩

/-- **Proposition 2 for Algorithm 2, Part 3** (`thm:convergence-approx`,
`body.tex` lines 263–266, `newdemo.tex` lines 184–243). -/
theorem convergence_approx_alg2_part3 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (h2B : Assumption2B M dec)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hC1 : ContDiff ℝ 1 (jpmapEnergy1Prod M dec))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
      IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      Filter.Tendsto
        (fun t ↦ dist (jpmapApproxSeq M dec enc gd x₀ z₀ (t + 1))
          (jpmapApproxSeq M dec enc gd x₀ z₀ t))
        Filter.atTop (nhds 0) ∧
      IsConnected (clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀)) ∧
      IsCompact (clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀)) := by
  obtain ⟨_, _, _, _, hstat, _, hstep, hconn, hcomp⟩ :=
    acs_stationary_of_non_biconvex (hC1.differentiable one_ne_zero)
      (h2A.isACSSeqOn_jpmapApproxSeq x₀ z₀).isEventuallyACSSeqOn
      (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
      (mem_sublevel_jpmapApproxSeq h2A x₀ z₀)
      (fun p _ ↦ hasUniqueXMinOn_univ_jpmapEnergy1Prod M dec p.2)
      (fun p _ ↦ ((assumption2B_iff M dec).mp h2B) p.1)
  exact ⟨hstat, hstep, hconn, hcomp⟩

/-- **Proposition 2 for Algorithm 2 (Combined Statement)** (`thm:convergence-approx`,
`body.tex` lines 256–267, `newdemo.tex` lines 159–244). -/
theorem convergence_approx_alg2 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (h2B : Assumption2B M dec)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hC1 : ContDiff ℝ 1 (jpmapEnergy1Prod M dec))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapApproxSeq M dec enc gd x₀ z₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapApproxSeq M dec enc gd x₀ z₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀)).Nonempty ∧
      (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
        IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
        IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
        ∀ q ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) ∧
      Filter.Tendsto
        (fun t ↦ dist (jpmapApproxSeq M dec enc gd x₀ z₀ (t + 1))
          (jpmapApproxSeq M dec enc gd x₀ z₀ t))
        Filter.atTop (nhds 0) ∧
      IsConnected (clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀)) ∧
      IsCompact (clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀)) :=
  acs_stationary_of_non_biconvex (hC1.differentiable one_ne_zero)
    (h2A.isACSSeqOn_jpmapApproxSeq x₀ z₀).isEventuallyACSSeqOn
    (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
    (mem_sublevel_jpmapApproxSeq h2A x₀ z₀)
    (fun p _ ↦ hasUniqueXMinOn_univ_jpmapEnergy1Prod M dec p.2)
    (fun p _ ↦ ((assumption2B_iff M dec).mp h2B) p.1)

/-- **Proposition 2 for Algorithm 3, Part 1** (`thm:convergence-approx`,
`body.tex` lines 256–260, `newdemo.tex` lines 162–166). -/
theorem convergence_approx_alg3_part1 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (nMin : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapFastSeq M dec enc gd nMin x₀ z₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapFastSeq M dec enc gd nMin x₀ z₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀)).Nonempty :=
  gorski_acs_part1 isClosed_univ isClosed_univ
    (continuous_jpmapEnergy1Prod M dec).continuousOn
    (h2A.isEventuallyACSSeqOn_jpmapFastSeq nMin x₀ z₀)
    (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
    (mem_sublevel_jpmapFastSeq h2A nMin x₀ z₀)

/-- **Proposition 2 for Algorithm 3, Part 2** (`thm:convergence-approx`,
`body.tex` lines 261–262, `newdemo.tex` lines 168–182). -/
theorem convergence_approx_alg3_part2 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (nMin : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
      IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
        ∀ q ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) := by
  obtain ⟨hoptOn, hval⟩ :=
    gorski_acs_part2 isClosed_univ isClosed_univ
      (continuous_jpmapEnergy1Prod M dec).continuousOn
      (h2A.isEventuallyACSSeqOn_jpmapFastSeq nMin x₀ z₀)
      (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
      (mem_sublevel_jpmapFastSeq h2A nMin x₀ z₀)
  exact ⟨fun p hp ↦ (isPartialOptOn_univ_iff (jpmapEnergy1Prod M dec) p).mp (hoptOn p hp), hval⟩

/-- **Proposition 2 for Algorithm 3, Part 3** (`thm:convergence-approx`,
`body.tex` lines 263–266, `newdemo.tex` lines 184–243). -/
theorem convergence_approx_alg3_part3 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (h2B : Assumption2B M dec)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hC1 : ContDiff ℝ 1 (jpmapEnergy1Prod M dec)) (nMin : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
      IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      Filter.Tendsto
        (fun t ↦ dist (jpmapFastSeq M dec enc gd nMin x₀ z₀ (t + 1))
          (jpmapFastSeq M dec enc gd nMin x₀ z₀ t))
        Filter.atTop (nhds 0) ∧
      IsConnected (clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀)) ∧
      IsCompact (clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀)) := by
  obtain ⟨_, _, _, _, hstat, _, hstep, hconn, hcomp⟩ :=
    acs_stationary_of_non_biconvex (hC1.differentiable one_ne_zero)
      (h2A.isEventuallyACSSeqOn_jpmapFastSeq nMin x₀ z₀)
      (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
      (mem_sublevel_jpmapFastSeq h2A nMin x₀ z₀)
      (fun p _ ↦ hasUniqueXMinOn_univ_jpmapEnergy1Prod M dec p.2)
      (fun p _ ↦ ((assumption2B_iff M dec).mp h2B) p.1)
  exact ⟨hstat, hstep, hconn, hcomp⟩

/-- **Proposition 2 for Algorithm 3 (Combined Statement)** (`thm:convergence-approx`,
`body.tex` lines 256–267, `newdemo.tex` lines 159–244). -/
theorem convergence_approx_alg3 {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (h2B : Assumption2B M dec)
    (hcoerc : Filter.Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2)
      (Filter.cocompact _) Filter.atTop)
    (hC1 : ContDiff ℝ 1 (jpmapEnergy1Prod M dec)) (nMin : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapFastSeq M dec enc gd nMin x₀ z₀ t)) ∧
      (∃ v : ℝ, Filter.Tendsto
        (fun t ↦ jpmapEnergy1Prod M dec (jpmapFastSeq M dec enc gd nMin x₀ z₀ t))
        Filter.atTop (nhds v)) ∧
      (clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀)).Nonempty ∧
      (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
        IsPartialOpt (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
        IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
        ∀ q ∈ clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀),
          jpmapEnergy1Prod M dec p = jpmapEnergy1Prod M dec q) ∧
      Filter.Tendsto
        (fun t ↦ dist (jpmapFastSeq M dec enc gd nMin x₀ z₀ (t + 1))
          (jpmapFastSeq M dec enc gd nMin x₀ z₀ t))
        Filter.atTop (nhds 0) ∧
      IsConnected (clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀)) ∧
      IsCompact (clusterSet (jpmapFastSeq M dec enc gd nMin x₀ z₀)) :=
  acs_stationary_of_non_biconvex (hC1.differentiable one_ne_zero)
    (h2A.isEventuallyACSSeqOn_jpmapFastSeq nMin x₀ z₀)
    (isCompact_sublevel_jpmapEnergy1Prod M dec hcoerc (jpmapEnergy1 M dec x₀ z₀))
    (mem_sublevel_jpmapFastSeq h2A nMin x₀ z₀)
    (fun p _ ↦ hasUniqueXMinOn_univ_jpmapEnergy1Prod M dec p.2)
    (fun p _ ↦ ((assumption2B_iff M dec).mp h2B) p.1)

end Proposition2

end Papers.arxiv_1911_06379
