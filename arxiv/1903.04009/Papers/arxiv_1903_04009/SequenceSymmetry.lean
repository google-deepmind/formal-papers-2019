module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Wallis, "Subrearrangement-invariant
   function spaces", arXiv:1903.04009v2, https://arxiv.org/abs/1903.04009v2. Original paper
   copyright (c) 2019-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_04009.GarlingSeqNonSymm
public import Papers.arxiv_1903_04009.SequenceUniformBounds

import Papers.arxiv_1903_04009.MOClassification
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Symmetry and Subsymmetry via Function Norms on $(\mathbb{N}, \mathrm{count})$

Formalization of Propositions 2.7 and 2.8 and the Section 3 `g(w, p)` symmetry/subsymmetry
corollaries in Ben Wallis, *"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`),
proved under standard Lean axioms:

- **Rearrangement-invariance vs. symmetry**: `isRearrangementInvariant_seqFunctionNorm_iff` and
  `isEssentiallyRearrangementInvariantNorm_seqFunctionNorm_iff`.
- **Subrearrangement-invariance vs. subsymmetry**: `isSubrearrangementInvariant_seqFunctionNorm_iff`
  and `isEssentiallySubrearrangementInvariantNorm_seqFunctionNorm_iff`.
- **Garling sequence spaces `g(w, p)`**: `isOneUnconditional_garlingSeqBasis`,
  `isOneSubsymmetric_garlingSeqBasis`, `isSubsymmetricSeq_garlingSeqBasis`,
  `seqFunctionNorm_garlingSeqBasis`, `not_isOneSymmetric_garlingSeqBasis`, and
  `not_isRearrangementInvariant_garlingSeqFunctionNorm`.

## Source correspondence

- `Proposition 2.7`: `isRearrangementInvariant_seqFunctionNorm_iff` and
  `isEssentiallyRearrangementInvariantNorm_seqFunctionNorm_iff`.
- `Proposition 2.8`: `isSubrearrangementInvariant_seqFunctionNorm_iff` and
  `isEssentiallySubrearrangementInvariantNorm_seqFunctionNorm_iff` (using the double supremum over
  pairs of strictly increasing subsequences `(φ, ψ)` so that the renorming is subrearrangement-
  invariant as a function norm on `(ℕ, count)`).
- Section 3: `isOneUnconditional_garlingSeqBasis`,
  `isOneSubsymmetric_garlingSeqBasis`, `isSubsymmetricSeq_garlingSeqBasis`,
  `seqFunctionNorm_garlingSeqBasis`, `not_isOneSymmetric_garlingSeqBasis`, and
  `not_isRearrangementInvariant_garlingSeqFunctionNorm`.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Rearrangement-Invariance and Symmetry -/

section SymmetryCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma basis_ortho_eq_same (b : UnconditionalSchauderBasis ℕ ℝ X) (i : ℕ) :
    b.coord i (b i) = 1 := by
  simp [b.ortho]

omit [CompleteSpace X] in
private lemma basis_ortho_eq_of_ne (b : UnconditionalSchauderBasis ℕ ℝ X) {i j : ℕ}
    (h : i ≠ j) : b.coord i (b j) = 0 := by
  simp [b.ortho, h.symm]

private lemma equimeasurable_nnreal_of_enorm {f g : ℕ → ℝ≥0∞}
    (heq : Equimeasurable f Measure.count g Measure.count)
    (hf_top : ∀ i, f i ≠ ⊤) (hg_top : ∀ i, g i ≠ ⊤) (s : ℝ≥0) :
    Measure.count {n : ℕ | s < (f n).toNNReal} = Measure.count {n : ℕ | s < (g n).toNNReal} := by
  have h1 : {n : ℕ | s < (f n).toNNReal} = {n : ℕ | (s : ℝ≥0∞) < f n} := by
    ext n; simp only [Set.mem_ofPred_eq]
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (hf_top n)]
  have h2 : {n : ℕ | s < (g n).toNNReal} = {n : ℕ | (s : ℝ≥0∞) < g n} := by
    ext n; simp only [Set.mem_ofPred_eq]
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (hg_top n)]
  rw [h1, h2]
  exact equimeasurable_iff.1 heq (s : ℝ≥0∞)

private lemma seqFunctionNorm_eq_of_equimeasurable_of_lt_top
    {b : UnconditionalSchauderBasis ℕ ℝ X} {hb : IsOneUnconditional b}
    (hb_sym : IsOneSymmetric b) {f g : ℕ → ℝ≥0∞}
    (heq : Equimeasurable f Measure.count g Measure.count)
    (hfin : seqFunctionNorm b hb f < ⊤) :
    seqFunctionNorm b hb f = seqFunctionNorm b hb g := by
  classical
  have hsemi : b.IsSeminormalized := isSeminormalized_of_isSymmetric hb_sym.isSymmetric
  obtain ⟨hf_top, hf_sum⟩ := (seqFunctionNorm_lt_top_iff hb).1 hfin
  have hf_tend : Tendsto (fun i ↦ (f i).toNNReal) atTop (𝓝 0) :=
    tendsto_zero_of_seqFunctionNorm_lt_top hsemi hfin
  obtain ⟨N₀, hN₀⟩ :=
    (hf_tend.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1))).exists_forall_of_atTop
  let K : ℝ≥0 := (Finset.range N₀).sup (fun i ↦ (f i).toNNReal) + 1
  have hf_le_K : ∀ i, f i ≤ (K : ℝ≥0∞) := fun i ↦ by
    rw [← ENNReal.coe_toNNReal (hf_top i), ENNReal.coe_le_coe]
    by_cases hi : i < N₀
    · exact (Finset.le_sup (f := fun j ↦ (f j).toNNReal) (Finset.mem_range.2 hi)).trans
        (le_self_add : _ ≤ K)
    · exact (hN₀ i (not_lt.1 hi)).le.trans (le_add_self : _ ≤ K)
  have hg_le_K : ∀ i, g i ≤ (K : ℝ≥0∞) := by
    have h_emp : {i : ℕ | (K : ℝ≥0∞) < f i} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hf_le_K i
    have h_cnt : Measure.count {i : ℕ | (K : ℝ≥0∞) < g i} = 0 := by
      rw [← equimeasurable_iff.1 heq (K : ℝ≥0∞), h_emp, measure_empty]
    rw [Measure.count_eq_zero_iff] at h_cnt
    intro i
    by_contra hlt
    have hmem : i ∈ {j : ℕ | (K : ℝ≥0∞) < g j} := not_le.1 hlt
    rw [h_cnt] at hmem
    exact hmem
  have hg_top : ∀ i, g i ≠ ⊤ := fun i htop ↦ by
    have hle := hg_le_K i
    rw [htop, top_le_iff] at hle
    exact ENNReal.coe_ne_top hle
  have hg_tend : Tendsto (fun i ↦ (g i).toNNReal) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ ha ↦ absurd ha (not_lt_of_ge bot_le), fun ε hε ↦ ?_⟩
    let s : ℝ≥0 := ε / 2
    have hs : 0 < s := half_pos hε
    obtain ⟨N₁, hN₁⟩ := (hf_tend.eventually (gt_mem_nhds hs)).exists_forall_of_atTop
    have hf_sub : {i : ℕ | (s : ℝ≥0∞) < f i} ⊆ (Finset.range N₁ : Set ℕ) := fun i hi ↦ by
      rw [Set.mem_ofPred_eq, ← ENNReal.coe_toNNReal (hf_top i), ENNReal.coe_lt_coe] at hi
      by_contra hnot
      exact absurd (hi.trans (hN₁ i (not_lt.1 (Finset.mem_range.not.1 hnot)))) (lt_irrefl s)
    have hf_fin : {i : ℕ | (s : ℝ≥0∞) < f i}.Finite := (Finset.finite_toSet _).subset hf_sub
    have hg_ne_top : Measure.count {i : ℕ | (s : ℝ≥0∞) < g i} ≠ ⊤ := by
      rw [← equimeasurable_iff.1 heq (s : ℝ≥0∞)]
      intro htop
      exact hf_fin.not_infinite ((Measure.count_apply_eq_top).1 htop)
    have hg_fin : {i : ℕ | (s : ℝ≥0∞) < g i}.Finite := by
      by_contra hinf
      exact hg_ne_top ((Measure.count_apply_eq_top).2 hinf)
    let M : ℕ := hg_fin.toFinset.sup id + 1
    refine eventually_atTop.2 ⟨M, fun i hi ↦ ?_⟩
    have hnot : i ∉ {j : ℕ | (s : ℝ≥0∞) < g j} := fun hmem ↦ by
      have hle : i ≤ hg_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hg_fin.mem_toFinset.2 hmem)
      omega
    rw [Set.mem_ofPred_eq, not_lt, ← ENNReal.coe_toNNReal (hg_top i), ENNReal.coe_le_coe] at hnot
    exact hnot.trans_lt (half_lt_self hε)
  let f' : ℕ → ℝ≥0 := fun i ↦ (f i).toNNReal
  let g' : ℕ → ℝ≥0 := fun j ↦ (g j).toNNReal
  rcases exists_measureIso_supp_of_equimeasurable_tendsto_zero
      (equimeasurable_nnreal_of_enorm heq hf_top hg_top) hf_tend hg_tend with
      ⟨hf0, hg0⟩ | ⟨m, hm⟩
  · have hf_eq0 : f = 0 := funext fun i ↦ by
      have hi : (f i).toNNReal = 0 := hf0 i
      rw [← ENNReal.coe_toNNReal (hf_top i), hi, ENNReal.coe_zero]; rfl
    have hg_eq0 : g = 0 := funext fun j ↦ by
      have hj : (g j).toNNReal = 0 := hg0 j
      rw [← ENNReal.coe_toNNReal (hg_top j), hj, ENNReal.coe_zero]; rfl
    rw [hf_eq0, hg_eq0]
  · let ψ : ℕ → ℕ := fun j ↦ if hj : j ∈ Function.support g' then (m.symm ⟨j, hj⟩).1 else j
    let φ : ℕ → ℕ := fun i ↦ if hi : i ∈ Function.support f' then (m ⟨i, hi⟩).1 else i
    have h_fin : ∀ B : Finset ℕ,
        let A := (B.filter (· ∈ Function.support g')).image ψ
        (∀ i ∈ A, i ∈ Function.support f') ∧
          ‖∑ j ∈ B, (g j).toReal • b j‖ = ‖∑ i ∈ A, (f i).toReal • b i‖ := by
      intro B A
      let B_g := B.filter (· ∈ Function.support g')
      have hψ_inj : Set.InjOn ψ B_g := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 : j₁ ∈ Function.support g' := (Finset.mem_filter.1 hj₁).2
        have h2 : j₂ ∈ Function.support g' := (Finset.mem_filter.1 hj₂).2
        dsimp only [ψ] at heq
        simp only [h1, h2, ↓reduceDIte] at heq
        have hsub : m.symm ⟨j₁, h1⟩ = m.symm ⟨j₂, h2⟩ := Subtype.ext heq
        exact congrArg Subtype.val (m.symm.injective hsub)
      have hA_supp : ∀ i ∈ A, i ∈ Function.support f' := fun i hi ↦ by
        rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
        have hj' : j ∈ Function.support g' := (Finset.mem_filter.1 hj).2
        dsimp only [ψ]; simp only [hj', ↓reduceDIte]
        exact (m.symm ⟨j, hj'⟩).2
      have hval_eq : ∀ j ∈ B_g, (g j).toReal = (f (ψ j)).toReal := fun j hj ↦ by
        have hj' : j ∈ Function.support g' := (Finset.mem_filter.1 hj).2
        have hm_eq := hm (m.symm ⟨j, hj'⟩)
        have h_app : (m (m.symm ⟨j, hj'⟩)).1 = j :=
          congrArg Subtype.val (m.apply_symm_apply ⟨j, hj'⟩)
        have hg_nn : g' j = f' (ψ j) := by
          dsimp only [ψ]; simp only [hj', ↓reduceDIte]
          simpa [h_app] using hm_eq
        simpa [f', g', ENNReal.coe_toNNReal_eq_toReal] using congrArg NNReal.toReal hg_nn
      have hsum_g : ∑ j ∈ B, (g j).toReal • b j = ∑ j ∈ B_g, (f (ψ j)).toReal • b j := by
        have hB : ∑ j ∈ B, (g j).toReal • b j = ∑ j ∈ B_g, (g j).toReal • b j := by
          rw [← Finset.sum_filter_add_sum_filter_not B (· ∈ Function.support g')]
          have hz : ∑ j ∈ B.filter (· ∉ Function.support g'), (g j).toReal • b j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hj' : j ∉ Function.support g' := (Finset.mem_filter.1 hj).2
              rw [Function.mem_support, not_not] at hj'
              have hj0 : (g j).toReal = 0 := by
                simpa [g', ENNReal.coe_toNNReal_eq_toReal] using congrArg NNReal.toReal hj'
              rw [hj0, zero_smul]
          rw [hz, add_zero]
        rw [hB]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hval_eq j hj]
      obtain ⟨π, hπ, _⟩ := exists_perm_support_subset (s := B_g) hψ_inj
      have hsum_perm : ∑ j ∈ B_g, (f (ψ j)).toReal • b j =
          ∑ i ∈ A, (f i).toReal • b (π.symm i) := by
        have hA_eq : B_g.image π = A := by
          ext i; simp only [A, Finset.mem_image]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hπ j hj).symm⟩
          · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hπ j hj⟩
        rw [← hA_eq, Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [← hπ j hj, π.symm_apply_apply]
      refine ⟨hA_supp, ?_⟩
      rw [hsum_g, hsum_perm, (isOneSymmetric_iff b).1 hb_sym π.symm A (fun i ↦ (f i).toReal)]
    have hg_sum : Summable (fun j ↦ (g j).toReal • b j) := by
      refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
      obtain ⟨A₀, hA₀⟩ := summable_iff_vanishing_norm.1 hf_sum ε hε
      let B₀ : Finset ℕ := (A₀.filter (· ∈ Function.support f')).image φ
      refine ⟨B₀, fun B hB ↦ ?_⟩
      obtain ⟨hA_supp, hnorm⟩ := h_fin B
      let A := (B.filter (· ∈ Function.support g')).image ψ
      have hdisj : Disjoint A A₀ := Finset.disjoint_left.2 fun i hiA hiA₀ ↦ by
        rcases Finset.mem_image.1 hiA with ⟨j, hj, rfl⟩
        have hj' : j ∈ Function.support g' := (Finset.mem_filter.1 hj).2
        have hi_supp : ψ j ∈ Function.support f' := hA_supp (ψ j) hiA
        have hψ_eq : ψ j = (m.symm ⟨j, hj'⟩).1 := by simp only [ψ, hj', ↓reduceDIte]
        have hφ_eq : φ (ψ j) = j := by
          rw [hψ_eq] at hi_supp ⊢
          simp only [φ, hi_supp, ↓reduceDIte]
          exact congrArg Subtype.val (m.apply_symm_apply ⟨j, hj'⟩)
        have hjB₀ : j ∈ B₀ := Finset.mem_image.2 ⟨ψ j, Finset.mem_filter.2 ⟨hiA₀, hi_supp⟩, hφ_eq⟩
        exact Finset.disjoint_left.1 hB (Finset.mem_filter.1 hj).1 hjB₀
      rw [hnorm]
      exact hA₀ A hdisj
    have hnorm_eq : ‖∑' j, (g j).toReal • b j‖ = ‖∑' i, (f i).toReal • b i‖ := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have htend_f : Tendsto (fun C : Finset ℕ ↦ ∑ i ∈ C, (f i).toReal • b i) atTop
          (𝓝 (∑' i, (f i).toReal • b i)) := by
        simpa [HasSum, SummationFilter.unconditional_filter] using hf_sum.hasSum
      have htend_g : Tendsto (fun B : Finset ℕ ↦ ∑ j ∈ B, (g j).toReal • b j) atTop
          (𝓝 (∑' j, (g j).toReal • b j)) := by
        simpa [HasSum, SummationFilter.unconditional_filter] using hg_sum.hasSum
      rw [Metric.tendsto_atTop] at htend_f htend_g
      obtain ⟨A₀, hA₀⟩ := htend_f (ε / 2) (half_pos hε)
      obtain ⟨B₁, hB₁⟩ := htend_g (ε / 2) (half_pos hε)
      let B₀ : Finset ℕ := (A₀.filter (· ∈ Function.support f')).image φ
      let B : Finset ℕ := B₁ ∪ B₀
      let A := (B.filter (· ∈ Function.support g')).image ψ
      have hB_norm := (h_fin B).2
      have hA_sub : A₀.filter (· ∈ Function.support f') ⊆ A := fun i hi ↦ by
        have hiA₀ : i ∈ A₀ := (Finset.mem_filter.1 hi).1
        have hi_supp : i ∈ Function.support f' := (Finset.mem_filter.1 hi).2
        have hmi : φ i ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem φ hi)
        have hφ_eq : φ i = (m ⟨i, hi_supp⟩).1 := by simp only [φ, hi_supp, ↓reduceDIte]
        have hmi_supp : φ i ∈ Function.support g' := by
          rw [hφ_eq]; exact (m ⟨i, hi_supp⟩).2
        refine Finset.mem_image.2 ⟨φ i, Finset.mem_filter.2 ⟨hmi, hmi_supp⟩, ?_⟩
        rw [hφ_eq] at hmi_supp ⊢
        simp only [ψ, hmi_supp, ↓reduceDIte]
        exact congrArg Subtype.val (m.symm_apply_apply ⟨i, hi_supp⟩)
      have hsum_A : ∑ i ∈ A, (f i).toReal • b i = ∑ i ∈ A ∪ A₀, (f i).toReal • b i := by
        rw [Finset.sum_subset Finset.subset_union_left]
        intro i hiU hiA
        have hiA₀ : i ∈ A₀ := (Finset.mem_union.1 hiU).resolve_left hiA
        have hi_not : i ∉ Function.support f' := fun hs ↦
          hiA (hA_sub (Finset.mem_filter.2 ⟨hiA₀, hs⟩))
        rw [Function.mem_support, not_not] at hi_not
        have hi0 : (f i).toReal = 0 := by
          simpa [f', ENNReal.coe_toNNReal_eq_toReal] using congrArg NNReal.toReal hi_not
        rw [hi0, zero_smul]
      have hdist_f : dist ‖∑ i ∈ A, (f i).toReal • b i‖ ‖∑' i, (f i).toReal • b i‖ < ε / 2 := by
        rw [hsum_A]
        exact (abs_norm_sub_norm_le _ _).trans_lt (by
          simpa [dist_eq_norm] using hA₀ (A ∪ A₀) Finset.subset_union_right)
      have hdist_g : dist ‖∑ j ∈ B, (g j).toReal • b j‖ ‖∑' j, (g j).toReal • b j‖ < ε / 2 :=
        (abs_norm_sub_norm_le _ _).trans_lt (by
          simpa [dist_eq_norm] using hB₁ B Finset.subset_union_left)
      change dist ‖∑' j, (g j).toReal • b j‖ ‖∑' i, (f i).toReal • b i‖ ≤ ε
      have h_tr : dist ‖∑' j, (g j).toReal • b j‖ ‖∑' i, (f i).toReal • b i‖ ≤
          dist ‖∑ j ∈ B, (g j).toReal • b j‖ ‖∑' j, (g j).toReal • b j‖ +
            dist ‖∑ i ∈ A, (f i).toReal • b i‖ ‖∑' i, (f i).toReal • b i‖ := by
        calc dist ‖∑' j, (g j).toReal • b j‖ ‖∑' i, (f i).toReal • b i‖
            ≤ dist ‖∑' j, (g j).toReal • b j‖ ‖∑ j ∈ B, (g j).toReal • b j‖ +
                dist ‖∑ j ∈ B, (g j).toReal • b j‖ ‖∑' i, (f i).toReal • b i‖ :=
              dist_triangle _ _ _
          _ = dist ‖∑ j ∈ B, (g j).toReal • b j‖ ‖∑' j, (g j).toReal • b j‖ +
                dist ‖∑ i ∈ A, (f i).toReal • b i‖ ‖∑' i, (f i).toReal • b i‖ := by
              rw [dist_comm ‖∑' j, (g j).toReal • b j‖, hB_norm]
      linarith
    rw [seqFunctionNorm_apply_of_summable hb hf_top hf_sum,
      seqFunctionNorm_apply_of_summable hb hg_top hg_sum, hnorm_eq.symm]

/-- A `1`-unconditional basis `b` for a real Banach space `X` is `1`-symmetric if and only if
`seqFunctionNorm b hb` is rearrangement-invariant (`Proposition 2.7`, part 1). -/
theorem isRearrangementInvariant_seqFunctionNorm_iff
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hb : IsOneUnconditional b) :
    IsOneSymmetric b ↔ (seqFunctionNorm b hb).IsRearrangementInvariant := by
  constructor
  · intro hb_sym
    rw [FunctionNorm.isRearrangementInvariant_iff]
    intro f g _ _ heq
    by_cases hfin : seqFunctionNorm b hb f < ⊤
    · exact seqFunctionNorm_eq_of_equimeasurable_of_lt_top hb_sym heq hfin
    · have hf_top : seqFunctionNorm b hb f = ⊤ := eq_top_iff.2 (not_lt.1 hfin)
      have hg_top : seqFunctionNorm b hb g = ⊤ := by
        by_contra hne
        have hgin' : seqFunctionNorm b hb g < ⊤ := lt_top_iff_ne_top.2 hne
        have heq_bg := seqFunctionNorm_eq_of_equimeasurable_of_lt_top hb_sym heq.symm hgin'
        exact not_lt_of_ge (hf_top ▸ heq_bg.ge) hgin'
      rw [hf_top, hg_top]
  · intro hri
    rw [isOneSymmetric_iff]
    intro π A a
    let f : ℕ → ℝ := fun i ↦ if i ∈ A then a i else 0
    let g : ℕ → ℝ := fun j ↦ f (π.symm j)
    have hf_sum : Summable fun i ↦ f i • b i :=
      summable_of_ne_finset_zero (s := A) fun i hi ↦ by simp [f, hi]
    have hg_sum : Summable fun j ↦ g j • b j :=
      summable_of_ne_finset_zero (s := A.image π) fun j hj ↦ by
        have hj' : π.symm j ∉ A := fun h ↦
          hj (Finset.mem_image.2 ⟨π.symm j, h, π.apply_symm_apply j⟩)
        simp [g, f, hj']
    have htsum_f : ∑' i, f i • b i = ∑ i ∈ A, a i • b i := by
      rw [tsum_eq_sum (s := A) (fun i hi ↦ by simp [f, hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [f, hi]
    have htsum_g : ∑' j, g j • b j = ∑ i ∈ A, a i • b (π i) := by
      rw [tsum_eq_sum (s := A.image π) (fun j hj ↦ by
        have hj' : π.symm j ∉ A := fun h ↦
          hj (Finset.mem_image.2 ⟨π.symm j, h, π.apply_symm_apply j⟩)
        simp [g, f, hj'])]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [g, f, hi]
    have hg_comp : (fun j ↦ ‖g j‖ₑ) =
        (fun i ↦ ‖f i‖ₑ) ∘ (permMeasureIsoCount π.symm).toEquiv := funext fun j ↦ by
      simp [g, MeasureIso.coe_toEquiv, permMeasureIsoCount_apply]
    have heq : Equimeasurable (fun j ↦ ‖g j‖ₑ) Measure.count (fun i ↦ ‖f i‖ₑ) Measure.count := by
      rw [hg_comp]
      exact (mpt_equimeasurable (permMeasureIsoCount π.symm).measurePreserving_toFun
        Measurable.of_discrete.eNorm).2
    have hnorm := (FunctionNorm.isRearrangementInvariant_iff _).1 hri
      Measurable.of_discrete Measurable.of_discrete heq
    rw [seqFunctionNorm_apply_enorm_of_summable hb hg_sum,
      seqFunctionNorm_apply_enorm_of_summable hb hf_sum, htsum_g, htsum_f] at hnorm
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 hnorm

/-- A `1`-unconditional basis `b` for a real Banach space `X` is symmetric if and only if
`seqFunctionNorm b hb` is essentially rearrangement-invariant (`Proposition 2.7`, part 2). -/
theorem isEssentiallyRearrangementInvariantNorm_seqFunctionNorm_iff
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hb : IsOneUnconditional b) :
    b.IsSymmetric ↔ IsEssentiallyRearrangementInvariantNorm (seqFunctionNorm b hb) := by
  classical
  rw [isEssentiallyRearrangementInvariantNorm_iff]
  constructor
  · intro hb_sym
    obtain ⟨K, hK1, hK⟩ := exists_uniform_symmetric_bounds hb hb_sym
    have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    have h_summ : ∀ (f : FunctionSpace (seqFunctionNorm b hb)) (π : Equiv.Perm ℕ),
        Summable fun i ↦ f.val i • b (π i) := fun f π ↦ by
      refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
      obtain ⟨A₀, hA₀⟩ := summable_iff_vanishing_norm.1 (summable_of_mem_seqFunctionSpace f)
        (ε / K) (div_pos hε hK0)
      refine ⟨A₀, fun B hB ↦ ?_⟩
      calc ‖∑ i ∈ B, f.val i • b (π i)‖
          ≤ K * ‖∑ i ∈ B, f.val i • b i‖ := (hK π B (fun i ↦ f.val i)).2
        _ < K * (ε / K) := mul_lt_mul_of_pos_left (hA₀ B hB) hK0
        _ = ε := mul_div_cancel₀ ε hK0.ne'
    have h_tsum_bd : ∀ (f : FunctionSpace (seqFunctionNorm b hb)) (π : Equiv.Perm ℕ),
        ‖f‖ ≤ K * ‖∑' i, f.val i • b (π i)‖ ∧ ‖∑' i, f.val i • b (π i)‖ ≤ K * ‖f‖ :=
      fun f π ↦ by
        have htend_f : Tendsto (fun B : Finset ℕ ↦ ‖∑ i ∈ B, f.val i • b i‖) atTop (𝓝 ‖f‖) := by
          rw [norm_seqFunctionSpace f]
          simpa [HasSum, SummationFilter.unconditional_filter] using
            (summable_of_mem_seqFunctionSpace f).hasSum.norm
        have htend_π : Tendsto (fun B : Finset ℕ ↦ ‖∑ i ∈ B, f.val i • b (π i)‖) atTop
            (𝓝 ‖∑' i, f.val i • b (π i)‖) := by
          simpa [HasSum, SummationFilter.unconditional_filter] using (h_summ f π).hasSum.norm
        exact ⟨le_of_tendsto_of_tendsto htend_f (htend_π.const_mul K)
            (Eventually.of_forall fun B ↦ (hK π B (fun i ↦ f.val i)).1),
          le_of_tendsto_of_tendsto htend_π (htend_f.const_mul K)
            (Eventually.of_forall fun B ↦ (hK π B (fun i ↦ f.val i)).2)⟩
    let N : FunctionSpace (seqFunctionNorm b hb) → ℝ :=
      fun f ↦ ⨆ π : Equiv.Perm ℕ, ‖∑' i, f.val i • b (π i)‖
    have hN_bdd : ∀ f : FunctionSpace (seqFunctionNorm b hb),
        BddAbove (Set.range fun π : Equiv.Perm ℕ ↦ ‖∑' i, f.val i • b (π i)‖) :=
      fun f ↦ ⟨K * ‖f‖, by rintro _ ⟨π, rfl⟩; exact (h_tsum_bd f π).2⟩
    refine ⟨N, (isEquivBanachNorm_iff _ _).2 ⟨?_, ?_, ?_, 1, zero_lt_one, K, hK0, ?_⟩,
      (isRearrangementInvariantNorm_iff _).2 ?_⟩
    · intro f
      exact (norm_nonneg _).trans (le_ciSup (hN_bdd f) 1)
    · intro f g
      refine ciSup_le fun π ↦ ?_
      have h_eq : (fun i ↦ (f + g).val i • b (π i)) =
          fun i ↦ f.val i • b (π i) + g.val i • b (π i) := by
        ext i
        have h := Measure.ae_count_iff.1 (AEEqFun.coeFn_add f.val g.val) i
        rw [FunctionSpace.val_add, h, Pi.add_apply, add_smul]
      rw [h_eq, (h_summ f π).tsum_add (h_summ g π)]
      exact (norm_add_le _ _).trans
        (add_le_add (le_ciSup (hN_bdd f) π) (le_ciSup (hN_bdd g) π))
    · intro c f
      have h_eq : ∀ π : Equiv.Perm ℕ,
          ‖∑' i, (c • f).val i • b (π i)‖ = |c| * ‖∑' i, f.val i • b (π i)‖ := fun π ↦ by
        have hpt : (fun i ↦ (c • f).val i • b (π i)) = fun i ↦ c • (f.val i • b (π i)) := by
          ext i
          have h := Measure.ae_count_iff.1 (AEEqFun.coeFn_smul c f.val) i
          rw [FunctionSpace.val_smul, h, Pi.smul_apply, smul_eq_mul, smul_smul]
        rw [hpt, ((h_summ f π).hasSum.const_smul c).tsum_eq, norm_smul, Real.norm_eq_abs]
      simp_rw [N, h_eq]
      exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
    · intro f
      refine ⟨?_, ciSup_le fun π ↦ (h_tsum_bd f π).2⟩
      rw [one_mul, norm_seqFunctionSpace f]
      exact le_ciSup (hN_bdd f) (1 : Equiv.Perm ℕ)
    · have hsemi := isSeminormalized_of_isSymmetric hb_sym
      have h_le : ∀ f g : FunctionSpace (seqFunctionNorm b hb),
          EquimeasurableENorm (f.val : ℕ → ℝ) Measure.count (g.val : ℕ → ℝ) Measure.count →
            N g ≤ N f := by
        intro f g heq
        let f' : ℕ → ℝ≥0 := fun i ↦ ‖f.val i‖₊
        let g' : ℕ → ℝ≥0 := fun j ↦ ‖g.val j‖₊
        have h_eq_nn : ∀ s : ℝ≥0,
            Measure.count {n : ℕ | s < f' n} = Measure.count {n : ℕ | s < g' n} := fun s ↦ by
          have h1 : {n : ℕ | s < f' n} = {n : ℕ | (s : ℝ≥0∞) < ‖f.val n‖ₑ} := by
            ext n; simp only [f', Set.mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
          have h2 : {n : ℕ | s < g' n} = {n : ℕ | (s : ℝ≥0∞) < ‖g.val n‖ₑ} := by
            ext n; simp only [g', Set.mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
          rw [h1, h2]
          exact equimeasurable_iff.1 heq.equimeasurable_enorm (s : ℝ≥0∞)
        rcases exists_measureIso_supp_of_equimeasurable_tendsto_zero h_eq_nn
            (tendsto_zero_of_mem_seqFunctionSpace hsemi f)
            (tendsto_zero_of_mem_seqFunctionSpace hsemi g) with ⟨_, hg0⟩ | ⟨m, hm⟩
        · refine ciSup_le fun π ↦ ?_
          have hg_zero : ∀ j, g.val j • b (π j) = 0 := fun j ↦ by
            have hj : ‖g.val j‖₊ = 0 := hg0 j
            rw [nnNorm_eq_zero] at hj
            rw [hj, zero_smul]
          simp_rw [hg_zero]
          rw [tsum_zero, norm_zero]
          exact (norm_nonneg _).trans (le_ciSup (hN_bdd f) 1)
        · refine ciSup_le fun π ↦ ?_
          have htend : Tendsto (fun B : Finset ℕ ↦ ‖∑ j ∈ B, g.val j • b (π j)‖) atTop
              (𝓝 ‖∑' j, g.val j • b (π j)‖) := by
            simpa [HasSum, SummationFilter.unconditional_filter] using (h_summ g π).hasSum.norm
          refine le_of_tendsto htend (Eventually.of_forall fun B ↦ ?_)
          let B_g := B.filter (· ∈ Function.support g')
          let ψ : ℕ → ℕ := fun j ↦ if hj : j ∈ Function.support g' then (m.symm ⟨j, hj⟩).1 else j
          let A := B_g.image ψ
          let φ : ℕ → ℕ := fun i ↦ if hi : i ∈ Function.support f' then π (m ⟨i, hi⟩).1 else i
          have hsum_B : ∑ j ∈ B, g.val j • b (π j) = ∑ j ∈ B_g, g.val j • b (π j) := by
            rw [← Finset.sum_filter_add_sum_filter_not B (· ∈ Function.support g')]
            have hz : ∑ j ∈ B.filter (· ∉ Function.support g'), g.val j • b (π j) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hj' : j ∉ Function.support g' := (Finset.mem_filter.1 hj).2
                rw [Function.mem_support, not_not] at hj'
                have hj0 : g.val j = 0 := nnNorm_eq_zero.1 hj'
                rw [hj0, zero_smul]
            rw [hz, add_zero]
          have h_abs_B : ‖∑ j ∈ B_g, g.val j • b (π j)‖ = ‖∑ j ∈ B_g, |g.val j| • b (π j)‖ := by
            have h1 : ∀ u : ℕ → ℝ,
                ∑ j ∈ B_g, u j • b (π j) = ∑ j ∈ B_g, u j • (b.reindex π.symm) j := fun u ↦
              Finset.sum_congr rfl fun j _ ↦ by
                simp [UnconditionalSchauderBasis.coe_reindex]
            rw [h1 (fun j ↦ g.val j), h1 (fun j ↦ |g.val j|),
              (hb.reindex π.symm).norm_sum_abs B_g (fun j ↦ g.val j)]
          have hφ_inj : Set.InjOn φ A := fun i₁ hi₁ i₂ hi₂ heq_φ ↦ by
            have hsupp : ∀ i ∈ A, i ∈ Function.support f' := fun i hi ↦ by
              rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
              have hj' : j ∈ Function.support g' := (Finset.mem_filter.1 hj).2
              dsimp only [ψ]; simp only [hj', ↓reduceDIte]
              exact (m.symm ⟨j, hj'⟩).2
            have h1 := hsupp i₁ hi₁
            have h2 := hsupp i₂ hi₂
            dsimp only [φ] at heq_φ
            simp only [h1, h2, ↓reduceDIte] at heq_φ
            exact congrArg Subtype.val (m.injective (Subtype.ext (π.injective heq_φ)))
          obtain ⟨σ, hσ, _⟩ := exists_perm_support_subset (s := A) hφ_inj
          have hψ_inj : Set.InjOn ψ B_g := fun j₁ hj₁ j₂ hj₂ heq_ψ ↦ by
            have h1 : j₁ ∈ Function.support g' := (Finset.mem_filter.1 hj₁).2
            have h2 : j₂ ∈ Function.support g' := (Finset.mem_filter.1 hj₂).2
            dsimp only [ψ] at heq_ψ; simp only [h1, h2, ↓reduceDIte] at heq_ψ
            exact congrArg Subtype.val (m.symm.injective (Subtype.ext heq_ψ))
          have h_sum_A : ∑ j ∈ B_g, |g.val j| • b (π j) = ∑ i ∈ A, |f.val i| • b (σ i) := by
            rw [Finset.sum_image hψ_inj]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' : j ∈ Function.support g' := (Finset.mem_filter.1 hj).2
            have hψ_eq : ψ j = (m.symm ⟨j, hj'⟩).1 := by simp only [ψ, hj', ↓reduceDIte]
            have hψ_supp : ψ j ∈ Function.support f' := by
              rw [hψ_eq]; exact (m.symm ⟨j, hj'⟩).2
            have hm_eq := hm (m.symm ⟨j, hj'⟩)
            have h_app : (m (m.symm ⟨j, hj'⟩)).1 = j :=
              congrArg Subtype.val (m.apply_symm_apply ⟨j, hj'⟩)
            have h_abs_eq : |g.val j| = |f.val (ψ j)| := by
              have hnn : g' j = f' (ψ j) := by
                rw [hψ_eq]
                simpa [h_app] using hm_eq
              simpa [f', g', Real.norm_eq_abs] using congrArg NNReal.toReal hnn
            have hσ_eq : σ (ψ j) = π j := by
              rw [hσ (ψ j) (Finset.mem_image_of_mem ψ hj)]
              dsimp only [φ]
              simp only [hψ_supp, ↓reduceDIte]
              have h_sub : (⟨ψ j, hψ_supp⟩ : Function.support f') = m.symm ⟨j, hj'⟩ :=
                Subtype.ext hψ_eq
              rw [h_sub, h_app]
            rw [h_abs_eq, hσ_eq]
          have hσ_le : ‖∑ i ∈ A, |f.val i| • b (σ i)‖ ≤ ‖∑' i, f.val i • b (σ i)‖ := by
            have h_re : ∑ i ∈ A, |f.val i| • b (σ i) =
                ∑ i ∈ A, |f.val i| • (b.reindex σ.symm) i :=
              Finset.sum_congr rfl fun i _ ↦ by simp [UnconditionalSchauderBasis.coe_reindex]
            have h_tsum_re : ∑' i, f.val i • b (σ i) =
                ∑' i, f.val i • (b.reindex σ.symm) i := by
              congr 1; ext i; simp [UnconditionalSchauderBasis.coe_reindex]
            have h_has : HasSum (fun i ↦ f.val i • (b.reindex σ.symm) i)
                (∑' i, f.val i • (b.reindex σ.symm) i) := by
              have hs : Summable fun i ↦ f.val i • (b.reindex σ.symm) i := by
                simpa [UnconditionalSchauderBasis.coe_reindex] using h_summ f σ
              exact hs.hasSum
            rw [h_re, h_tsum_re]
            exact (hb.reindex σ.symm).norm_sum_le_norm_tsum h_has A fun i _ ↦ by rw [abs_abs]
          rw [hsum_B, h_abs_B, h_sum_A]
          exact hσ_le.trans (le_ciSup (hN_bdd f) σ)
      exact fun f g heq ↦ le_antisymm (h_le g f heq.symm) (h_le f g heq)
  · rintro ⟨N, hN_eqv, hN_ri⟩
    obtain ⟨_, _, _, c, hc, C, hC, hN_bnds⟩ := (isEquivBanachNorm_iff _ _).1 hN_eqv
    rw [UnconditionalSchauderBasis.isSymmetric_def]
    intro π
    rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
    refine ⟨c / C, div_pos hc hC, C / c, div_pos hC hc, fun A a ↦ ?_⟩
    let u : ℕ → ℝ := fun i ↦ if i ∈ A then a i else 0
    let x := ∑ i ∈ A, a i • b i
    let y := ∑ i ∈ A, a i • (b.reindex π) i
    let f := (seqFunctionSpaceEquiv b hb).symm x
    let g := (seqFunctionSpaceEquiv b hb).symm y
    have hf_val : ∀ i : ℕ, f.val i = u i := fun i ↦ by
      rw [seqFunctionSpaceEquiv_symm_val]
      simp only [x, map_sum, map_smul, smul_eq_mul]
      by_cases hi : i ∈ A
      · simp only [u, hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [basis_ortho_eq_same, mul_one]
        · intro j _ hne; rw [basis_ortho_eq_of_ne b hne.symm, mul_zero]
        · intro hnot; exact absurd hi hnot
      · simp only [u, hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [basis_ortho_eq_of_ne b hne, mul_zero]
    have hg_val : ∀ j : ℕ, g.val j = u (π j) := fun j ↦ by
      rw [seqFunctionSpaceEquiv_symm_val]
      simp only [y, UnconditionalSchauderBasis.coe_reindex, Function.comp_apply, map_sum,
        map_smul, smul_eq_mul]
      by_cases hπj : π j ∈ A
      · simp only [u, hπj, ↓reduceIte]
        rw [Finset.sum_eq_single (π j)]
        · rw [π.symm_apply_apply, basis_ortho_eq_same, mul_one]
        · intro i _ hne
          have hne' : j ≠ π.symm i := fun h ↦ hne (by rw [h, π.apply_symm_apply])
          rw [basis_ortho_eq_of_ne b hne', mul_zero]
        · intro hnot; exact absurd hπj hnot
      · simp only [u, hπj, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : j ≠ π.symm i := fun h ↦ hπj (by rw [h, π.apply_symm_apply]; exact hi)
        rw [basis_ortho_eq_of_ne b hne, mul_zero]
    have hcomp : (g.val : ℕ → ℝ) = (f.val : ℕ → ℝ) ∘ (permMeasureIsoCount π).toEquiv :=
      funext fun j ↦ by
        rw [hg_val j, Function.comp_apply, hf_val]
        simp [MeasureIso.coe_toEquiv, permMeasureIsoCount_apply]
    have heq : EquimeasurableENorm (f.val : ℕ → ℝ) Measure.count (g.val : ℕ → ℝ) Measure.count := by
      rw [hcomp]
      exact ((permMeasureIsoCount π).measurePreserving_toFun.equimeasurableENorm_comp
        Measurable.of_discrete.aestronglyMeasurable).symm
    have hN_fg : N f = N g := (isRearrangementInvariantNorm_iff _).1 hN_ri f g heq
    have hnorm_f : ‖f‖ = ‖x‖ := (seqFunctionSpaceEquiv b hb).symm.norm_map x
    have hnorm_g : ‖g‖ = ‖y‖ := (seqFunctionSpaceEquiv b hb).symm.norm_map y
    refine ⟨?_, ?_⟩
    · calc (c / C) * ‖y‖
          = (c * ‖g‖) / C := by rw [hnorm_g]; ring
        _ ≤ (C * ‖f‖) / C :=
            div_le_div_of_nonneg_right ((hN_bnds g).1.trans (hN_fg.symm ▸ (hN_bnds f).2)) hC.le
        _ = ‖x‖ := by rw [hnorm_f, mul_div_cancel_left₀ _ hC.ne']
    · calc ‖x‖
          = (c * ‖f‖) / c := by rw [hnorm_f, mul_div_cancel_left₀ _ hc.ne']
        _ ≤ (C * ‖g‖) / c :=
            div_le_div_of_nonneg_right ((hN_bnds f).1.trans (hN_fg ▸ (hN_bnds g).2)) hc.le
        _ = (C / c) * ‖y‖ := by rw [hnorm_g]; ring

/-! ### Subrearrangement-Invariance and Subsymmetry -/

private lemma tsum_indicator_eq_moPrecomp
    {b : UnconditionalSchauderBasis ℕ ℝ X} {hb : IsOneUnconditional b}
    (f : FunctionSpace (seqFunctionNorm b hb)) (F : Set ℕ) (hF : MeasurableSet F)
    (m : MOIso Measure.count (Measure.count.comap Subtype.val : Measure F)) :
    Summable (fun i : ℕ ↦ f.val (m i).1 • b (m i).1) ∧
      ∑' i : ℕ, f.val (m i).1 • b (m i).1 = ∑' j : ℕ, (f.indicator hF).val j • b j := by
  have hind_val : ∀ j : ℕ, ((f.indicator hF).val : ℕ → ℝ) j = F.indicator (f.val : ℕ → ℝ) j :=
    fun j ↦ by
      rw [FunctionSpace.val_indicator]
      exact Measure.ae_count_iff.1
        (AEEqFun.coeFn_mk (F.indicator f.val) (f.val.aestronglyMeasurable.indicator hF)) j
  have hsum_ind : Summable fun j : ℕ ↦ F.indicator (f.val : ℕ → ℝ) j • b j := by
    simpa only [← hind_val] using summable_of_mem_seqFunctionSpace (f.indicator hF)
  have hsum_F : Summable fun j : F ↦ f.val j.1 • b j.1 := by
    have hs := hsum_ind.subtype (· ∈ F)
    refine hs.congr fun j ↦ ?_
    simp
  have hsum_m : Summable fun i : ℕ ↦ f.val (m i).1 • b (m i).1 :=
    (m.toEquiv.summable_iff).2 hsum_F
  have htsum_eq : ∑' i : ℕ, f.val (m i).1 • b (m i).1 =
      ∑' j : ℕ, (f.indicator hF).val j • b j := by
    have h1 : ∑' i : ℕ, f.val (m i).1 • b (m i).1 = ∑' j : F, f.val j.1 • b j.1 :=
      m.toEquiv.tsum_eq (fun j : F ↦ f.val j.1 • b j.1)
    have h2 : ∑' j : F, f.val j.1 • b j.1 =
        ∑' j : ℕ, F.indicator (f.val : ℕ → ℝ) j • b j := by
      have hsupp : Function.support (fun j : ℕ ↦ F.indicator (f.val : ℕ → ℝ) j • b j) ⊆ F := by
        intro j hj
        by_contra hjF
        simp [Set.indicator_of_notMem hjF] at hj
      have h_sub := tsum_subtype_eq_of_support_subset hsupp
      rw [← h_sub]
      congr 1; ext j
      simp
    rw [h1, h2]
    congr 1; ext j
    rw [hind_val j]
  exact ⟨hsum_m, htsum_eq⟩

/-- A `1`-unconditional basis `b` for a real Banach space `X` is `1`-subsymmetric if and only if
`seqFunctionNorm b hb` is subrearrangement-invariant (`Proposition 2.8`, part 1). -/
theorem isSubrearrangementInvariant_seqFunctionNorm_iff
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hb : IsOneUnconditional b) :
    IsOneSubsymmetric b ↔ (seqFunctionNorm b hb).IsSubrearrangementInvariant := by
  constructor
  · intro hb_sub
    rw [FunctionNorm.isSubrearrangementInvariant_iff]
    intro f F hF m
    let φ : ℕ → ℕ := fun i ↦ (m i).1
    have hφ : StrictMono φ := fun i₁ i₂ h ↦ Subtype.coe_lt_coe.2 (m.strictMono_toFun h)
    obtain ⟨hsum_m, htsum_eq⟩ := tsum_indicator_eq_moPrecomp f F hF m
    have hsum_comp : Summable fun i : ℕ ↦ f.val (φ i) • b i :=
      (hb_sub.summable_comp_strictMono_iff hφ (fun i ↦ f.val (φ i))).1 hsum_m
    have hcomp_ae : (fun i ↦ ‖f.val (φ i)‖ₑ) =ᵐ[Measure.count]
        fun i ↦ ‖moPrecomp hF m f.val i‖ₑ :=
      Measure.ae_count_iff.2 fun i ↦ by
        have h := Measure.ae_count_iff.1 (moPrecomp_eq_mk hF m f.val) i
        dsimp only
        rw [h]
    rw [(seqFunctionNorm b hb).evalAEEqFun_eq_of_ae_eq Measurable.of_discrete.eNorm hcomp_ae,
      seqFunctionNorm_evalAEEqFun,
      seqFunctionNorm_apply_enorm_of_summable hb hsum_comp,
      seqFunctionNorm_apply_enorm_of_summable hb
        (summable_of_mem_seqFunctionSpace (f.indicator hF)),
      ← hb_sub.norm_tsum_comp_strictMono hφ (fun i ↦ f.val (φ i))]
    dsimp only [φ]
    rw [htsum_eq]
  · intro hsri
    rw [isOneSubsymmetric_iff]
    intro φ hφ A a
    let F : Set ℕ := Set.range φ
    let hF : MeasurableSet F := MeasurableSet.of_discrete
    let m := strictMonoMOIsoCount hφ
    let g : FunctionSpace (seqFunctionNorm b hb) :=
      (seqFunctionSpaceEquiv b hb).symm (∑ k ∈ A, a k • b (φ k))
    have hg_val : ∀ i : ℕ, g.val i = b.coord i (∑ k ∈ A, a k • b (φ k)) := fun i ↦
      seqFunctionSpaceEquiv_symm_val b hb _ i
    have hg_at : ∀ k : ℕ, g.val (φ k) = if k ∈ A then a k else 0 := fun k ↦ by
      rw [hg_val (φ k), map_sum]
      by_cases hk : k ∈ A
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · rw [map_smul, smul_eq_mul, basis_ortho_eq_same, mul_one]
        · intro j _ hne
          rw [map_smul, smul_eq_mul, basis_ortho_eq_of_ne b (fun h ↦ hne (hφ.injective h.symm)),
            mul_zero]
        · intro hnot; exact absurd hk hnot
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : φ k ≠ φ j := fun h ↦ hk (by rw [hφ.injective h]; exact hj)
        rw [map_smul, smul_eq_mul, basis_ortho_eq_of_ne b hne, mul_zero]
    have hg_not : ∀ i ∉ F, g.val i = 0 := fun i hi ↦ by
      rw [hg_val i, map_sum, Finset.sum_eq_zero]
      intro k _
      have hne : i ≠ φ k := fun h ↦ hi ⟨k, h.symm⟩
      rw [map_smul, smul_eq_mul, basis_ortho_eq_of_ne b hne, mul_zero]
    have hg_ind : g.indicator hF = g := by
      apply FunctionSpace.ext; apply AEEqFun.ext
      refine Measure.ae_count_iff.2 fun i ↦ ?_
      rw [FunctionSpace.val_indicator]
      have h := Measure.ae_count_iff.1
        (AEEqFun.coeFn_mk (F.indicator g.val) (g.val.aestronglyMeasurable.indicator hF)) i
      rw [h]
      by_cases hi : i ∈ F
      · rw [Set.indicator_of_mem hi]
      · rw [Set.indicator_of_notMem hi, hg_not i hi]
    let u : ℕ → ℝ := fun k ↦ if k ∈ A then a k else 0
    have hu_sum : Summable fun k ↦ u k • b k :=
      summable_of_ne_finset_zero (s := A) fun k hk ↦ by simp [u, hk]
    have hu_tsum : ∑' k, u k • b k = ∑ k ∈ A, a k • b k := by
      rw [tsum_eq_sum (s := A) (fun k hk ↦ by simp [u, hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [u, hk]
    have hcomp_ae : (fun k ↦ ‖u k‖ₑ) =ᵐ[Measure.count] fun k ↦ ‖moPrecomp hF m g.val k‖ₑ :=
      Measure.ae_count_iff.2 fun k ↦ by
        have h := Measure.ae_count_iff.1 (moPrecomp_eq_mk hF m g.val) k
        dsimp only
        rw [h]
        change ‖u k‖ₑ = ‖g.val (m k : ℕ)‖ₑ
        rw [strictMonoMOIsoCount_apply hφ k, hg_at k]
    have h_sri := (FunctionNorm.isSubrearrangementInvariant_iff _).1 hsri g F hF m
    rw [(seqFunctionNorm b hb).evalAEEqFun_eq_of_ae_eq Measurable.of_discrete.eNorm hcomp_ae,
      hg_ind, seqFunctionNorm_apply_enorm_of_summable hb hu_sum, hu_tsum,
      ← FunctionSpace.ennreal_ofReal_norm g] at h_sri
    have hnorm_g : ‖g‖ = ‖∑ k ∈ A, a k • b (φ k)‖ :=
      (seqFunctionSpaceEquiv b hb).symm.norm_map _
    rw [hnorm_g] at h_sri
    exact ((ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 h_sri).symm

/-- A `1`-unconditional basis `b` for a real Banach space `X` is subsymmetric if and only if
`seqFunctionNorm b hb` is essentially subrearrangement-invariant (`Proposition 2.8`, part 2,
with repaired norm over pairs `(φ, ψ)` of strictly increasing subsequences). -/
theorem isEssentiallySubrearrangementInvariantNorm_seqFunctionNorm_iff
    (b : UnconditionalSchauderBasis ℕ ℝ X) (hb : IsOneUnconditional b) :
    NormedSpace.IsSubsymmetricSeq ℝ b ↔
      IsEssentiallySubrearrangementInvariantNorm (seqFunctionNorm b hb) := by
  classical
  rw [isEssentiallySubrearrangementInvariantNorm_iff]
  constructor
  · intro hb_sub
    obtain ⟨K, hK1, hK⟩ := exists_uniform_subsymmetry_bounds hb hb_sub
    have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK0
    have h_summ : ∀ (f : FunctionSpace (seqFunctionNorm b hb))
        (φ ψ : {u : ℕ → ℕ // StrictMono u}),
        Summable fun k ↦ f.val (φ.1 k) • b (ψ.1 k) := fun f φ ψ ↦ by
      have hf_φ : Summable fun k ↦ f.val (φ.1 k) • b (φ.1 k) :=
        (summable_of_mem_seqFunctionSpace f).comp_injective φ.2.injective
      refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
      obtain ⟨B₀, hB₀⟩ := summable_iff_vanishing_norm.1 hf_φ (ε / K ^ 2) (div_pos hε hK2)
      refine ⟨B₀, fun B hB ↦ ?_⟩
      have h1 := (hK ψ.1 ψ.2 B (fun k ↦ f.val (φ.1 k))).2
      have h2 := (hK φ.1 φ.2 B (fun k ↦ f.val (φ.1 k))).1
      have h_bd : ‖∑ k ∈ B, f.val (φ.1 k) • b (ψ.1 k)‖ ≤
          K ^ 2 * ‖∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k)‖ := by
        calc ‖∑ k ∈ B, f.val (φ.1 k) • b (ψ.1 k)‖
            ≤ K * ‖∑ k ∈ B, f.val (φ.1 k) • b k‖ := h1
          _ ≤ K * (K * ‖∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k)‖) :=
              mul_le_mul_of_nonneg_left h2 hK0.le
          _ = K ^ 2 * ‖∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k)‖ := by ring
      calc ‖∑ k ∈ B, f.val (φ.1 k) • b (ψ.1 k)‖
          ≤ K ^ 2 * ‖∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k)‖ := h_bd
        _ < K ^ 2 * (ε / K ^ 2) := mul_lt_mul_of_pos_left (hB₀ B hB) hK2
        _ = ε := mul_div_cancel₀ ε hK2.ne'
    have h_tsum_le : ∀ (f : FunctionSpace (seqFunctionNorm b hb))
        (φ ψ : {u : ℕ → ℕ // StrictMono u}),
        ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖ ≤ K ^ 2 * ‖f‖ := fun f φ ψ ↦ by
      have htend : Tendsto (fun B : Finset ℕ ↦ ‖∑ k ∈ B, f.val (φ.1 k) • b (ψ.1 k)‖) atTop
          (𝓝 ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖) := by
        simpa [HasSum, SummationFilter.unconditional_filter] using (h_summ f φ ψ).hasSum.norm
      refine le_of_tendsto htend (Eventually.of_forall fun B ↦ ?_)
      have h1 := (hK ψ.1 ψ.2 B (fun k ↦ f.val (φ.1 k))).2
      have h2 := (hK φ.1 φ.2 B (fun k ↦ f.val (φ.1 k))).1
      have h_sub : ‖∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k)‖ ≤ ‖f‖ := by
        have h_img : ∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k) =
            ∑ i ∈ B.image φ.1, f.val i • b i := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ φ.2.injective h)]
        rw [h_img, norm_seqFunctionSpace f]
        exact hb.norm_sum_le_norm_tsum (summable_of_mem_seqFunctionSpace f).hasSum _
          (fun _ _ ↦ le_rfl)
      calc ‖∑ k ∈ B, f.val (φ.1 k) • b (ψ.1 k)‖
          ≤ K * (K * ‖∑ k ∈ B, f.val (φ.1 k) • b (φ.1 k)‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hK0.le)
        _ ≤ K * (K * ‖f‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sub hK0.le) hK0.le
        _ = K ^ 2 * ‖f‖ := by ring
    let N : FunctionSpace (seqFunctionNorm b hb) → ℝ := fun f ↦
      ⨆ (φ : {u : ℕ → ℕ // StrictMono u}) (ψ : {u : ℕ → ℕ // StrictMono u}),
        ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖
    let idSM : {u : ℕ → ℕ // StrictMono u} := ⟨id, strictMono_id⟩
    have hNE : Nonempty {u : ℕ → ℕ // StrictMono u} := ⟨idSM⟩
    have h_bdd_inner : ∀ (f : FunctionSpace (seqFunctionNorm b hb))
        (φ : {u : ℕ → ℕ // StrictMono u}),
        BddAbove (Set.range fun ψ : {u : ℕ → ℕ // StrictMono u} ↦
          ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖) := fun f φ ↦
      ⟨K ^ 2 * ‖f‖, by rintro _ ⟨ψ, rfl⟩; exact h_tsum_le f φ ψ⟩
    have h_bdd_outer : ∀ f : FunctionSpace (seqFunctionNorm b hb),
        BddAbove (Set.range fun φ : {u : ℕ → ℕ // StrictMono u} ↦
          ⨆ ψ : {u : ℕ → ℕ // StrictMono u}, ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖) := fun f ↦
      ⟨K ^ 2 * ‖f‖, by rintro _ ⟨φ, rfl⟩; exact ciSup_le fun ψ ↦ h_tsum_le f φ ψ⟩
    refine ⟨N, (isEquivBanachNorm_iff _ _).2 ⟨?_, ?_, ?_, 1, zero_lt_one, K ^ 2, hK2, ?_⟩,
      (isSubrearrangementInvariantNorm_iff _).2 ?_⟩
    · intro f
      exact (norm_nonneg _).trans
        ((le_ciSup (h_bdd_inner f idSM) idSM).trans (le_ciSup (h_bdd_outer f) idSM))
    · intro f g
      refine ciSup_le fun φ ↦ ciSup_le fun ψ ↦ ?_
      have h_eq : (fun k ↦ (f + g).val (φ.1 k) • b (ψ.1 k)) =
          fun k ↦ f.val (φ.1 k) • b (ψ.1 k) + g.val (φ.1 k) • b (ψ.1 k) := by
        ext k
        have h := Measure.ae_count_iff.1 (AEEqFun.coeFn_add f.val g.val) (φ.1 k)
        rw [FunctionSpace.val_add, h, Pi.add_apply, add_smul]
      rw [h_eq, (h_summ f φ ψ).tsum_add (h_summ g φ ψ)]
      exact (norm_add_le _ _).trans (add_le_add
        ((le_ciSup (h_bdd_inner f φ) ψ).trans (le_ciSup (h_bdd_outer f) φ))
        ((le_ciSup (h_bdd_inner g φ) ψ).trans (le_ciSup (h_bdd_outer g) φ)))
    · intro c f
      have h_eq : ∀ φ ψ : {u : ℕ → ℕ // StrictMono u},
          ‖∑' k, (c • f).val (φ.1 k) • b (ψ.1 k)‖ =
            |c| * ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖ := fun φ ψ ↦ by
        have hpt : (fun k ↦ (c • f).val (φ.1 k) • b (ψ.1 k)) =
            fun k ↦ c • (f.val (φ.1 k) • b (ψ.1 k)) := by
          ext k
          have h := Measure.ae_count_iff.1 (AEEqFun.coeFn_smul c f.val) (φ.1 k)
          rw [FunctionSpace.val_smul, h, Pi.smul_apply, smul_eq_mul, smul_smul]
        rw [hpt, ((h_summ f φ ψ).hasSum.const_smul c).tsum_eq, norm_smul, Real.norm_eq_abs]
      dsimp only [N]
      simp_rw [h_eq]
      have h_in : ∀ φ : {u : ℕ → ℕ // StrictMono u},
          (⨆ ψ : {u : ℕ → ℕ // StrictMono u}, |c| * ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖) =
            |c| * ⨆ ψ : {u : ℕ → ℕ // StrictMono u}, ‖∑' k, f.val (φ.1 k) • b (ψ.1 k)‖ :=
        fun φ ↦ (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
      simp_rw [h_in]
      exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
    · intro f
      refine ⟨?_, ciSup_le fun φ ↦ ciSup_le fun ψ ↦ h_tsum_le f φ ψ⟩
      rw [one_mul, norm_seqFunctionSpace f]
      exact (le_ciSup (h_bdd_inner f idSM) idSM).trans (le_ciSup (h_bdd_outer f) idSM)
    · intro f f_comp F hF m hf_comp
      have hcomp_val : ∀ k : ℕ, f_comp.val k = f.val (m k).1 := fun k ↦ by
        rw [hf_comp]
        exact Measure.ae_count_iff.1 (moPrecomp_eq_mk hF m f.val) k
      have hind_val : ∀ k : ℕ, (f.indicator hF).val k = F.indicator (f.val : ℕ → ℝ) k := fun k ↦ by
        rw [FunctionSpace.val_indicator]
        exact Measure.ae_count_iff.1
          (AEEqFun.coeFn_mk (F.indicator f.val) (f.val.aestronglyMeasurable.indicator hF)) k
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun φ ↦ ciSup_le fun ψ ↦ ?_
        let φ' : {u : ℕ → ℕ // StrictMono u} :=
          ⟨fun k ↦ (m (φ.1 k)).1, fun i j h ↦ Subtype.coe_lt_coe.2 (m.strictMono_toFun (φ.2 h))⟩
        have h_eq : (fun k ↦ f_comp.val (φ.1 k) • b (ψ.1 k)) =
            fun k ↦ (f.indicator hF).val (φ'.1 k) • b (ψ.1 k) := funext fun k ↦ by
          rw [hcomp_val (φ.1 k), hind_val (φ'.1 k), Set.indicator_of_mem (m (φ.1 k)).2]
        rw [h_eq]
        exact (le_ciSup (h_bdd_inner (f.indicator hF) φ') ψ).trans
          (le_ciSup (h_bdd_outer (f.indicator hF)) φ')
      · refine ciSup_le fun φ ↦ ciSup_le fun ψ ↦ ?_
        let S : Set ℕ := {k : ℕ | φ.1 k ∈ F}
        by_cases hS : S.Infinite
        · have : Infinite S := hS.to_subtype
          let eS : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
          let φ' : {u : ℕ → ℕ // StrictMono u} :=
            ⟨fun j ↦ m.symm ⟨φ.1 (eS j).1, (eS j).2⟩, fun j₁ j₂ h ↦ by
              have hlt : φ.1 (eS j₁).1 < φ.1 (eS j₂).1 :=
                φ.2 (Subtype.coe_lt_coe.2 (eS.strictMono h))
              exact m.strictMono_symm (Subtype.mk_lt_mk.2 hlt)⟩
          let ψ' : {u : ℕ → ℕ // StrictMono u} :=
            ⟨fun j ↦ ψ.1 (eS j).1, fun j₁ j₂ h ↦ ψ.2 (Subtype.coe_lt_coe.2 (eS.strictMono h))⟩
          have hsupp : Function.support (fun k ↦ (f.indicator hF).val (φ.1 k) • b (ψ.1 k)) ⊆ S :=
            fun k hk ↦ by
              by_contra hkS
              have hkF : φ.1 k ∉ F := hkS
              have h0 : (f.indicator hF).val (φ.1 k) = 0 := by
                rw [hind_val (φ.1 k), Set.indicator_of_notMem hkF]
              rw [Function.mem_support, h0, zero_smul] at hk
              exact hk rfl
          have htsum_eq : ∑' k, (f.indicator hF).val (φ.1 k) • b (ψ.1 k) =
              ∑' j, f_comp.val (φ'.1 j) • b (ψ'.1 j) := by
            rw [← tsum_subtype_eq_of_support_subset hsupp, ← eS.toEquiv.tsum_eq]
            congr 1; ext j
            have hjS : (eS.toEquiv j).1 = (eS j).1 := rfl
            have hjF : φ.1 (eS j).1 ∈ F := (eS j).2
            have h_app : (m (m.symm ⟨φ.1 (eS j).1, hjF⟩)).1 = φ.1 (eS j).1 :=
              congrArg Subtype.val (m.apply_symm_apply ⟨φ.1 (eS j).1, hjF⟩)
            change (f.indicator hF).val (φ.1 (eS j).1) • b (ψ.1 (eS j).1) =
              f_comp.val (φ'.1 j) • b (ψ'.1 j)
            rw [hind_val (φ.1 (eS j).1), Set.indicator_of_mem hjF, hcomp_val (φ'.1 j)]
            change f.val (φ.1 (eS j).1) • b (ψ.1 (eS j).1) =
              f.val (m (m.symm ⟨φ.1 (eS j).1, hjF⟩)).1 • b (ψ.1 (eS j).1)
            rw [h_app]
          rw [htsum_eq]
          exact (le_ciSup (h_bdd_inner f_comp φ') ψ').trans (le_ciSup (h_bdd_outer f_comp) φ')
        · rw [Set.not_infinite] at hS
          let Fs : Finset ℕ := hS.toFinset
          let M : ℕ := Fs.card
          let eS : Fin M ≃o Fs := Fs.orderIsoOfFin rfl
          let u_max : ℕ :=
            if hM : 0 < M then (eS ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).1 + 1 else 0
          let p_max : ℕ :=
            if hM : 0 < M then
              m.symm ⟨φ.1 (eS ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).1,
                hS.mem_toFinset.1 (eS ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).2⟩ + 1
            else 0
          let u : ℕ → ℕ := fun j ↦ if hj : j < M then (eS ⟨j, hj⟩).1 else u_max + (j - M)
          have hu_mono : StrictMono u := strictMono_nat_of_lt_succ fun j ↦ by
            dsimp only [u]
            by_cases hj1 : j + 1 < M
            · have hj0 : j < M := Nat.lt_of_succ_lt hj1
              simp only [hj0, hj1, ↓reduceDIte]
              exact Subtype.coe_lt_coe.2 (eS.strictMono (Fin.mk_lt_mk.2 (Nat.lt_add_one j)))
            · by_cases hj0 : j < M
              · have hj_eq : j = M - 1 := by omega
                have hM : 0 < M := by omega
                simp only [hj0, hj1, ↓reduceDIte]
                have hidx : (⟨j, hj0⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
                  ext; exact hj_eq
                have hsub : j + 1 - M = 0 := by omega
                rw [hidx, hsub, Nat.add_zero]
                dsimp only [u_max]
                simp only [hM, ↓reduceDIte]
                exact Nat.lt_add_one _
              · simp only [hj0, hj1, ↓reduceDIte]; omega
          let p_fun : ℕ → ℕ := fun j ↦
            if hj : j < M then
              m.symm ⟨φ.1 (eS ⟨j, hj⟩).1, hS.mem_toFinset.1 (eS ⟨j, hj⟩).2⟩
            else p_max + (j - M)
          have hp_mono : StrictMono p_fun := strictMono_nat_of_lt_succ fun j ↦ by
            dsimp only [p_fun]
            by_cases hj1 : j + 1 < M
            · have hj0 : j < M := Nat.lt_of_succ_lt hj1
              simp only [hj0, hj1, ↓reduceDIte]
              have hlt : φ.1 (eS ⟨j, hj0⟩).1 < φ.1 (eS ⟨j + 1, hj1⟩).1 :=
                φ.2 (Subtype.coe_lt_coe.2 (eS.strictMono (Fin.mk_lt_mk.2 (Nat.lt_add_one j))))
              exact m.strictMono_symm (Subtype.mk_lt_mk.2 hlt)
            · by_cases hj0 : j < M
              · have hj_eq : j = M - 1 := by omega
                have hM : 0 < M := by omega
                simp only [hj0, hj1, ↓reduceDIte]
                have hsub : j + 1 - M = 0 := by omega
                rw [hsub, Nat.add_zero]
                dsimp only [p_max]
                simp only [hM, ↓reduceDIte]
                have hsub_eq :
                    m.symm ⟨φ.1 (eS ⟨j, hj0⟩).1,
                      hS.mem_toFinset.1 (eS ⟨j, hj0⟩).2⟩ =
                    m.symm ⟨φ.1 (eS ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).1,
                      hS.mem_toFinset.1 (eS ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).2⟩ :=
                  congrArg m.symm (Subtype.ext (congrArg (fun u ↦ φ.1 (eS u).1) (Fin.ext hj_eq)))
                rw [hsub_eq]
                exact Nat.lt_add_one _
              · simp only [hj0, hj1, ↓reduceDIte]; omega
          let φ' : {u : ℕ → ℕ // StrictMono u} := ⟨p_fun, hp_mono⟩
          let ψ' : {u : ℕ → ℕ // StrictMono u} := ⟨fun j ↦ ψ.1 (u j), ψ.2.comp hu_mono⟩
          have h_eq_fin : ∑' k, (f.indicator hF).val (φ.1 k) • b (ψ.1 k) =
              ∑ j ∈ Finset.range M, f_comp.val (φ'.1 j) • b (ψ'.1 j) := by
            have h0 : ∀ k ∉ Fs, (f.indicator hF).val (φ.1 k) • b (ψ.1 k) = 0 := fun k hk ↦ by
              have hkS : φ.1 k ∉ F := fun hF_mem ↦ hk (hS.mem_toFinset.2 hF_mem)
              rw [hind_val (φ.1 k), Set.indicator_of_notMem hkS, zero_smul]
            have h_fin_eq : ∑ r : Fin M, (f.indicator hF).val (φ.1 (eS r).1) • b (ψ.1 (eS r).1) =
                ∑ r : Fin M, f_comp.val (φ'.1 r.1) • b (ψ'.1 r.1) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              have hmemF : φ.1 (eS r).1 ∈ F := hS.mem_toFinset.1 (eS r).2
              have hr2 : r.1 < M := r.2
              have hφ' : φ'.1 r.1 = m.symm ⟨φ.1 (eS r).1, hmemF⟩ := by
                change p_fun r.1 = _
                simp only [p_fun, hr2, ↓reduceDIte]
              have hmφ : (m (φ'.1 r.1)).1 = φ.1 (eS r).1 := by
                rw [hφ']
                exact congrArg Subtype.val (m.apply_symm_apply ⟨φ.1 (eS r).1, hmemF⟩)
              have hψ' : ψ'.1 r.1 = ψ.1 (eS r).1 := by
                change ψ.1 (u r.1) = _
                simp only [u, hr2, ↓reduceDIte]
              rw [hind_val (φ.1 (eS r).1), Set.indicator_of_mem hmemF, hcomp_val (φ'.1 r.1),
                hmφ, hψ']
            calc ∑' k, (f.indicator hF).val (φ.1 k) • b (ψ.1 k)
                = ∑ k ∈ Fs, (f.indicator hF).val (φ.1 k) • b (ψ.1 k) := tsum_eq_sum h0
              _ = ∑ r : Fin M, (f.indicator hF).val (φ.1 (eS r).1) • b (ψ.1 (eS r).1) := by
                  rw [← Finset.sum_coe_sort Fs, ← Equiv.sum_comp eS.toEquiv]
                  rfl
              _ = ∑ r : Fin M, f_comp.val (φ'.1 r.1) • b (ψ'.1 r.1) := h_fin_eq
              _ = ∑ j ∈ Finset.range M, f_comp.val (φ'.1 j) • b (ψ'.1 j) :=
                  Fin.sum_univ_eq_sum_range (n := M)
                    (fun j ↦ f_comp.val (φ'.1 j) • b (ψ'.1 j))
          rw [h_eq_fin]
          have h_bd : ‖∑ j ∈ Finset.range M, f_comp.val (φ'.1 j) • b (ψ'.1 j)‖ ≤
              ‖∑' j, f_comp.val (φ'.1 j) • b (ψ'.1 j)‖ :=
            hb.norm_sum_comp_le_norm_tsum ψ'.2.injective (h_summ f_comp φ' ψ').hasSum
              (Finset.range M) (fun _ _ ↦ le_rfl)
          exact h_bd.trans ((le_ciSup (h_bdd_inner f_comp φ') ψ').trans
            (le_ciSup (h_bdd_outer f_comp) φ'))
  · rintro ⟨N, hN_eqv, hN_sri⟩
    obtain ⟨_, _, _, c, hc, C, hC, hN_bnds⟩ := (isEquivBanachNorm_iff _ _).1 hN_eqv
    rw [NormedSpace.isSubsymmetricSeq_iff]
    intro φ hφ
    rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
      NormedSpace.isQuasiDominatedBy_iff]
    refine ⟨⟨C / c, div_pos hC hc, fun A a ↦ ?_⟩, ⟨C / c, div_pos hC hc, fun A a ↦ ?_⟩⟩ <;>
    · let F : Set ℕ := Set.range φ
      let hF : MeasurableSet F := MeasurableSet.of_discrete
      let m := strictMonoMOIsoCount hφ
      let g : FunctionSpace (seqFunctionNorm b hb) :=
        (seqFunctionSpaceEquiv b hb).symm (∑ k ∈ A, a k • b (φ k))
      let f_comp : FunctionSpace (seqFunctionNorm b hb) :=
        (seqFunctionSpaceEquiv b hb).symm (∑ k ∈ A, a k • b k)
      have hg_val : ∀ i : ℕ, g.val i = b.coord i (∑ k ∈ A, a k • b (φ k)) := fun i ↦
        seqFunctionSpaceEquiv_symm_val b hb _ i
      have hf_val : ∀ k : ℕ, f_comp.val k = b.coord k (∑ j ∈ A, a j • b j) := fun k ↦
        seqFunctionSpaceEquiv_symm_val b hb _ k
      have hg_at : ∀ k : ℕ, g.val (φ k) = f_comp.val k := fun k ↦ by
        rw [hg_val (φ k), hf_val k, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        by_cases hj : j = k
        · subst hj; rw [basis_ortho_eq_same, basis_ortho_eq_same]
        · rw [basis_ortho_eq_of_ne b (fun h ↦ hj (hφ.injective h.symm)),
            basis_ortho_eq_of_ne b (Ne.symm hj)]
      have hg_not : ∀ i ∉ F, g.val i = 0 := fun i hi ↦ by
        rw [hg_val i, map_sum, Finset.sum_eq_zero]
        intro k _
        have hne : i ≠ φ k := fun h ↦ hi ⟨k, h.symm⟩
        rw [map_smul, smul_eq_mul, basis_ortho_eq_of_ne b hne, mul_zero]
      have hg_ind : g.indicator hF = g := by
        apply FunctionSpace.ext; apply AEEqFun.ext
        refine Measure.ae_count_iff.2 fun i ↦ ?_
        rw [FunctionSpace.val_indicator]
        have h := Measure.ae_count_iff.1
          (AEEqFun.coeFn_mk (F.indicator g.val) (g.val.aestronglyMeasurable.indicator hF)) i
        rw [h]
        by_cases hi : i ∈ F
        · rw [Set.indicator_of_mem hi]
        · rw [Set.indicator_of_notMem hi, hg_not i hi]
      have hf_comp : f_comp.val = moPrecomp hF m g.val := by
        apply AEEqFun.ext
        refine Measure.ae_count_iff.2 fun k ↦ ?_
        have h := Measure.ae_count_iff.1 (moPrecomp_eq_mk hF m g.val) k
        dsimp only at h
        rw [h, show (m k : ℕ) = φ k from strictMonoMOIsoCount_apply hφ k, hg_at k]
      have hN_eq : N f_comp = N g := by
        simpa only [hg_ind] using
          (isSubrearrangementInvariantNorm_iff _).1 hN_sri g f_comp F hF m hf_comp
      have hnorm_f : ‖f_comp‖ = ‖∑ k ∈ A, a k • b k‖ :=
        (seqFunctionSpaceEquiv b hb).symm.norm_map _
      have hnorm_g : ‖g‖ = ‖∑ k ∈ A, a k • b (φ k)‖ :=
        (seqFunctionSpaceEquiv b hb).symm.norm_map _
      simp only [Function.comp_apply]
      first
      | calc ‖∑ k ∈ A, a k • b (φ k)‖
            = (c * ‖g‖) / c := by rw [← hnorm_g, mul_div_cancel_left₀ _ hc.ne']
          _ ≤ (C * ‖f_comp‖) / c :=
              div_le_div_of_nonneg_right ((hN_bnds g).1.trans (hN_eq ▸ (hN_bnds f_comp).2)) hc.le
          _ = (C / c) * ‖∑ k ∈ A, a k • b k‖ := by rw [hnorm_f]; ring
      | calc ‖∑ k ∈ A, a k • b k‖
            = (c * ‖f_comp‖) / c := by rw [← hnorm_f, mul_div_cancel_left₀ _ hc.ne']
          _ ≤ (C * ‖g‖) / c :=
              div_le_div_of_nonneg_right ((hN_bnds f_comp).1.trans (hN_eq.symm ▸ (hN_bnds g).2))
                hc.le
          _ = (C / c) * ‖∑ k ∈ A, a k • b (φ k)‖ := by rw [hnorm_g]; ring

end SymmetryCharacterization

end Papers.arxiv_1903_04009
