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

public import Papers.arxiv_1903_04009.SequenceBases

/-!
# Uniform Permutation and Subsymmetry Constants (`[LT77]` Proposition 3.a.2)

Formalization of the uniform permutation and subsymmetry constant bounds of
Lindenstrauss–Tzafriri (`[LT77]` Proposition 3.a.2) used in the proofs of Propositions 2.7 and 2.8
of Ben Wallis, *"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under
standard Lean axioms:

- **Semi-normalization**: `isSeminormalized_of_isSymmetric` and
  `isSeminormalized_of_isSubsymmetricSeq`.
- **Uniform permutation and subsymmetry constants**: `exists_uniform_symmetric_bounds`,
  `exists_uniform_subsymmetry_bounds`, and `isSubsymmetricSeq_of_isSymmetric`.
-/

public section

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

section UniformBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_gt_of_not_bddAbove {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hunb : ¬ ∃ M, ∀ i, f i ≤ M) (N : ℕ) (R : ℝ) : ∃ k > N, R < f k := by
  push Not at hunb
  obtain ⟨k, hk⟩ := hunb (max R (∑ i ∈ Finset.range (N + 1), f i))
  have hk_gt : N < k := by
    by_contra hle
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hle))
    have hle_sum : f k ≤ ∑ i ∈ Finset.range (N + 1), f i :=
      Finset.single_le_sum (fun i _ => hf i) hmem
    exact absurd hk (not_lt.2 (hle_sum.trans (le_max_right _ _)))
  exact ⟨k, hk_gt, (le_max_left _ _).trans_lt hk⟩

private lemma exists_lt_of_not_bddBelow {f : ℕ → ℝ} (hf : ∀ i, 0 < f i)
    (hunb : ¬ ∃ δ > 0, ∀ i, δ ≤ f i) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k > N, f k < ε := by
  push Not at hunb
  let m₀ := (Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ f
  have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff _).2 fun i _ => hf i
  obtain ⟨k, hk⟩ := hunb (min ε m₀) (lt_min hε hm₀)
  have hk_gt : N < k := by
    by_contra hle
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hle))
    have hle_inf : m₀ ≤ f k := Finset.inf'_le f hmem
    exact absurd hk (not_lt.2 ((min_le_right _ _).trans hle_inf))
  exact ⟨k, hk_gt, hk.trans_le (min_le_left _ _)⟩

private def gluePerm {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) (σ : ℕ → Equiv.Perm ℕ)
    (hsupp : ∀ n k, k ∉ Finset.Ico (m n) (m (n + 1)) → σ n k = k) : Equiv.Perm ℕ :=
  have himg_mem : ∀ n k, k ∈ Finset.Ico (m n) (m (n + 1)) →
      σ n k ∈ Finset.Ico (m n) (m (n + 1)) := fun n k hk ↦ by
    by_contra hnot
    have hfix : σ n k = k := (σ n).injective (hsupp n (σ n k) hnot)
    exact hnot (hfix.symm ▸ hk)
  have hsymm_mem : ∀ n k, k ∈ Finset.Ico (m n) (m (n + 1)) →
      (σ n).symm k ∈ Finset.Ico (m n) (m (n + 1)) := fun n k hk ↦ by
    by_contra hnot
    have hfix := hsupp n ((σ n).symm k) hnot
    rw [Equiv.apply_symm_apply] at hfix
    exact hnot (hfix ▸ hk)
  { toFun := fun k ↦ σ (natBlockIdx hm0 k) k
    invFun := fun k ↦ (σ (natBlockIdx hm0 k)).symm k
    left_inv := fun k ↦ by
      dsimp only
      have hk := natBlockIdx_spec hm0 hm k
      have h1 := himg_mem (natBlockIdx hm0 k) k (Finset.mem_Ico.2 hk)
      rw [natBlockIdx_eq_of_mem hm0 hm (Finset.mem_Ico.1 h1).1 (Finset.mem_Ico.1 h1).2]
      exact (σ (natBlockIdx hm0 k)).symm_apply_apply k
    right_inv := fun k ↦ by
      dsimp only
      have hk := natBlockIdx_spec hm0 hm k
      have h1 := hsymm_mem (natBlockIdx hm0 k) k (Finset.mem_Ico.2 hk)
      rw [natBlockIdx_eq_of_mem hm0 hm (Finset.mem_Ico.1 h1).1 (Finset.mem_Ico.1 h1).2]
      exact (σ (natBlockIdx hm0 k)).apply_symm_apply k }

private lemma seminormalized_pair_of_strictMono_bounds
    {b : UnconditionalSchauderBasis ℕ ℝ X} (u v : ℕ → ℕ)
    (hbound : ∀ (α : ℕ → ℕ), StrictMono α →
      ∃ C > (0 : ℝ), ∀ k : ℕ,
        ‖b (v (α k))‖ ≤ C * ‖b (u k)‖ ∧ ‖b (u k)‖ ≤ C * ‖b (v (α k))‖) :
    (∃ δ > 0, ∀ j, δ ≤ ‖b (u j)‖) ∧ ∃ M, ∀ j, ‖b (u j)‖ ≤ M := by
  have hv_upp : ∃ Mv, ∀ k : ℕ, ‖b (v k)‖ ≤ Mv := by
    by_contra hnot
    let step : ℕ → ℕ → ℕ := fun k prev ↦
      Classical.choose (exists_gt_of_not_bddAbove (fun _ ↦ norm_nonneg _) hnot prev
        ((k + 2 : ℝ) * ‖b (u (k + 1))‖))
    let α : ℕ → ℕ := Nat.rec
      (Classical.choose (exists_gt_of_not_bddAbove (fun _ ↦ norm_nonneg _) hnot 0
        ((1 : ℝ) * ‖b (u 0)‖)))
      step
    have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (exists_gt_of_not_bddAbove (fun _ ↦ norm_nonneg _) hnot (α k)
        ((k + 2 : ℝ) * ‖b (u (k + 1))‖))).1
    have hα_bd : ∀ k : ℕ, (k + 1 : ℝ) * ‖b (u k)‖ < ‖b (v (α k))‖ := fun k ↦ by
      cases k with
      | zero =>
        simpa [α] using (Classical.choose_spec (exists_gt_of_not_bddAbove
          (fun _ ↦ norm_nonneg _) hnot 0 ((1 : ℝ) * ‖b (u 0)‖))).2
      | succ k =>
        have hs := (Classical.choose_spec (exists_gt_of_not_bddAbove
          (fun _ ↦ norm_nonneg _) hnot (α k) ((k + 2 : ℝ) * ‖b (u (k + 1))‖))).2
        change (↑(k + 1) + 1 : ℝ) * ‖b (u (k + 1))‖ < ‖b (v (step k (α k)))‖
        dsimp only [step]
        push_cast; linarith
    obtain ⟨C, _, hC⟩ := hbound α hα_mono
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hlt := lt_of_mul_lt_mul_right ((hα_bd k).trans_le (hC k).1) (b.norm_pos (u k)).le
    linarith
  have hv_low : ∃ δv > 0, ∀ k : ℕ, δv ≤ ‖b (v k)‖ := by
    by_contra hnot
    let step : ℕ → ℕ → ℕ := fun k prev ↦
      Classical.choose (exists_lt_of_not_bddBelow (fun i ↦ b.norm_pos (v i)) hnot prev
        (div_pos (b.norm_pos (u (k + 1))) (by positivity : (0 : ℝ) < k + 2)))
    let α : ℕ → ℕ := Nat.rec
      (Classical.choose (exists_lt_of_not_bddBelow (fun i ↦ b.norm_pos (v i)) hnot 0
        (b.norm_pos (u 0))))
      step
    have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
      (Classical.choose_spec (exists_lt_of_not_bddBelow (fun i ↦ b.norm_pos (v i)) hnot (α k)
        (div_pos (b.norm_pos (u (k + 1))) (by positivity : (0 : ℝ) < k + 2)))).1
    have hα_bd : ∀ k : ℕ, ‖b (v (α k))‖ < ‖b (u k)‖ / (k + 1 : ℝ) := fun k ↦ by
      cases k with
      | zero =>
        simpa [α] using (Classical.choose_spec (exists_lt_of_not_bddBelow
          (fun i ↦ b.norm_pos (v i)) hnot 0 (b.norm_pos (u 0)))).2
      | succ k =>
        have hs := (Classical.choose_spec (exists_lt_of_not_bddBelow
          (fun i ↦ b.norm_pos (v i)) hnot (α k)
          (div_pos (b.norm_pos (u (k + 1))) (by positivity : (0 : ℝ) < k + 2)))).2
        change ‖b (v (step k (α k)))‖ < ‖b (u (k + 1))‖ / (↑(k + 1) + 1 : ℝ)
        dsimp only [step]
        have heq : (↑(k + 1) + 1 : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rwa [heq]
    obtain ⟨C, _, hC⟩ := hbound α hα_mono
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hu_pos : 0 < ‖b (u k)‖ := b.norm_pos (u k)
    have hk_pos : (0 : ℝ) < k + 1 := by positivity
    have h2 : ‖b (u k)‖ ≤ (C / (k + 1 : ℝ)) * ‖b (u k)‖ := by
      have hc2 := (hC k).2
      have hαk := hα_bd k
      have hring : C * (‖b (u k)‖ / (k + 1 : ℝ)) = (C / (k + 1 : ℝ)) * ‖b (u k)‖ := by ring
      nlinarith
    have h3 : (1 : ℝ) ≤ C / (k + 1 : ℝ) :=
      (mul_le_mul_iff_left₀ hu_pos).1 (by simpa only [one_mul] using h2)
    rw [le_div_iff₀ hk_pos, one_mul] at h3
    linarith
  obtain ⟨Mv, hMv⟩ := hv_upp
  obtain ⟨δv, hδv, hδv_le⟩ := hv_low
  obtain ⟨C, hC, hC_bd⟩ := hbound id strictMono_id
  refine ⟨⟨δv / C, div_pos hδv hC, fun j ↦ ?_⟩, ⟨C * Mv, fun j ↦ ?_⟩⟩
  · rw [div_le_iff₀ hC, mul_comm]
    exact (hδv_le j).trans (hC_bd j).1
  · exact (hC_bd j).2.trans (mul_le_mul_of_nonneg_left (hMv j) hC.le)

private lemma isSeminormalized_of_isSymmetric_pair
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : b.IsSymmetric)
    {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v)
    (hdisj : ∀ j k, u j ≠ v k) :
    (∃ δ > 0, ∀ j, δ ≤ ‖b (u j)‖) ∧ ∃ M, ∀ j, ‖b (u j)‖ ≤ M := by
  refine seminormalized_pair_of_strictMono_bounds u v fun α hα ↦ ?_
  classical
  let w : ℕ → ℕ := fun k ↦ v (α k)
  have hw : StrictMono w := hv.comp hα
  let fwd : ℕ → ℕ := fun n ↦
    if h : ∃ k, u k = n then w (Classical.choose h)
    else if h' : ∃ k, w k = n then u (Classical.choose h')
    else n
  have hinv : Involutive fwd := fun n ↦ by
    dsimp only [fwd]
    by_cases h1 : ∃ k, u k = n
    · obtain ⟨k, rfl⟩ := h1
      have hex : ∃ j, u j = u k := ⟨k, rfl⟩
      have hk : Classical.choose hex = k := hu.injective (Classical.choose_spec hex)
      simp only [hex, ↓reduceDIte, hk]
      have hnot : ¬ ∃ j, u j = w k := fun ⟨j, hj⟩ ↦ hdisj j (α k) hj
      have hexw : ∃ j, w j = w k := ⟨k, rfl⟩
      simp only [hnot, hexw, ↓reduceDIte]
      exact congrArg u (hw.injective (Classical.choose_spec hexw))
    · by_cases h2 : ∃ k, w k = n
      · obtain ⟨k, rfl⟩ := h2
        have hexw : ∃ j, w j = w k := ⟨k, rfl⟩
        have hk : Classical.choose hexw = k := hw.injective (Classical.choose_spec hexw)
        have hexu : ∃ j, u j = u k := ⟨k, rfl⟩
        simp only [h1, hexw, hexu, ↓reduceDIte, hk]
        exact congrArg w (hu.injective (Classical.choose_spec hexu))
      · simp only [h1, h2, ↓reduceDIte]
  let π : Equiv.Perm ℕ := hinv.toPerm
  have hπ : ∀ k, π (u k) = w k := fun k ↦ by
    change fwd (u k) = w k
    have hex : ∃ j, u j = u k := ⟨k, rfl⟩
    dsimp only [fwd]; simp only [hex, ↓reduceDIte]
    exact congrArg w (hu.injective (Classical.choose_spec hex))
  obtain ⟨T, hT⟩ := (GeneralSchauderBasis.isEquivalent_def _ _).1
    ((UnconditionalSchauderBasis.isSymmetric_def b).1 hb π.symm)
  let C : ℝ := max (max ‖(T : X →L[ℝ] X)‖ ‖(T.symm : X →L[ℝ] X)‖) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, fun k ↦ ?_⟩
  have hTu : T (b (w k)) = b (u k) := by
    have hk := hT (u k); simpa [UnconditionalSchauderBasis.coe_reindex, hπ k] using hk
  have hTsu : T.symm (b (u k)) = b (w k) := by rw [← hTu, T.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [← hTsu]
    exact ((T.symm : X →L[ℝ] X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  · rw [← hTu]
    exact ((T : X →L[ℝ] X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))

/-- Every symmetric unconditional Schauder basis of a real normed space is semi-normalized. -/
theorem isSeminormalized_of_isSymmetric {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : b.IsSymmetric) : b.IsSeminormalized := by
  have hev : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only; omega
  have hodd : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only; omega
  obtain ⟨⟨δ₀, hδ₀, hlow₀⟩, ⟨M₀, hupp₀⟩⟩ :=
    isSeminormalized_of_isSymmetric_pair hb hev hodd (fun _ _ ↦ by omega)
  obtain ⟨⟨δ₁, hδ₁, hlow₁⟩, ⟨M₁, hupp₁⟩⟩ :=
    isSeminormalized_of_isSymmetric_pair hb hodd hev (fun _ _ ↦ by omega)
  refine GeneralSchauderBasis.isSeminormalized_iff.2
    ⟨⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun i ↦ ?_⟩, ⟨max M₀ M₁, fun i ↦ ?_⟩⟩
  · rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact (min_le_left _ _).trans (hlow₀ k)
    · exact (min_le_right _ _).trans (hlow₁ k)
  · rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact (hupp₀ k).trans (le_max_left _ _)
    · exact (hupp₁ k).trans (le_max_right _ _)

private lemma exists_tail_perm_gt_of_not_bdd
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb1 : IsOneUnconditional b) (hb2 : b.IsSymmetric)
    (hunb : ¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ A, a i • b (π i)‖ ≤ K * ‖∑ i ∈ A, a i • b i‖)
    (m : ℕ) (C : ℝ) :
    ∃ N : ℕ, m < N ∧ ∃ (σ : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
      A ⊆ Finset.Ico m N ∧ (∀ k ∉ Finset.Ico m N, σ k = k) ∧
        C * ‖∑ i ∈ A, a i • b i‖ < ‖∑ i ∈ A, a i • b (σ i)‖ := by
  classical
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ :=
    GeneralSchauderBasis.isSeminormalized_iff.1 (isSeminormalized_of_isSymmetric hb2)
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hupp 0)
  have h_tail : ∃ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
      (∀ i ∈ A, m ≤ i ∧ m ≤ π i) ∧ C * ‖∑ i ∈ A, a i • b i‖ < ‖∑ i ∈ A, a i • b (π i)‖ := by
    by_contra hnone
    push Not at hnone
    let K_tot : ℝ := max (max C 0 + 3 * m * (δ⁻¹ * M)) 1
    refine hunb ⟨K_tot, le_max_right _ _, fun π A a ↦ ?_⟩
    let S := ‖∑ i ∈ A, a i • b i‖
    have ha_bd : ∀ i ∈ A, |a i| ≤ δ⁻¹ * S := fun i hi ↦ by
      have hsing := hb1.norm_sum_subset_le (Finset.singleton_subset_iff.2 hi) a
      rw [Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hsing
      rw [inv_mul_eq_div, le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_left (hlow i) (abs_nonneg _)).trans hsing
    let A₁ := A.filter (fun i ↦ i < m ∧ π i < m)
    let A₂ := A.filter (fun i ↦ i < m ∧ m ≤ π i)
    let A₃ := A.filter (fun i ↦ m ≤ i ∧ π i < m)
    let A₄ := A.filter (fun i ↦ m ≤ i ∧ m ≤ π i)
    have hsplit : ∑ i ∈ A, a i • b (π i) =
        (∑ i ∈ A₁, a i • b (π i)) + (∑ i ∈ A₂, a i • b (π i)) +
        (∑ i ∈ A₃, a i • b (π i)) + (∑ i ∈ A₄, a i • b (π i)) := by
      have h12 : A₁ ∪ A₂ = A.filter (fun i ↦ i < m) := by
        ext i; by_cases hi : i ∈ A
        · simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter, hi, true_and]; omega
        · simp [A₁, A₂, hi]
      have hd12 : Disjoint A₁ A₂ := Finset.disjoint_filter.2 fun _ _ _ _ ↦ by omega
      have h34 : A₃ ∪ A₄ = A.filter (fun i ↦ m ≤ i) := by
        ext i; by_cases hi : i ∈ A
        · simp only [A₃, A₄, Finset.mem_union, Finset.mem_filter, hi, true_and]; omega
        · simp [A₃, A₄, hi]
      have hd34 : Disjoint A₃ A₄ := Finset.disjoint_filter.2 fun _ _ _ _ ↦ by omega
      have hd1234 : Disjoint (A.filter (fun i ↦ i < m)) (A.filter (fun i ↦ m ≤ i)) :=
        Finset.disjoint_filter.2 fun _ _ _ _ ↦ by omega
      have hu : A.filter (fun i ↦ i < m) ∪ A.filter (fun i ↦ m ≤ i) = A := by
        ext i; by_cases hi : i ∈ A
        · simp only [Finset.mem_union, Finset.mem_filter, hi, true_and, iff_true]
          exact lt_or_ge i m
        · simp [hi]
      calc ∑ i ∈ A, a i • b (π i)
          = ∑ i ∈ A.filter (fun i ↦ i < m) ∪ A.filter (fun i ↦ m ≤ i), a i • b (π i) := by rw [hu]
        _ = (∑ i ∈ A.filter (fun i ↦ i < m), a i • b (π i)) +
              ∑ i ∈ A.filter (fun i ↦ m ≤ i), a i • b (π i) := Finset.sum_union hd1234
        _ = ((∑ i ∈ A₁, a i • b (π i)) + ∑ i ∈ A₂, a i • b (π i)) +
              ((∑ i ∈ A₃, a i • b (π i)) + ∑ i ∈ A₄, a i • b (π i)) := by
              rw [← h12, Finset.sum_union hd12, ← h34, Finset.sum_union hd34]
        _ = (∑ i ∈ A₁, a i • b (π i)) + (∑ i ∈ A₂, a i • b (π i)) +
              (∑ i ∈ A₃, a i • b (π i)) + (∑ i ∈ A₄, a i • b (π i)) := by abel
    have hbd_small : ∀ B ⊆ A, (B.card : ℝ) ≤ m →
        ‖∑ i ∈ B, a i • b (π i)‖ ≤ (m : ℝ) * (δ⁻¹ * M) * S := fun B hBA hBm ↦ by
      calc ‖∑ i ∈ B, a i • b (π i)‖
          ≤ ∑ i ∈ B, ‖a i • b (π i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ B, (δ⁻¹ * S) * M := Finset.sum_le_sum fun i hi ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (ha_bd i (hBA hi)) (hupp (π i)) (norm_nonneg _) (by positivity)
        _ = (B.card : ℝ) * ((δ⁻¹ * S) * M) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * ((δ⁻¹ * S) * M) := mul_le_mul_of_nonneg_right hBm (by positivity)
        _ = (m : ℝ) * (δ⁻¹ * M) * S := by ring
    have hA₁_le := hbd_small A₁ (Finset.filter_subset _ _) (mod_cast
      (Finset.card_le_card fun i hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2.1).trans_eq
        (Finset.card_range m))
    have hA₂_le := hbd_small A₂ (Finset.filter_subset _ _) (mod_cast
      (Finset.card_le_card fun i hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2.1).trans_eq
        (Finset.card_range m))
    have hA₃_le := hbd_small A₃ (Finset.filter_subset _ _) (by
      have hsub : A₃.image π ⊆ Finset.range m := fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2.2
      rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ π.injective h)]
      exact mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range m))
    have hA₄_le : ‖∑ i ∈ A₄, a i • b (π i)‖ ≤ max C 0 * S :=
      (hnone π A₄ a fun i hi ↦ (Finset.mem_filter.1 hi).2).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hb1.norm_sum_subset_le (Finset.filter_subset _ _) a)
            (le_max_right C 0)))
    rw [hsplit]
    have h4 : ‖(∑ i ∈ A₁, a i • b (π i)) + (∑ i ∈ A₂, a i • b (π i)) +
        (∑ i ∈ A₃, a i • b (π i)) + (∑ i ∈ A₄, a i • b (π i))‖ ≤
        ‖∑ i ∈ A₁, a i • b (π i)‖ + ‖∑ i ∈ A₂, a i • b (π i)‖ +
          ‖∑ i ∈ A₃, a i • b (π i)‖ + ‖∑ i ∈ A₄, a i • b (π i)‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    exact h4.trans ((by linarith : _ ≤ (max C 0 + 3 * m * (δ⁻¹ * M)) * S).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  obtain ⟨π₀, A, a, hA_ge, hgt⟩ := h_tail
  let U : Finset ℕ := A ∪ A.image π₀
  let N : ℕ := max (m + 1) (U.sup id + 1)
  have hmN : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  have hU_sub : U ⊆ Finset.Ico m N := fun j hj ↦ by
    have hj_lt : j < N := Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hj)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    rcases Finset.mem_union.1 hj with hjA | hjImg
    · exact Finset.mem_Ico.2 ⟨(hA_ge j hjA).1, hj_lt⟩
    · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.1 hjImg
      exact Finset.mem_Ico.2 ⟨(hA_ge i hiA).2, hj_lt⟩
  obtain ⟨σ, hσ_eq, hσ_fix⟩ := exists_perm_support_subset (s := A) (f := π₀) π₀.injective.injOn
  have hsum_eq : ∑ i ∈ A, a i • b (σ i) = ∑ i ∈ A, a i • b (π₀ i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hσ_eq i hi]
  refine ⟨N, hmN, σ, A, a, Finset.subset_union_left.trans hU_sub,
    fun k hk ↦ hσ_fix k fun hkU ↦ hk (hU_sub hkU), ?_⟩
  rwa [hsum_eq]

/-- **Uniform permutation constant (`[LT77]` Proposition 3.a.2)**: for any `1`-unconditional
symmetric basis `b` of a real normed space `X`, there exists a uniform constant `K ≥ 1` bounding
every permutation of finite linear combinations. -/
theorem exists_uniform_symmetric_bounds
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb1 : IsOneUnconditional b) (hb2 : b.IsSymmetric) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • b (π i)‖ ∧
        ‖∑ i ∈ A, a i • b (π i)‖ ≤ K * ‖∑ i ∈ A, a i • b i‖ := by
  classical
  suffices h_one : ∃ K : ℝ, 1 ≤ K ∧ ∀ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ A, a i • b (π i)‖ ≤ K * ‖∑ i ∈ A, a i • b i‖ by
    obtain ⟨K, hK1, hK⟩ := h_one
    refine ⟨K, hK1, fun π A a ↦ ⟨?_, hK π A a⟩⟩
    have h1 := hK π.symm (A.image π) (fun j ↦ a (π.symm j))
    have h_lhs : ∑ j ∈ A.image π, a (π.symm j) • b (π.symm j) = ∑ i ∈ A, a i • b i := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have h_rhs : ∑ j ∈ A.image π, a (π.symm j) • b j = ∑ i ∈ A, a i • b (π i) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rwa [h_lhs, h_rhs] at h1
  by_contra hunb
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦
    Classical.choose (exists_tail_perm_gt_of_not_bdd hb1 hb2 hunb mk (k + 1 : ℝ))
  have hm0 : m 0 = 0 := rfl
  have hm_spec := fun k : ℕ ↦
    Classical.choose_spec (exists_tail_perm_gt_of_not_bdd hb1 hb2 hunb (m k) (k + 1 : ℝ))
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ (hm_spec k).1
  let σ : ℕ → Equiv.Perm ℕ := fun k ↦ Classical.choose (hm_spec k).2
  let A : ℕ → Finset ℕ := fun k ↦ Classical.choose (Classical.choose_spec (hm_spec k).2)
  let a : ℕ → ℕ → ℝ := fun k ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hm_spec k).2))
  have h_blk : ∀ k : ℕ, A k ⊆ Finset.Ico (m k) (m (k + 1)) ∧
      (∀ j ∉ Finset.Ico (m k) (m (k + 1)), σ k j = j) ∧
      (k + 1 : ℝ) * ‖∑ i ∈ A k, a k i • b i‖ < ‖∑ i ∈ A k, a k i • b (σ k i)‖ := fun k ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hm_spec k).2))
  let π : Equiv.Perm ℕ := gluePerm hm0 hm_mono σ fun k j hj ↦ (h_blk k).2.1 j hj
  obtain ⟨T, hT⟩ := (GeneralSchauderBasis.isEquivalent_def _ _).1
    ((UnconditionalSchauderBasis.isSymmetric_def b).1 hb2 π.symm)
  have hTsymm : ∀ i : ℕ, T.symm (b i) = b (π i) := fun i ↦ by
    have hi := hT i
    simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply, Equiv.symm_symm] at hi
    rw [← hi, T.symm_apply_apply]
  obtain ⟨k, hk⟩ := exists_nat_gt ‖(T.symm : X →L[ℝ] X)‖
  have hπ_eq : ∑ i ∈ A k, a k i • b (σ k i) = T.symm (∑ i ∈ A k, a k i • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ico := Finset.mem_Ico.1 ((h_blk k).1 hi)
    have hidx : natBlockIdx hm0 i = k := natBlockIdx_eq_of_mem hm0 hm_mono hi_ico.1 hi_ico.2
    have hπi : π i = σ k i := by change σ (natBlockIdx hm0 i) i = σ k i; rw [hidx]
    rw [map_smul, hTsymm i, hπi]
  have hle : ‖∑ i ∈ A k, a k i • b (σ k i)‖ ≤
      ‖(T.symm : X →L[ℝ] X)‖ * ‖∑ i ∈ A k, a k i • b i‖ := by
    rw [hπ_eq]; exact (T.symm : X →L[ℝ] X).le_opNorm _
  have hlt := ((h_blk k).2.2).trans_le hle
  have hpos : 0 < ‖∑ i ∈ A k, a k i • b i‖ := by
    by_contra hnp
    rw [le_antisymm (not_lt.1 hnp) (norm_nonneg _), mul_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have hk' : (k + 1 : ℝ) < ‖(T.symm : X →L[ℝ] X)‖ := lt_of_mul_lt_mul_right hlt hpos.le
  linarith

/-- Every subsymmetric unconditional Schauder basis of a real normed space is semi-normalized. -/
theorem isSeminormalized_of_isSubsymmetricSeq
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : NormedSpace.IsSubsymmetricSeq ℝ b) :
    b.IsSeminormalized := by
  refine GeneralSchauderBasis.isSeminormalized_iff.2
    (seminormalized_pair_of_strictMono_bounds id id fun α hα ↦ ?_)
  obtain ⟨hdom₁, hdom₂⟩ := (NormedSpace.isQuasiEquivalentSeq_iff (𝕜 := ℝ)).1
    ((NormedSpace.isSubsymmetricSeq_iff ℝ).1 hb α hα)
  obtain ⟨C₁, hC₁, h₁⟩ := (NormedSpace.isQuasiDominatedBy_iff (𝕜 := ℝ)).1 hdom₁
  obtain ⟨C₂, _, h₂⟩ := (NormedSpace.isQuasiDominatedBy_iff (𝕜 := ℝ)).1 hdom₂
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun k ↦ ?_⟩
  have h1k : ‖b k‖ ≤ C₁ * ‖b (α k)‖ := by simpa using h₁ {k} (fun _ ↦ 1)
  have h2k : ‖b (α k)‖ ≤ C₂ * ‖b k‖ := by simpa using h₂ {k} (fun _ ↦ 1)
  exact ⟨h2k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    h1k.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

private lemma not_forall_exists_strictMono_finset_gt
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : NormedSpace.IsSubsymmetricSeq ℝ b)
    (h : ∀ (m : ℕ) (C : ℝ), ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (A : Finset ℕ) (a : ℕ → ℝ),
      (∀ i ∈ A, m ≤ i) ∧
      (C * ‖∑ i ∈ A, a i • b i‖ < ‖∑ i ∈ A, a i • b (φ i)‖ ∨
       C * ‖∑ i ∈ A, a i • b (φ i)‖ < ‖∑ i ∈ A, a i • b i‖)) : False := by
  classical
  have h_blk : ∀ (L : ℕ) (C : ℝ),
      ∃ (N : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ L < N ∧ ∃ (A : Finset ℕ) (a : ℕ → ℝ),
        A ⊆ Finset.Ico L N ∧
        (C * ‖∑ i ∈ A, a i • b i‖ < ‖∑ i ∈ A, a i • b (φ i)‖ ∨
         C * ‖∑ i ∈ A, a i • b (φ i)‖ < ‖∑ i ∈ A, a i • b i‖) := fun L C ↦ by
    obtain ⟨φ, hφ, A, a, hge, hor⟩ := h L C
    let N := max (L + 1) (A.sup id + 1)
    have hLN : L < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self L) (le_max_left _ _)
    refine ⟨N, φ, hφ, hLN, A, a, fun i hi ↦ Finset.mem_Ico.2 ⟨hge i hi, ?_⟩, hor⟩
    exact Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hi)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  let L : ℕ → ℕ := Nat.rec 0 fun k Lk ↦
    let N := Classical.choose (h_blk Lk (k + 1 : ℝ))
    let φ := Classical.choose (Classical.choose_spec (h_blk Lk (k + 1 : ℝ)))
    max N (φ (N - 1) + 1)
  let N : ℕ → ℕ := fun k ↦ Classical.choose (h_blk (L k) (k + 1 : ℝ))
  let φ : ℕ → ℕ → ℕ := fun k ↦ Classical.choose (Classical.choose_spec (h_blk (L k) (k + 1 : ℝ)))
  have hspec := fun k : ℕ ↦
    Classical.choose_spec (Classical.choose_spec (h_blk (L k) (k + 1 : ℝ)))
  have hφ : ∀ k, StrictMono (φ k) := fun k ↦ (hspec k).1
  have hLN : ∀ k, L k < N k := fun k ↦ (hspec k).2.1
  let A : ℕ → Finset ℕ := fun k ↦ Classical.choose (hspec k).2.2
  let a : ℕ → ℕ → ℝ := fun k ↦ Classical.choose (Classical.choose_spec (hspec k).2.2)
  have hA_spec := fun k : ℕ ↦ Classical.choose_spec (Classical.choose_spec (hspec k).2.2)
  have hL_succ : ∀ k, L (k + 1) = max (N k) (φ k (N k - 1) + 1) := fun _ ↦ rfl
  let s : ℕ → ℕ := Nat.rec 0 fun k sk ↦ sk + (N k - L k)
  have hs0 : s 0 = 0 := rfl
  have hs_succ : ∀ k, s (k + 1) = s k + (N k - L k) := fun _ ↦ rfl
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ by
    have := hLN k; rw [hs_succ]; omega
  let ψ₁ : ℕ → ℕ := fun j ↦ L (natBlockIdx hs0 j) + (j - s (natBlockIdx hs0 j))
  let ψ₂ : ℕ → ℕ := fun j ↦
    φ (natBlockIdx hs0 j) (L (natBlockIdx hs0 j) + (j - s (natBlockIdx hs0 j)))
  have hψ₁ : StrictMono ψ₁ := strictMono_nat_of_lt_succ fun j ↦ by
    obtain ⟨hj1, hj2⟩ := natBlockIdx_spec hs0 hs_mono j
    by_cases hlt : j + 1 < s (natBlockIdx hs0 j + 1)
    · have hidx : natBlockIdx hs0 (j + 1) = natBlockIdx hs0 j :=
        natBlockIdx_eq_of_mem hs0 hs_mono (Nat.le_succ_of_le hj1) hlt
      dsimp only [ψ₁]; rw [hidx]; omega
    · have heq : j + 1 = s (natBlockIdx hs0 j + 1) := by omega
      have hidx : natBlockIdx hs0 (j + 1) = natBlockIdx hs0 j + 1 :=
        natBlockIdx_eq_of_mem hs0 hs_mono (le_of_not_gt hlt)
          (heq ▸ hs_mono (Nat.lt_add_one (natBlockIdx hs0 j + 1)))
      have hNL : N (natBlockIdx hs0 j) ≤ L (natBlockIdx hs0 j + 1) := by
        rw [hL_succ]; exact le_max_left _ _
      have hdiff : j - s (natBlockIdx hs0 j) + 1 =
          N (natBlockIdx hs0 j) - L (natBlockIdx hs0 j) := by
        have := hs_succ (natBlockIdx hs0 j); omega
      have hLN_j := hLN (natBlockIdx hs0 j)
      dsimp only [ψ₁]; rw [hidx, heq, Nat.sub_self, Nat.add_zero]; omega
  have hψ₂ : StrictMono ψ₂ := strictMono_nat_of_lt_succ fun j ↦ by
    obtain ⟨hj1, hj2⟩ := natBlockIdx_spec hs0 hs_mono j
    by_cases hlt : j + 1 < s (natBlockIdx hs0 j + 1)
    · have hidx : natBlockIdx hs0 (j + 1) = natBlockIdx hs0 j :=
        natBlockIdx_eq_of_mem hs0 hs_mono (Nat.le_succ_of_le hj1) hlt
      dsimp only [ψ₂]; rw [hidx]; exact hφ (natBlockIdx hs0 j) (by omega)
    · have heq : j + 1 = s (natBlockIdx hs0 j + 1) := by omega
      have hidx : natBlockIdx hs0 (j + 1) = natBlockIdx hs0 j + 1 :=
        natBlockIdx_eq_of_mem hs0 hs_mono (le_of_not_gt hlt)
          (heq ▸ hs_mono (Nat.lt_add_one (natBlockIdx hs0 j + 1)))
      have harg : L (natBlockIdx hs0 j) + (j - s (natBlockIdx hs0 j)) =
          N (natBlockIdx hs0 j) - 1 := by
        have := hs_succ (natBlockIdx hs0 j); have := hLN (natBlockIdx hs0 j); omega
      have hφ_lt : φ (natBlockIdx hs0 j) (N (natBlockIdx hs0 j) - 1) <
          L (natBlockIdx hs0 j + 1) := by
        rw [hL_succ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      have hid_le : L (natBlockIdx hs0 j + 1) ≤
          φ (natBlockIdx hs0 j + 1) (L (natBlockIdx hs0 j + 1)) :=
        (hφ (natBlockIdx hs0 j + 1)).id_le (L (natBlockIdx hs0 j + 1))
      dsimp only [ψ₂]; rw [hidx, heq, Nat.sub_self, Nat.add_zero, harg]
      exact hφ_lt.trans_le hid_le
  have heq : NormedSpace.IsQuasiEquivalentSeq ℝ (b ∘ ψ₂) (b ∘ ψ₁) :=
    ((NormedSpace.isSubsymmetricSeq_iff ℝ).1 hb ψ₂ hψ₂).symm.trans
      ((NormedSpace.isSubsymmetricSeq_iff ℝ).1 hb ψ₁ hψ₁)
  obtain ⟨hdom₁, hdom₂⟩ := (NormedSpace.isQuasiEquivalentSeq_iff (𝕜 := ℝ)).1 heq
  obtain ⟨C₁, hC₁, hbd₁⟩ := (NormedSpace.isQuasiDominatedBy_iff (𝕜 := ℝ)).1 hdom₁
  obtain ⟨C₂, hC₂, hbd₂⟩ := (NormedSpace.isQuasiDominatedBy_iff (𝕜 := ℝ)).1 hdom₂
  obtain ⟨k, hk⟩ := exists_nat_gt (max C₁ C₂)
  let B : Finset ℕ := (A k).image (fun i ↦ s k + (i - L k))
  let c : ℕ → ℝ := fun j ↦ a k (ψ₁ j)
  have hinj : Set.InjOn (fun i ↦ s k + (i - L k)) (A k) := fun i₁ hi₁ i₂ hi₂ h ↦ by
    have h1 := (Finset.mem_Ico.1 ((hA_spec k).1 hi₁)).1
    have h2 := (Finset.mem_Ico.1 ((hA_spec k).1 hi₂)).1
    dsimp only at h; omega
  have hψ_on : ∀ i ∈ A k, ψ₁ (s k + (i - L k)) = i ∧ ψ₂ (s k + (i - L k)) = φ k i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 ((hA_spec k).1 hi)
    have hsk_lt : s k + (i - L k) < s (k + 1) := by
      rw [hs_succ k]
      exact Nat.add_lt_add_left (Nat.sub_lt_sub_right hi1 hi2) (s k)
    have hidx_i : natBlockIdx hs0 (s k + (i - L k)) = k :=
      natBlockIdx_eq_of_mem hs0 hs_mono (Nat.le_add_right _ _) hsk_lt
    refine ⟨?_, ?_⟩
    · dsimp only [ψ₁]; rw [hidx_i]; omega
    · dsimp only [ψ₂]; rw [hidx_i]; congr 1; omega
  have hsum₁ : ∑ j ∈ B, c j • b (ψ₁ j) = ∑ i ∈ A k, a k i • b i := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i hi ↦ by dsimp only [c]; rw [(hψ_on i hi).1]
  have hsum₂ : ∑ j ∈ B, c j • b (ψ₂ j) = ∑ i ∈ A k, a k i • b (φ k i) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i hi ↦ by dsimp only [c]; rw [(hψ_on i hi).1, (hψ_on i hi).2]
  rcases (hA_spec k).2 with hlt₁ | hlt₂
  · have hb1 := hbd₁ B c
    simp only [Function.comp_apply, hsum₁, hsum₂] at hb1
    have hlt := hlt₁.trans_le (hb1.trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _)))
    have hpos : 0 < ‖∑ i ∈ A k, a k i • b i‖ := by
      by_contra hnp
      rw [le_antisymm (not_lt.1 hnp) (norm_nonneg _), mul_zero, mul_zero] at hlt
      exact lt_irrefl 0 hlt
    have hk' := lt_of_mul_lt_mul_right hlt hpos.le
    linarith
  · have hb2 := hbd₂ B c
    simp only [Function.comp_apply, hsum₁, hsum₂] at hb2
    have hlt := hlt₂.trans_le (hb2.trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg _)))
    have hpos : 0 < ‖∑ i ∈ A k, a k i • b (φ k i)‖ := by
      by_contra hnp
      rw [le_antisymm (not_lt.1 hnp) (norm_nonneg _), mul_zero, mul_zero] at hlt
      exact lt_irrefl 0 hlt
    have hk' := lt_of_mul_lt_mul_right hlt hpos.le
    linarith

/-- **Uniform subsymmetry constant (`[LT77]` Proposition 3.a.2)**: for any `1`-unconditional
subsymmetric basis `b` of a real normed space `X`, there exists a uniform constant `K ≥ 1` bounding
every strictly increasing subsequence on finite linear combinations. -/
theorem exists_uniform_subsymmetry_bounds
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb1 : IsOneUnconditional b)
    (hb2 : NormedSpace.IsSubsymmetricSeq ℝ b) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (A : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • b (φ i)‖ ∧
        ‖∑ i ∈ A, a i • b (φ i)‖ ≤ K * ‖∑ i ∈ A, a i • b i‖ := by
  classical
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ :=
    GeneralSchauderBasis.isSeminormalized_iff.1 (isSeminormalized_of_isSubsymmetricSeq hb2)
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hupp 0)
  have hhead_bd : ∀ (u : ℕ → ℕ) (A : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) (S : ℝ),
      0 ≤ S → (∀ i ∈ A, |a i| ≤ δ⁻¹ * S) →
      ‖∑ i ∈ A.filter (· < m), a i • b (u i)‖ ≤ (m : ℝ) * (δ⁻¹ * M) * S :=
    fun u A a m S hS ha_bd ↦ by
      have hcard : ((A.filter (· < m)).card : ℝ) ≤ m := mod_cast
        (Finset.card_le_card fun i hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2).trans_eq
          (Finset.card_range m)
      calc ‖∑ i ∈ A.filter (· < m), a i • b (u i)‖
          ≤ ∑ i ∈ A.filter (· < m), ‖a i • b (u i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ A.filter (· < m), (δ⁻¹ * S) * M := Finset.sum_le_sum fun i hi ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (ha_bd i (Finset.filter_subset _ _ hi)) (hupp (u i))
              (norm_nonneg _) (by positivity)
        _ = ((A.filter (· < m)).card : ℝ) * ((δ⁻¹ * S) * M) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * ((δ⁻¹ * S) * M) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (m : ℝ) * (δ⁻¹ * M) * S := by ring
  have hsplit_m : ∀ (u : ℕ → ℕ) (A : Finset ℕ) (a : ℕ → ℝ) (m : ℕ),
      ∑ i ∈ A, a i • b (u i) =
        (∑ i ∈ A.filter (· < m), a i • b (u i)) + ∑ i ∈ A.filter (m ≤ ·), a i • b (u i) :=
    fun u A a m ↦ by
      have hd : Disjoint (A.filter (· < m)) (A.filter (m ≤ ·)) :=
        Finset.disjoint_filter.2 fun _ _ _ _ ↦ by omega
      have hu : A.filter (· < m) ∪ A.filter (m ≤ ·) = A := by
        ext i; by_cases hi : i ∈ A
        · simp only [Finset.mem_union, Finset.mem_filter, hi, true_and, iff_true]
          exact lt_or_ge i m
        · simp [hi]
      rw [← Finset.sum_union hd, hu]
  have h_upp : ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (A : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ A, a i • b (φ i)‖ ≤ K₁ * ‖∑ i ∈ A, a i • b i‖ := by
    by_contra hunb₁
    refine not_forall_exists_strictMono_finset_gt hb2 fun m C ↦ ?_
    by_contra hnone; push Not at hnone
    let K_tot : ℝ := max (max C 0 + m * (δ⁻¹ * M)) 1
    refine hunb₁ ⟨K_tot, le_max_right _ _, fun φ hφ A a ↦ ?_⟩
    let S := ‖∑ i ∈ A, a i • b i‖
    have ha_bd : ∀ i ∈ A, |a i| ≤ δ⁻¹ * S := fun i hi ↦ by
      have hsing := hb1.norm_sum_subset_le (Finset.singleton_subset_iff.2 hi) a
      rw [Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hsing
      rw [inv_mul_eq_div, le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_left (hlow i) (abs_nonneg _)).trans hsing
    have hA₁_le := hhead_bd φ A a m S (norm_nonneg _) ha_bd
    have hA₂_le : ‖∑ i ∈ A.filter (m ≤ ·), a i • b (φ i)‖ ≤ max C 0 * S :=
      ((hnone φ hφ (A.filter (m ≤ ·)) a fun i hi ↦ (Finset.mem_filter.1 hi).2).1).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hb1.norm_sum_subset_le (Finset.filter_subset _ _) a)
            (le_max_right C 0)))
    rw [hsplit_m φ A a m]
    exact (norm_add_le _ _).trans ((by linarith : _ ≤ (max C 0 + m * (δ⁻¹ * M)) * S).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have h_low : ∃ K₂ : ℝ, 1 ≤ K₂ ∧ ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (A : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ i ∈ A, a i • b i‖ ≤ K₂ * ‖∑ i ∈ A, a i • b (φ i)‖ := by
    by_contra hunb₂
    refine not_forall_exists_strictMono_finset_gt hb2 fun m C ↦ ?_
    by_contra hnone; push Not at hnone
    let K_tot : ℝ := max (max C 0 + m * (δ⁻¹ * M)) 1
    refine hunb₂ ⟨K_tot, le_max_right _ _, fun φ hφ A a ↦ ?_⟩
    let S := ‖∑ i ∈ A, a i • b (φ i)‖
    have hsub_sum : ∀ B ⊆ A, ‖∑ i ∈ B, a i • b (φ i)‖ ≤ S := fun B hBA ↦ by
      obtain ⟨π, hπ, _⟩ := exists_perm_support_subset (s := A) hφ.injective.injOn
      have hB : ∑ i ∈ B, a i • b (φ i) = ∑ i ∈ B, a i • (b.reindex π.symm) i :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [UnconditionalSchauderBasis.coe_reindex, hπ i (hBA hi)]
      have hA : ∑ i ∈ A, a i • b (φ i) = ∑ i ∈ A, a i • (b.reindex π.symm) i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [UnconditionalSchauderBasis.coe_reindex, hπ i hi]
      rw [hB]
      exact ((hb1.reindex π.symm).norm_sum_subset_le hBA a).trans_eq (congrArg (‖·‖) hA.symm)
    have ha_bd : ∀ i ∈ A, |a i| ≤ δ⁻¹ * S := fun i hi ↦ by
      have hsing := hsub_sum {i} (Finset.singleton_subset_iff.2 hi)
      rw [Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hsing
      rw [inv_mul_eq_div, le_div_iff₀ hδ]
      exact (mul_le_mul_of_nonneg_left (hlow (φ i)) (abs_nonneg _)).trans hsing
    have hA₁_le := hhead_bd (fun i ↦ i) A a m S (norm_nonneg _) ha_bd
    have hA₂_le : ‖∑ i ∈ A.filter (m ≤ ·), a i • b i‖ ≤ max C 0 * S :=
      ((hnone φ hφ (A.filter (m ≤ ·)) a fun i hi ↦ (Finset.mem_filter.1 hi).2).2).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hsub_sum _ (Finset.filter_subset _ _)) (le_max_right C 0)))
    rw [hsplit_m (fun i ↦ i) A a m]
    exact (norm_add_le _ _).trans ((by linarith : _ ≤ (max C 0 + m * (δ⁻¹ * M)) * S).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  obtain ⟨K₁, hK₁, h₁⟩ := h_upp
  obtain ⟨K₂, _, h₂⟩ := h_low
  exact ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), fun φ hφ A a ↦ ⟨
    (h₂ φ hφ A a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    (h₁ φ hφ A a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩⟩

/-- Every `1`-unconditional symmetric basis of a real normed space is subsymmetric. -/
theorem isSubsymmetricSeq_of_isSymmetric
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb1 : IsOneUnconditional b) (hb2 : b.IsSymmetric) :
    NormedSpace.IsSubsymmetricSeq ℝ b := by
  obtain ⟨K, hK1, hK⟩ := exists_uniform_symmetric_bounds hb1 hb2
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  rw [NormedSpace.isSubsymmetricSeq_iff]
  intro φ hφ
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff]
  refine ⟨⟨K, hK0, fun A a ↦ ?_⟩, ⟨K, hK0, fun A a ↦ ?_⟩⟩
  · obtain ⟨π, hπ, _⟩ := exists_perm_support_subset (s := A) hφ.injective.injOn
    have hsum : ∑ i ∈ A, a i • b (φ i) = ∑ i ∈ A, a i • b (π i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hπ i hi]
    simpa only [Function.comp_apply, hsum] using (hK π A a).1
  · obtain ⟨π, hπ, _⟩ := exists_perm_support_subset (s := A) hφ.injective.injOn
    have hsum : ∑ i ∈ A, a i • b (φ i) = ∑ i ∈ A, a i • b (π i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hπ i hi]
    simpa only [Function.comp_apply, hsum] using (hK π A a).2

end UniformBounds

end Papers.arxiv_1903_04009
