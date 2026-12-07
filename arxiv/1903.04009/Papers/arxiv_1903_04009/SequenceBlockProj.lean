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

public import Mathlib.Topology.Algebra.Module.Complement
public import Papers.arxiv_1903_04009.SequenceBases

import Mathlib.Data.Finset.Sort

/-!
# Complemented Constant-Coefficient Block Subspaces of `1`-Subsymmetric Bases

Formalization of the elementary averaging projection showing that every constant-coefficient block
basic sequence of a `1`-subsymmetric basis spans a `2`-complemented closed subspace (`[LT77]`
Proposition 3.a.4, cited in Section 4 of Ben Wallis, *"Subrearrangement-invariant function spaces"*,
`arXiv:1903.04009v2`), proved under standard Lean axioms:

- **Block-averaging projection**: `blockAvgProj`, `blockAvgProj_apply`, `norm_blockAvgProj_le_two`,
  and `blockAvgProj_idempotent`.
- **Range and complementation**: `blockAvgProj_mem_closure`, `blockAvgProj_eq_self_of_mem`, and
  `closedComplemented_constCoeffBlockSpan`.
-/

public section

open Filter Set Function
open scoped BigOperators Topology

namespace Papers.arxiv_1903_04009

section BlockAveragingProjection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma basis_ortho_eq_same (b : UnconditionalSchauderBasis ℕ ℝ X) (i : ℕ) :
    b.coord i (b i) = 1 := by
  simp [b.ortho]

omit [CompleteSpace X] in
private lemma basis_ortho_eq_of_ne (b : UnconditionalSchauderBasis ℕ ℝ X) {i j : ℕ}
    (h : i ≠ j) : b.coord i (b j) = 0 := by
  simp [b.ortho, h.symm]

private noncomputable def blockOffset (k : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun r prev ↦ prev + 3 * (k (r + 1) - k r)

@[simp] private lemma blockOffset_zero (k : ℕ → ℕ) : blockOffset k 0 = 0 := rfl

@[simp] private lemma blockOffset_succ (k : ℕ → ℕ) (r : ℕ) :
    blockOffset k (r + 1) = blockOffset k r + 3 * (k (r + 1) - k r) := rfl

private lemma blockOffset_strictMono {k : ℕ → ℕ} (hk_mono : StrictMono k) :
    StrictMono (blockOffset k) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    have hk : k r < k (r + 1) := hk_mono (Nat.lt_add_one r)
    rw [blockOffset_succ]
    omega

private lemma blockOffset_monotone {k : ℕ → ℕ} (hk_mono : StrictMono k) :
    Monotone (blockOffset k) :=
  (blockOffset_strictMono hk_mono).monotone

private noncomputable def extendStrictMonoFin {M : ℕ} (f : Fin M → ℕ) : ℕ → ℕ :=
  fun m ↦ if hm : m < M then f ⟨m, hm⟩
    else (if hM : 0 < M then f ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ + 1 else 0) + (m - M)

private lemma strictMono_extendStrictMonoFin {M : ℕ} {f : Fin M → ℕ} (hf : StrictMono f) :
    StrictMono (extendStrictMonoFin f) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    dsimp only [extendStrictMonoFin]
    by_cases hm1 : m + 1 < M
    · have hm0 : m < M := Nat.lt_of_succ_lt hm1
      simp only [hm0, hm1, ↓reduceDIte]
      exact hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
    · by_cases hm0 : m < M
      · have hm_eq : m = M - 1 := by omega
        have hM : 0 < M := by omega
        simp only [hm0, hm1, hM, ↓reduceDIte]
        have hidx : (⟨m, hm0⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
          ext; exact hm_eq
        have hsub : m + 1 - M = 0 := by omega
        rw [hidx, hsub, Nat.add_zero]
        exact Nat.lt_add_one _
      · simp only [hm0, hm1, ↓reduceDIte]
        omega

omit [CompleteSpace X] in
private lemma norm_sum_block_shift_eq (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_sub : IsOneSubsymmetric b) {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k)
    (F : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (hg_mono : ∀ r ∈ F, ∀ i j : ℕ, i < j → j < k (r + 1) - k r → g r i < g r j)
    (hg_blk : ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ < r₂ →
      ∀ i < k (r₁ + 1) - k r₁, ∀ j < k (r₂ + 1) - k r₂, g r₁ i < g r₂ j)
    (c : ℕ → ℝ) :
    ‖∑ r ∈ F, ∑ j ∈ Finset.Ico (k r) (k (r + 1)), c j • b (g r (j - k r))‖ =
      ‖∑ r ∈ F, ∑ j ∈ Finset.Ico (k r) (k (r + 1)), c j • b j‖ := by
  classical
  let B : ℕ → Finset ℕ := fun r ↦ Finset.Ico (k r) (k (r + 1))
  let I : Finset ℕ := F.biUnion B
  let M : ℕ := I.card
  let e : Fin M ≃o I := I.orderIsoOfFin rfl
  have hB_disj : Set.PairwiseDisjoint (F : Set ℕ) B := by
    intro r₁ _ r₂ _ hne
    change Disjoint (B r₁) (B r₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [B, Finset.mem_Ico] at hj₁ hj₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : k (r₁ + 1) ≤ k r₂ := hk_mono.monotone hlt
      omega
    · have : k (r₂ + 1) ≤ k r₁ := hk_mono.monotone hlt
      omega
  have hmem_I : ∀ r ∈ F, ∀ j ∈ B r, j ∈ I ∧ natBlockIdx hk0 j = r := fun r hr j hj ↦ by
    have hj_ico := Finset.mem_Ico.1 hj
    exact ⟨Finset.mem_biUnion.2 ⟨r, hr, hj⟩, natBlockIdx_eq_of_mem hk0 hk_mono hj_ico.1 hj_ico.2⟩
  have hmem_e : ∀ u : Fin M, natBlockIdx hk0 (e u).1 ∈ F ∧
      (e u).1 - k (natBlockIdx hk0 (e u).1) < k (natBlockIdx hk0 (e u).1 + 1) -
        k (natBlockIdx hk0 (e u).1) := fun u ↦ by
    obtain ⟨r, hr, hj⟩ := Finset.mem_biUnion.1 (e u).2
    have hspec := hmem_I r hr (e u).1 hj
    rw [hspec.2]
    have hj_ico := Finset.mem_Ico.1 hj
    exact ⟨hr, by omega⟩
  let f₁ : Fin M → ℕ := fun u ↦ (e u).1
  let f₂ : Fin M → ℕ := fun u ↦
    let r := natBlockIdx hk0 (e u).1
    g r ((e u).1 - k r)
  have hf₁ : StrictMono f₁ := fun _ _ h ↦ Subtype.coe_lt_coe.2 (e.strictMono h)
  have hf₂ : StrictMono f₂ := fun u₁ u₂ hu ↦ by
    have hlt : (e u₁).1 < (e u₂).1 := Subtype.coe_lt_coe.2 (e.strictMono hu)
    let r₁ := natBlockIdx hk0 (e u₁).1
    let r₂ := natBlockIdx hk0 (e u₂).1
    have h1 : k r₁ ≤ (e u₁).1 ∧ (e u₁).1 < k (r₁ + 1) := natBlockIdx_spec hk0 hk_mono (e u₁).1
    have h2 : k r₂ ≤ (e u₂).1 ∧ (e u₂).1 < k (r₂ + 1) := natBlockIdx_spec hk0 hk_mono (e u₂).1
    have hm₁ := hmem_e u₁
    have hm₂ := hmem_e u₂
    by_cases hrr : r₁ = r₂
    · dsimp only [f₂]
      change g r₁ ((e u₁).1 - k r₁) < g r₂ ((e u₂).1 - k r₂)
      rw [← hrr] at h2 ⊢
      exact hg_mono r₁ hm₁.1 ((e u₁).1 - k r₁) ((e u₂).1 - k r₁) (by omega)
        (by rw [hrr]; exact hm₂.2)
    · have hr_lt : r₁ < r₂ := by
        rcases lt_or_gt_of_ne hrr with h | h
        · exact h
        · have hle : k (r₂ + 1) ≤ k r₁ := hk_mono.monotone h
          omega
      exact hg_blk r₁ hm₁.1 r₂ hm₂.1 hr_lt _ hm₁.2 _ hm₂.2
  have hsum₁ : ∑ r ∈ F, ∑ j ∈ B r, c j • b j =
      ∑ u ∈ Finset.range M,
        (if hu : u < M then c (f₁ ⟨u, hu⟩) else 0) • b (extendStrictMonoFin f₁ u) := by
    rw [← Finset.sum_biUnion hB_disj]
    have h_univ : ∑ j ∈ I, c j • b j =
        ∑ u : Fin M,
          (if hu : u.1 < M then c (f₁ ⟨u.1, hu⟩) else 0) • b (extendStrictMonoFin f₁ u.1) := by
      rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu' : u.1 < M := u.2
      simp only [hu', ↓reduceDIte, extendStrictMonoFin, f₁]
      rfl
    rw [h_univ]
    exact Fin.sum_univ_eq_sum_range (n := M) (fun u ↦
      (if hu : u < M then c (f₁ ⟨u, hu⟩) else 0) • b (extendStrictMonoFin f₁ u))
  have hsum₂ : ∑ r ∈ F, ∑ j ∈ B r, c j • b (g r (j - k r)) =
      ∑ u ∈ Finset.range M,
        (if hu : u < M then c (f₁ ⟨u, hu⟩) else 0) • b (extendStrictMonoFin f₂ u) := by
    have h_bi : ∑ r ∈ F, ∑ j ∈ B r, c j • b (g r (j - k r)) =
        ∑ j ∈ I, c j • b (g (natBlockIdx hk0 j) (j - k (natBlockIdx hk0 j))) := by
      have h_re : ∑ r ∈ F, ∑ j ∈ B r, c j • b (g r (j - k r)) =
          ∑ r ∈ F, ∑ j ∈ B r,
            c j • b (g (natBlockIdx hk0 j) (j - k (natBlockIdx hk0 j))) :=
        Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun j hj ↦ by
          rw [(hmem_I r hr j hj).2]
      rw [h_re, ← Finset.sum_biUnion hB_disj]
    calc ∑ r ∈ F, ∑ j ∈ B r, c j • b (g r (j - k r))
        = ∑ j ∈ I, c j • b (g (natBlockIdx hk0 j) (j - k (natBlockIdx hk0 j))) := h_bi
      _ = ∑ u : Fin M,
            (if hu : u.1 < M then c (f₁ ⟨u.1, hu⟩) else 0) • b (extendStrictMonoFin f₂ u.1) := by
          rw [← Finset.sum_coe_sort I, ← Equiv.sum_comp e.toEquiv]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hu' : u.1 < M := u.2
          simp only [hu', ↓reduceDIte, extendStrictMonoFin, f₁, f₂]
          rfl
      _ = ∑ u ∈ Finset.range M,
            (if hu : u < M then c (f₁ ⟨u, hu⟩) else 0) • b (extendStrictMonoFin f₂ u) :=
          Fin.sum_univ_eq_sum_range (n := M) (fun u ↦
            (if hu : u < M then c (f₁ ⟨u, hu⟩) else 0) • b (extendStrictMonoFin f₂ u))
  rw [hsum₂, hsum₁, (isOneSubsymmetric_iff b).1 hb_sub _ (strictMono_extendStrictMonoFin hf₂),
    (isOneSubsymmetric_iff b).1 hb_sub _ (strictMono_extendStrictMonoFin hf₁)]

omit [CompleteSpace X] in
private lemma avgVec_bound (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k)
    (F : Finset ℕ) (x : X) :
    ‖∑ r ∈ F, ((k (r + 1) - k r : ℝ)⁻¹ * ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j x) •
      ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j‖ ≤ 2 * ‖x‖ := by
  classical
  let B : ℕ → Finset ℕ := fun r ↦ Finset.Ico (k r) (k (r + 1))
  let n : ℕ → ℕ := fun r ↦ k (r + 1) - k r
  have hn_pos : ∀ r, 1 ≤ n r := fun r ↦ by
    have := hk_mono (Nat.lt_add_one r); dsimp only [n]; omega
  have hn_cast : ∀ r, (n r : ℝ) = (k (r + 1) : ℝ) - (k r : ℝ) := fun r ↦
    Nat.cast_sub (hk_mono (Nat.lt_add_one r)).le
  let T := ∀ r : F, Fin (2 * n r.1 - 1)
  have hT_nonempty : Nonempty T := ⟨fun r ↦ ⟨0, by have := hn_pos r.1; omega⟩⟩
  have hT_card_pos : (0 : ℝ) < Fintype.card T := Nat.cast_pos.2 Fintype.card_pos
  let off := blockOffset k
  let vec : T → X := fun s ↦
    ∑ r : F, ∑ j ∈ B r.1, b.coord j x • b (off r.1 + (s r).1 + (j - k r.1))
  have hvec_le : ∀ s : T, ‖vec s‖ ≤ ‖x‖ := fun s ↦ by
    let g : ℕ → ℕ → ℕ := fun r i ↦
      if hr : r ∈ F then off r + (s ⟨r, hr⟩).1 + i else off r + i
    have hvec_eq : vec s = ∑ r ∈ F, ∑ j ∈ B r, b.coord j x • b (g r (j - k r)) := by
      dsimp only [vec]
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [g, r.2, ↓reduceDIte]
    have hg_mono : ∀ r ∈ F, ∀ i j : ℕ, i < j → j < n r → g r i < g r j :=
      fun r hr i j hij _ ↦ by dsimp only [g]; simp only [hr, ↓reduceDIte]; omega
    have hg_blk : ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ < r₂ →
        ∀ i < n r₁, ∀ j < n r₂, g r₁ i < g r₂ j := by
      intro r₁ hr₁ r₂ hr₂ hrr i hi j hj
      dsimp only [g]; simp only [hr₁, hr₂, ↓reduceDIte]
      have hs1 : (s ⟨r₁, hr₁⟩).1 < 2 * n r₁ - 1 := (s ⟨r₁, hr₁⟩).2
      have h_ub : off r₁ + (s ⟨r₁, hr₁⟩).1 + i < off (r₁ + 1) := by
        change off r₁ + (s ⟨r₁, hr₁⟩).1 + i < off r₁ + 3 * n r₁
        have := hn_pos r₁
        omega
      have h_le : off (r₁ + 1) ≤ off r₂ := blockOffset_monotone hk_mono hrr
      omega
    have hshift :=
      norm_sum_block_shift_eq b hb_sub hk0 hk_mono F g hg_mono hg_blk (fun j ↦ b.coord j x)
    have h_proj_eq : ∑ r ∈ F, ∑ j ∈ B r, b.coord j x • b j = b.proj (F.biUnion B) x := by
      have hdisj : Set.PairwiseDisjoint (F : Set ℕ) B := fun r₁ _ r₂ _ hne ↦ by
        change Disjoint (B r₁) (B r₂)
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        simp only [B, Finset.mem_Ico] at hj₁ hj₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : k (r₁ + 1) ≤ k r₂ := hk_mono.monotone hlt
          omega
        · have : k (r₂ + 1) ≤ k r₁ := hk_mono.monotone hlt
          omega
      rw [← Finset.sum_biUnion hdisj, GeneralSchauderBasis.proj_apply]
    rw [hvec_eq, hshift, h_proj_eq]
    exact ((b.proj (F.biUnion B)).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (hb_uncond.norm_proj_le_one _))
  let avgVec : X := ((Fintype.card T : ℝ)⁻¹) • ∑ s : T, vec s
  have havg_le : ‖avgVec‖ ≤ ‖x‖ := by
    calc ‖avgVec‖
        = (Fintype.card T : ℝ)⁻¹ * ‖∑ s : T, vec s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hT_card_pos.le)]
      _ ≤ (Fintype.card T : ℝ)⁻¹ * ∑ s : T, ‖vec s‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hT_card_pos.le)
      _ ≤ (Fintype.card T : ℝ)⁻¹ * ∑ _s : T, ‖x‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hvec_le s)
            (inv_nonneg.2 hT_card_pos.le)
      _ = ‖x‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hT_card_pos.ne', one_mul]
  let W : ℕ → Finset ℕ := fun r ↦ Finset.Ico (off r + (n r - 1)) (off r + (2 * n r - 1))
  have hW_sub : ∀ r, W r ⊆ Finset.Ico (off r) (off (r + 1)) := fun r m hm ↦ by
    simp only [W, Finset.mem_Ico] at hm
    dsimp only [n, off] at hm
    rw [Finset.mem_Ico]
    dsimp only [off]
    rw [blockOffset_succ]
    omega
  have hW_disj : Set.PairwiseDisjoint (F : Set ℕ) W := fun r₁ _ r₂ _ hne ↦ by
    change Disjoint (W r₁) (W r₂)
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := Finset.mem_Ico.1 (hW_sub r₁ hm₁)
    have h2 := Finset.mem_Ico.1 (hW_sub r₂ hm₂)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : off (r₁ + 1) ≤ off r₂ := blockOffset_monotone hk_mono hlt
      omega
    · have : off (r₂ + 1) ≤ off r₁ := blockOffset_monotone hk_mono hlt
      omega
  have hcoord_avg : ∀ (r₀ : F) (m : ℕ), m ∈ W r₀.1 →
      b.coord m avgVec =
        ((n r₀.1 : ℝ) / (2 * n r₀.1 - 1 : ℝ)) *
          ((n r₀.1 : ℝ)⁻¹ * ∑ j ∈ B r₀.1, b.coord j x) := by
    intro r₀ m hm
    have hm_ico := Finset.mem_Ico.1 hm
    let T' := ∀ r : {r : F // r ≠ r₀}, Fin (2 * n r.1.1 - 1)
    let eT : T ≃ Fin (2 * n r₀.1 - 1) × T' :=
      { toFun := fun s ↦ (s r₀, fun r ↦ s r.1)
        invFun := fun p r ↦ if h : r = r₀ then h ▸ p.1 else p.2 ⟨r, h⟩
        left_inv := fun s ↦ funext fun r ↦ by
          dsimp only
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨t, s'⟩ ↦ Prod.ext (by simp) (funext fun ⟨r, hr⟩ ↦ by simp [hr]) }
    have hcard_T : (Fintype.card T : ℝ) = (2 * n r₀.1 - 1 : ℝ) * (Fintype.card T' : ℝ) := by
      have hcard_nat : Fintype.card T = (2 * n r₀.1 - 1) * Fintype.card T' := by
        rw [Fintype.card_congr eT, Fintype.card_prod, Fintype.card_fin]
      have h2n : 1 ≤ 2 * n r₀.1 := by have := hn_pos r₀.1; omega
      have hcast : ((2 * n r₀.1 - 1 : ℕ) : ℝ) = (2 * n r₀.1 - 1 : ℝ) := by
        rw [Nat.cast_sub h2n]; push_cast; rfl
      rw [hcard_nat, Nat.cast_mul, hcast]
    have hcoord_s : ∀ s : T, b.coord m (vec s) =
        ∑ j ∈ B r₀.1, if m = off r₀.1 + (s r₀).1 + (j - k r₀.1) then b.coord j x else 0 := by
      intro s
      dsimp only [vec]
      rw [map_sum, Finset.sum_eq_single r₀]
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        by_cases heq : m = off r₀.1 + (s r₀).1 + (j - k r₀.1)
        · rw [← heq, basis_ortho_eq_same, mul_one]; simp [heq]
        · rw [basis_ortho_eq_of_ne b heq, mul_zero]; simp [heq]
      · intro r _ hne
        rw [map_sum, Finset.sum_eq_zero]
        intro j hj
        have hne_idx : m ≠ off r.1 + (s r).1 + (j - k r.1) := by
          have hm_off := Finset.mem_Ico.1 (hW_sub r₀.1 hm)
          have hj_ico := Finset.mem_Ico.1 hj
          have hs_lt : (s r).1 < 2 * n r.1 - 1 := (s r).2
          have hj_ub : off r.1 + (s r).1 + (j - k r.1) < off (r.1 + 1) := by
            change off r.1 + (s r).1 + (j - k r.1) < off r.1 + 3 * n r.1
            have := hn_pos r.1
            dsimp only [n] at hs_lt ⊢
            omega
          have hne_val : r₀.1 ≠ r.1 := fun h ↦ hne (Subtype.ext h.symm)
          rcases lt_or_gt_of_ne hne_val with hlt | hlt
          · have : off (r₀.1 + 1) ≤ off r.1 := blockOffset_monotone hk_mono hlt
            omega
          · have : off (r.1 + 1) ≤ off r₀.1 := blockOffset_monotone hk_mono hlt
            omega
        rw [map_smul, smul_eq_mul, basis_ortho_eq_of_ne b hne_idx, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
    dsimp only [avgVec]
    rw [map_smul, smul_eq_mul, map_sum]
    simp_rw [hcoord_s]
    have hsum_eT : ∑ s : T,
          ∑ j ∈ B r₀.1, (if m = off r₀.1 + (s r₀).1 + (j - k r₀.1) then b.coord j x else 0) =
        (Fintype.card T' : ℝ) * ∑ j ∈ B r₀.1, b.coord j x := by
      rw [← Equiv.sum_comp eT.symm, Fintype.sum_prod_type_right]
      have heT_r₀ : ∀ s' : T', ∀ t : Fin (2 * n r₀.1 - 1),
          (eT.symm (t, s')) r₀ = t := fun s' t ↦ by simp [eT]
      simp_rw [heT_r₀]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ico := Finset.mem_Ico.1 hj
      have hn0 := hn_pos r₀.1
      have ht_lt : m - off r₀.1 - (j - k r₀.1) < 2 * n r₀.1 - 1 := by
        dsimp only [n] at hm_ico hj_ico ⊢; omega
      let t₀ : Fin (2 * n r₀.1 - 1) := ⟨m - off r₀.1 - (j - k r₀.1), ht_lt⟩
      rw [Finset.sum_eq_single t₀]
      · have heq : m = off r₀.1 + t₀.1 + (j - k r₀.1) := by
          dsimp only [t₀, n] at hm_ico hj_ico ⊢; omega
        simp [heq]
      · intro t _ hne
        have hne_m : m ≠ off r₀.1 + t.1 + (j - k r₀.1) := by
          intro h
          apply hne
          ext
          dsimp only [t₀, n] at hm_ico hj_ico ⊢
          omega
        simp [hne_m]
      · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
    rw [hsum_eT, hcard_T]
    have hT'_pos : (Fintype.card T' : ℝ) ≠ 0 := by
      have : Nonempty T' := ⟨fun r ↦ ⟨0, by have := hn_pos r.1.1; omega⟩⟩
      exact (Nat.cast_pos.2 Fintype.card_pos).ne'
    have h2n_pos : (2 * n r₀.1 - 1 : ℝ) ≠ 0 := by
      have := hn_pos r₀.1
      have : (1 : ℝ) ≤ n r₀.1 := by exact_mod_cast this
      linarith
    have hn_ne : (n r₀.1 : ℝ) ≠ 0 := (Nat.cast_pos.2 (hn_pos r₀.1)).ne'
    rw [mul_inv, ← mul_assoc, mul_assoc _ (Fintype.card T' : ℝ)⁻¹, inv_mul_cancel₀ hT'_pos,
      mul_one]
    field_simp [h2n_pos, hn_ne]
  let avgCoeff : ℕ → ℝ := fun r ↦ (n r : ℝ)⁻¹ * ∑ j ∈ B r, b.coord j x
  let W_all : Finset ℕ := F.biUnion W
  have hproj_W_le : ‖b.proj W_all avgVec‖ ≤ ‖x‖ :=
    ((b.proj W_all).le_opNorm avgVec).trans
      ((mul_le_of_le_one_left (norm_nonneg avgVec) (hb_uncond.norm_proj_le_one W_all)).trans
        havg_le)
  have hhalf_W_le :
      (1 / 2 : ℝ) * ‖∑ r ∈ F, avgCoeff r • ∑ m ∈ W r, b m‖ ≤ ‖b.proj W_all avgVec‖ := by
    have h_lhs : (1 / 2 : ℝ) • ∑ r ∈ F, avgCoeff r • ∑ m ∈ W r, b m =
        ∑ m ∈ W_all, ((1 / 2 : ℝ) * avgCoeff (natBlockIdx (blockOffset_zero k) m)) • b m := by
      rw [Finset.smul_sum, Finset.sum_biUnion hW_disj]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_off := Finset.mem_Ico.1 (hW_sub r hm)
      rw [natBlockIdx_eq_of_mem (blockOffset_zero k) (blockOffset_strictMono hk_mono)
        hm_off.1 hm_off.2]
    have h_rhs : b.proj W_all avgVec =
        ∑ m ∈ W_all, b.coord m avgVec • b m := (GeneralSchauderBasis.proj_apply b W_all avgVec)
    calc (1 / 2 : ℝ) * ‖∑ r ∈ F, avgCoeff r • ∑ m ∈ W r, b m‖
        = ‖(1 / 2 : ℝ) • ∑ r ∈ F, avgCoeff r • ∑ m ∈ W r, b m‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖b.proj W_all avgVec‖ := by
          rw [h_lhs, h_rhs]
          refine hb_uncond.norm_sum_le fun m hm ↦ ?_
          obtain ⟨r, hr, hmr⟩ := Finset.mem_biUnion.1 hm
          have hm_off := Finset.mem_Ico.1 (hW_sub r hmr)
          have hidx := natBlockIdx_eq_of_mem (blockOffset_zero k) (blockOffset_strictMono hk_mono)
            hm_off.1 hm_off.2
          rw [hidx, hcoord_avg ⟨r, hr⟩ m hmr]
          have hn_ge : (1 : ℝ) ≤ n r := by exact_mod_cast hn_pos r
          have hden_pos : (0 : ℝ) < 2 * n r - 1 := by linarith
          have h1_eq : |(1 / 2 : ℝ) * avgCoeff r| = (1 / 2 : ℝ) * |avgCoeff r| := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
          have h2_eq : |((n r : ℝ) / (2 * n r - 1 : ℝ)) * avgCoeff r| =
              ((n r : ℝ) / (2 * n r - 1 : ℝ)) * |avgCoeff r| := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)]
          change |(1 / 2 : ℝ) * avgCoeff r| ≤ |((n r : ℝ) / (2 * n r - 1 : ℝ)) * avgCoeff r|
          rw [h1_eq, h2_eq]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [le_div_iff₀ hden_pos]
          linarith
  have hW_eq_B : ‖∑ r ∈ F, avgCoeff r • ∑ m ∈ W r, b m‖ =
      ‖∑ r ∈ F, avgCoeff r • ∑ j ∈ B r, b j‖ := by
    let g : ℕ → ℕ → ℕ := fun r i ↦ off r + (n r - 1) + i
    have hg_mono : ∀ r ∈ F, ∀ i j : ℕ, i < j → j < n r → g r i < g r j :=
      fun r _ i j hij _ ↦ by dsimp only [g]; omega
    have hg_blk : ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ < r₂ →
        ∀ i < n r₁, ∀ j < n r₂, g r₁ i < g r₂ j := fun r₁ _ r₂ _ hrr i hi j hj ↦ by
      have h1 : g r₁ i < off (r₁ + 1) := by
        change off r₁ + (n r₁ - 1) + i < off r₁ + 3 * n r₁
        have := hn_pos r₁
        omega
      have h2 : off (r₁ + 1) ≤ off r₂ := blockOffset_monotone hk_mono hrr
      have h3 : off r₂ ≤ g r₂ j := by dsimp only [g]; omega
      omega
    have hshift := norm_sum_block_shift_eq b hb_sub hk0 hk_mono F g hg_mono hg_blk
      (fun j ↦ avgCoeff (natBlockIdx hk0 j))
    have h_lhs_eq : ∑ r ∈ F, avgCoeff r • ∑ m ∈ W r, b m =
        ∑ r ∈ F, ∑ j ∈ B r, avgCoeff (natBlockIdx hk0 j) • b (g r (j - k r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.smul_sum]
      have hsum_j : ∑ j ∈ B r, avgCoeff (natBlockIdx hk0 j) • b (g r (j - k r)) =
          ∑ j ∈ B r, avgCoeff r • b (g r (j - k r)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ico := Finset.mem_Ico.1 hj
        rw [natBlockIdx_eq_of_mem hk0 hk_mono hj_ico.1 hj_ico.2]
      rw [hsum_j]
      refine Finset.sum_bij (fun m hm ↦ k r + (m - (off r + (n r - 1)))) ?_ ?_ ?_ ?_
      · intro m hm
        have hm_ico := Finset.mem_Ico.1 hm
        dsimp only [B, n] at hm_ico ⊢
        rw [Finset.mem_Ico]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        have h1 := Finset.mem_Ico.1 hm₁
        have h2 := Finset.mem_Ico.1 hm₂
        omega
      · intro j hj
        have hj_ico := Finset.mem_Ico.1 hj
        refine ⟨off r + (n r - 1) + (j - k r), Finset.mem_Ico.2 ?_, by omega⟩
        dsimp only [n] at hj_ico ⊢
        omega
      · intro m hm
        have hm_ico := Finset.mem_Ico.1 hm
        dsimp only [g, n] at hm_ico ⊢
        congr 2
        omega
    have h_rhs_eq : ∑ r ∈ F, avgCoeff r • ∑ j ∈ B r, b j =
        ∑ r ∈ F, ∑ j ∈ B r, avgCoeff (natBlockIdx hk0 j) • b j := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ico := Finset.mem_Ico.1 hj
      rw [natBlockIdx_eq_of_mem hk0 hk_mono hj_ico.1 hj_ico.2]
    rw [h_lhs_eq, h_rhs_eq, hshift]
  have h_le : (1 / 2 : ℝ) * ‖∑ r ∈ F, avgCoeff r • ∑ j ∈ B r, b j‖ ≤ ‖x‖ :=
    hW_eq_B ▸ hhalf_W_le.trans hproj_W_le
  have h_eq : ∑ r ∈ F, ((k (r + 1) - k r : ℝ)⁻¹ * ∑ j ∈ B r, b.coord j x) • ∑ j ∈ B r, b j =
      ∑ r ∈ F, avgCoeff r • ∑ j ∈ B r, b j :=
    Finset.sum_congr rfl fun r _ ↦ by dsimp only [avgCoeff]; rw [hn_cast r]
  rw [h_eq]
  linarith

private noncomputable def blockAvgTerm (b : UnconditionalSchauderBasis ℕ ℝ X)
    (k : ℕ → ℕ) (r : ℕ) : X →L[ℝ] X :=
  let B := Finset.Ico (k r) (k (r + 1))
  let φ : X →L[ℝ] ℝ := ((k (r + 1) - k r : ℝ)⁻¹) • ∑ j ∈ B, b.coord j
  φ.smulRight (∑ j ∈ B, b j)

omit [CompleteSpace X] in
private lemma blockAvgTerm_apply (b : UnconditionalSchauderBasis ℕ ℝ X)
    (k : ℕ → ℕ) (r : ℕ) (x : X) :
    blockAvgTerm b k r x =
      ((k (r + 1) - k r : ℝ)⁻¹ * ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j x) •
        ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j := by
  simp [blockAvgTerm, ContinuousLinearMap.smulRight_apply]

private lemma summable_blockAvgTerm (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k) (x : X) :
    Summable fun r : ℕ ↦ blockAvgTerm b k r x := by
  classical
  let B : ℕ → Finset ℕ := fun r ↦ Finset.Ico (k r) (k (r + 1))
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  have htend : Tendsto (fun S : Finset ℕ ↦ b.proj S x) atTop (𝓝 x) := by
    simpa [SummationFilter.unconditional_filter] using b.tendsto_proj x
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨S₀, hS₀⟩ := htend (ε / 2) (half_pos hε)
  let A₀ : Finset ℕ := S₀.image (natBlockIdx hk0)
  let S : Finset ℕ := A₀.biUnion B
  have hS₀_sub : S₀ ⊆ S := fun j hj ↦ by
    have hj_spec := natBlockIdx_spec hk0 hk_mono j
    exact Finset.mem_biUnion.2 ⟨natBlockIdx hk0 j, Finset.mem_image_of_mem _ hj,
      Finset.mem_Ico.2 hj_spec⟩
  have hx_diff : ‖x - b.proj S x‖ < ε / 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hS₀ S hS₀_sub
  refine ⟨A₀, fun F hF ↦ ?_⟩
  have hF_eq : ∑ r ∈ F, blockAvgTerm b k r x = ∑ r ∈ F, blockAvgTerm b k r (x - b.proj S x) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [blockAvgTerm_apply]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_sub]
    have hj_not : j ∉ S := fun hjS ↦ by
      obtain ⟨r', hr', hjr'⟩ := Finset.mem_biUnion.1 hjS
      have hj1 := Finset.mem_Ico.1 hj
      have hj2 := Finset.mem_Ico.1 hjr'
      have hrr : r = r' := by
        rw [← natBlockIdx_eq_of_mem hk0 hk_mono hj1.1 hj1.2,
          natBlockIdx_eq_of_mem hk0 hk_mono hj2.1 hj2.2]
      exact Finset.disjoint_left.1 hF hr (hrr ▸ hr')
    have hzero : b.coord j (b.proj S x) = 0 := by
      rw [GeneralSchauderBasis.proj_apply, map_sum, Finset.sum_eq_zero]
      intro m hm
      have hne : j ≠ m := fun h ↦ hj_not (h ▸ hm)
      rw [map_smul, basis_ortho_eq_of_ne b hne, smul_zero]
    rw [hzero, sub_zero]
  rw [hF_eq]
  simp_rw [blockAvgTerm_apply]
  exact (avgVec_bound b hb_uncond hb_sub hk0 hk_mono F (x - b.proj S x)).trans_lt (by linarith)

/-- The block-averaging continuous linear projection onto the closed span of constant-coefficient
blocks `∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j` for a `1`-unconditional `1`-subsymmetric basis
`b` (`[LT77]` Proposition 3.a.4). -/
noncomputable def blockAvgProj (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' r : ℕ, blockAvgTerm b k r x
      map_add' := fun x y ↦ by
        simp_rw [map_add]
        exact (summable_blockAvgTerm b hb_uncond hb_sub hk0 hk_mono x).tsum_add
          (summable_blockAvgTerm b hb_uncond hb_sub hk0 hk_mono y)
      map_smul' := fun c x ↦ by
        simp_rw [map_smul]
        have hs := (summable_blockAvgTerm b hb_uncond hb_sub hk0 hk_mono x).hasSum.const_smul c
        exact hs.tsum_eq }
    2
    fun x ↦ by
      have htend : Tendsto (fun F : Finset ℕ ↦ ‖∑ r ∈ F, blockAvgTerm b k r x‖) atTop
          (𝓝 ‖∑' r : ℕ, blockAvgTerm b k r x‖) := by
        simpa [HasSum, SummationFilter.unconditional_filter] using
          (summable_blockAvgTerm b hb_uncond hb_sub hk0 hk_mono x).hasSum.norm
      exact le_of_tendsto htend (Eventually.of_forall fun F ↦ by
        simp_rw [blockAvgTerm_apply]
        exact avgVec_bound b hb_uncond hb_sub hk0 hk_mono F x)

theorem blockAvgProj_apply (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k) (x : X) :
    blockAvgProj b hb_uncond hb_sub hk0 hk_mono x =
      ∑' r : ℕ, ((k (r + 1) - k r : ℝ)⁻¹ *
          ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j x) •
        ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j := by
  change ∑' r : ℕ, blockAvgTerm b k r x = _
  simp_rw [blockAvgTerm_apply]

theorem norm_blockAvgProj_le_two (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k) :
    ‖blockAvgProj b hb_uncond hb_sub hk0 hk_mono‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private lemma coord_blockAvgProj (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k) (x : X) (j : ℕ) :
    b.coord j (blockAvgProj b hb_uncond hb_sub hk0 hk_mono x) =
      (k (natBlockIdx hk0 j + 1) - k (natBlockIdx hk0 j) : ℝ)⁻¹ *
        ∑ m ∈ Finset.Ico (k (natBlockIdx hk0 j)) (k (natBlockIdx hk0 j + 1)), b.coord m x := by
  let P := blockAvgProj b hb_uncond hb_sub hk0 hk_mono
  have hP : P x = ∑' r : ℕ, blockAvgTerm b k r x := rfl
  have hsum := summable_blockAvgTerm b hb_uncond hb_sub hk0 hk_mono x
  have hcoord : b.coord j (P x) = ∑' r : ℕ, b.coord j (blockAvgTerm b k r x) := by
    rw [hP]
    exact (b.coord j).map_tsum hsum
  rw [hcoord, tsum_eq_single (natBlockIdx hk0 j)]
  · rw [blockAvgTerm_apply, map_smul, smul_eq_mul, map_sum]
    have hj_mem : j ∈ Finset.Ico (k (natBlockIdx hk0 j)) (k (natBlockIdx hk0 j + 1)) :=
      Finset.mem_Ico.2 (natBlockIdx_spec hk0 hk_mono j)
    have h_sum_b : ∑ m ∈ Finset.Ico (k (natBlockIdx hk0 j)) (k (natBlockIdx hk0 j + 1)),
        b.coord j (b m) = 1 := by
      rw [Finset.sum_eq_single j]
      · exact basis_ortho_eq_same b j
      · intro m _ hmj
        exact basis_ortho_eq_of_ne b (Ne.symm hmj)
      · intro hnot; exact absurd hj_mem hnot
    rw [h_sum_b, mul_one]
  · intro r hr
    rw [blockAvgTerm_apply, map_smul, smul_eq_mul, map_sum]
    have h_sum_b : ∑ m ∈ Finset.Ico (k r) (k (r + 1)), b.coord j (b m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_ico := Finset.mem_Ico.1 hm
      have hne : j ≠ m := fun h ↦ by
        subst h
        exact hr (natBlockIdx_eq_of_mem hk0 hk_mono hm_ico.1 hm_ico.2).symm
      exact basis_ortho_eq_of_ne b hne
    rw [h_sum_b, mul_zero]

theorem blockAvgProj_idempotent (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k) (x : X) :
    blockAvgProj b hb_uncond hb_sub hk0 hk_mono
      (blockAvgProj b hb_uncond hb_sub hk0 hk_mono x) =
        blockAvgProj b hb_uncond hb_sub hk0 hk_mono x := by
  let P := blockAvgProj b hb_uncond hb_sub hk0 hk_mono
  change ∑' r : ℕ, blockAvgTerm b k r (P x) = ∑' r : ℕ, blockAvgTerm b k r x
  congr 1; ext r
  rw [blockAvgTerm_apply, blockAvgTerm_apply]
  congr 2
  have h_sum : ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j (P x) =
      ∑ _j ∈ Finset.Ico (k r) (k (r + 1)),
        ((k (r + 1) - k r : ℝ)⁻¹ * ∑ m ∈ Finset.Ico (k r) (k (r + 1)), b.coord m x) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ico := Finset.mem_Ico.1 hj
    rw [coord_blockAvgProj b hb_uncond hb_sub hk0 hk_mono x j,
      natBlockIdx_eq_of_mem hk0 hk_mono hj_ico.1 hj_ico.2]
  rw [h_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hk_le : k r ≤ k (r + 1) := (hk_mono (Nat.lt_succ_self r)).le
  have hk_lt : k r < k (r + 1) := hk_mono (Nat.lt_succ_self r)
  have hcast : ((k (r + 1) - k r : ℕ) : ℝ) = (k (r + 1) - k r : ℝ) := by
    rw [Nat.cast_sub hk_le]
  have hne : (k (r + 1) - k r : ℝ) ≠ 0 := by
    have : (k r : ℝ) < k (r + 1) := by exact_mod_cast hk_lt
    linarith
  rw [hcast, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem blockAvgProj_mem_closure (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k)
    (c : ℕ → ℝ) (hc : ∀ r, c r ≠ 0) (x : X) :
    blockAvgProj b hb_uncond hb_sub hk0 hk_mono x ∈
      (Submodule.span ℝ (Set.range fun r ↦
        c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j)).topologicalClosure := by
  let S := Submodule.span ℝ (Set.range fun r ↦ c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j)
  have hterm : ∀ r : ℕ, blockAvgTerm b k r x ∈ S.topologicalClosure := fun r ↦ by
    apply S.le_topologicalClosure
    have hgen : c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j ∈ S :=
      Submodule.subset_span ⟨r, rfl⟩
    have hsmul : ((c r)⁻¹ * ((k (r + 1) - k r : ℝ)⁻¹ *
        ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j x)) •
          (c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j) ∈ S := S.smul_mem _ hgen
    have hcancel : ((c r)⁻¹ * ((k (r + 1) - k r : ℝ)⁻¹ *
        ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j x)) * c r =
        (k (r + 1) - k r : ℝ)⁻¹ * ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b.coord j x := by
      field_simp [hc r]
    rwa [smul_smul, hcancel, ← blockAvgTerm_apply] at hsmul
  have hpart : ∀ F : Finset ℕ, ∑ r ∈ F, blockAvgTerm b k r x ∈ S.topologicalClosure :=
    fun F ↦ S.topologicalClosure.sum_mem fun r _ ↦ hterm r
  have hsum := summable_blockAvgTerm b hb_uncond hb_sub hk0 hk_mono x
  have hP : blockAvgProj b hb_uncond hb_sub hk0 hk_mono x = ∑' r : ℕ, blockAvgTerm b k r x := rfl
  have htend : Tendsto (fun F : Finset ℕ ↦ ∑ r ∈ F, blockAvgTerm b k r x) atTop
      (𝓝 (blockAvgProj b hb_uncond hb_sub hk0 hk_mono x)) := by
    rw [hP]
    simpa [HasSum, SummationFilter.unconditional_filter] using hsum.hasSum
  exact S.isClosed_topologicalClosure.mem_of_tendsto htend (Eventually.of_forall hpart)

theorem blockAvgProj_eq_self_of_mem (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k)
    (c : ℕ → ℝ) {x : X}
    (hx : x ∈ (Submodule.span ℝ (Set.range fun r ↦
        c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j)).topologicalClosure) :
    blockAvgProj b hb_uncond hb_sub hk0 hk_mono x = x := by
  let P := blockAvgProj b hb_uncond hb_sub hk0 hk_mono
  let S := Submodule.span ℝ (Set.range fun r ↦ c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j)
  have hgen : ∀ r : ℕ, P (c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j) =
      c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j := fun r ↦ by
    change ∑' m : ℕ, blockAvgTerm b k m (c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j) = _
    rw [tsum_eq_single r]
    · rw [blockAvgTerm_apply]
      have h_sum : ∑ j ∈ Finset.Ico (k r) (k (r + 1)),
          b.coord j (c r • ∑ m ∈ Finset.Ico (k r) (k (r + 1)), b m) =
          (k (r + 1) - k r : ℝ) * c r := by
        have h_each : ∀ j ∈ Finset.Ico (k r) (k (r + 1)),
            b.coord j (c r • ∑ m ∈ Finset.Ico (k r) (k (r + 1)), b m) = c r := fun j hj ↦ by
          rw [map_smul, smul_eq_mul, map_sum, Finset.sum_eq_single j]
          · rw [basis_ortho_eq_same, mul_one]
          · intro m _ hmj
            exact basis_ortho_eq_of_ne b (Ne.symm hmj)
          · intro hnot; exact absurd hj hnot
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub (hk_mono (Nat.lt_add_one r)).le]
      have hne : (k (r + 1) - k r : ℝ) ≠ 0 := by
        have : (k r : ℝ) < k (r + 1) := by exact_mod_cast hk_mono (Nat.lt_add_one r)
        linarith
      rw [h_sum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    · intro m hm
      rw [blockAvgTerm_apply]
      have h_sum : ∑ j ∈ Finset.Ico (k m) (k (m + 1)),
          b.coord j (c r • ∑ t ∈ Finset.Ico (k r) (k (r + 1)), b t) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [map_smul, smul_eq_mul, map_sum, Finset.sum_eq_zero, mul_zero]
        intro t ht
        have hj_ico := Finset.mem_Ico.1 hj
        have ht_ico := Finset.mem_Ico.1 ht
        have hne : j ≠ t := fun h ↦ by
          subst h
          exact hm (by
            rw [← natBlockIdx_eq_of_mem hk0 hk_mono hj_ico.1 hj_ico.2,
              natBlockIdx_eq_of_mem hk0 hk_mono ht_ico.1 ht_ico.2])
        exact basis_ortho_eq_of_ne b hne
      rw [h_sum, mul_zero, zero_smul]
  have hS : S ≤ LinearMap.eqLocus (P : X →ₗ[ℝ] X) LinearMap.id := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact hgen r
  have hclosed : IsClosed {y : X | P y = y} := isClosed_eq P.continuous continuous_id
  have hsub : S.topologicalClosure ≤ LinearMap.eqLocus (P : X →ₗ[ℝ] X) LinearMap.id :=
    S.topologicalClosure_minimal hS hclosed
  exact hsub hx

theorem closedComplemented_constCoeffBlockSpan (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb_uncond : IsOneUnconditional b) (hb_sub : IsOneSubsymmetric b)
    {k : ℕ → ℕ} (hk0 : k 0 = 0) (hk_mono : StrictMono k)
    (c : ℕ → ℝ) (hc : ∀ r, c r ≠ 0) :
    (Submodule.span ℝ (Set.range fun r ↦
      c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j)).topologicalClosure.ClosedComplemented := by
  let P := blockAvgProj b hb_uncond hb_sub hk0 hk_mono
  let M := (Submodule.span ℝ (Set.range fun r ↦
    c r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b j)).topologicalClosure
  let f₁ : M →L[ℝ] X := M.subtypeL
  let f₂ : X →L[ℝ] M :=
    P.codRestrict M (fun x ↦ blockAvgProj_mem_closure b hb_uncond hb_sub hk0 hk_mono c hc x)
  have hleft : Function.LeftInverse f₂ f₁ := fun y ↦
    Subtype.ext (blockAvgProj_eq_self_of_mem b hb_uncond hb_sub hk0 hk_mono c y.2)
  have hr : (↑f₁ : M →ₗ[ℝ] X).range = M := M.range_subtype
  change M.ClosedComplemented
  rw [← hr]
  exact ContinuousLinearMap.closedComplemented_range_of_leftInverse f₁ f₂ hleft

end BlockAveragingProjection

end Papers.arxiv_1903_04009
