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

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonRigidity
public import Papers.arxiv_1903_04009.FunctionSpaces
public import TauCeti.Analysis.Normed.Module.Bases.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

/-!
# Sequence Bases as Function Spaces on $(\mathbb{N}, \mathrm{count})$

Formalization of the sequence-space correspondence in Section 2 of Ben Wallis,
*"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean
axioms (uniform permutation/subsymmetry constants appear in `SequenceUniformBounds.lean`,
Propositions 2.7 and 2.8 appear in `SequenceSymmetry.lean`, and `[LT77]` Proposition 3.a.4 appears
in `SequenceBlockProj.lean`):

- **Unconditional, symmetric, and subsymmetric basis predicates**: `IsOneUnconditional`,
  `IsOneSymmetric`, `IsOneSubsymmetric`, series extensions under `IsOneUnconditional`,
  `IsOneSymmetric`, and `IsOneSubsymmetric`, and links to `UnconditionalSchauderBasis.IsSymmetric`
  and `NormedSpace.IsSubsymmetricSeq ℝ b`.
- **Function-norm representation (`Remark 2.2`)**: `seqFunctionNorm b hb` on `(ℕ, Measure.count)`
  and the canonical linear isometry equivalence `seqFunctionSpaceEquiv` from
  `FunctionSpace (seqFunctionNorm b hb)` onto `X`.
-/

public section

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Auxiliary Counting-Measure, Finite-Permutation, and Block-Indexing Helpers -/

private lemma measurePreserving_perm_count (π : Equiv.Perm ℕ) :
    MeasurePreserving π (Measure.count : Measure ℕ) (Measure.count : Measure ℕ) := by
  refine ⟨fun s _ ↦ (π ⁻¹' s).to_countable.measurableSet, Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.map_apply (fun t _ ↦ (π ⁻¹' t).to_countable.measurableSet)
    MeasurableSet.of_discrete, ← π.image_symm_eq_preimage,
    Measure.count_injective_image π.symm.injective s]

/-- Any permutation `π : Equiv.Perm ℕ` induces a measure-isomorphism of `(ℕ, Measure.count)`. -/
def permMeasureIsoCount (π : Equiv.Perm ℕ) :
    MeasureIso (Measure.count : Measure ℕ) (Measure.count : Measure ℕ) where
  toEquiv := π
  measurePreserving_toFun := measurePreserving_perm_count π
  measurePreserving_symm := measurePreserving_perm_count π.symm

@[simp] theorem permMeasureIsoCount_apply (π : Equiv.Perm ℕ) (n : ℕ) :
    permMeasureIsoCount π n = π n := by
  unfold permMeasureIsoCount; rfl

@[simp] theorem permMeasureIsoCount_symm (π : Equiv.Perm ℕ) :
    (permMeasureIsoCount π).symm = permMeasureIsoCount π.symm := by
  unfold permMeasureIsoCount; rfl

private lemma measurePreserving_strictMono_comap_count {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MeasurePreserving (Equiv.ofInjective φ hφ.injective) (Measure.count : Measure ℕ)
      ((Measure.count : Measure ℕ).comap Subtype.val : Measure (Set.range φ)) := by
  let e : ℕ ≃ Set.range φ := Equiv.ofInjective φ hφ.injective
  refine ⟨fun s _ ↦ (e ⁻¹' s).to_countable.measurableSet, Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.map_apply (fun t _ ↦ (e ⁻¹' t).to_countable.measurableSet)
      MeasurableSet.of_discrete,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t _ ↦ (Subtype.val '' t).to_countable.measurableSet) _ MeasurableSet.of_discrete,
    ← e.image_symm_eq_preimage, Measure.count_injective_image e.symm.injective s,
    Measure.count_injective_image Subtype.val_injective s]

private lemma measurePreserving_strictMono_comap_count_symm {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MeasurePreserving (Equiv.ofInjective φ hφ.injective).symm
      ((Measure.count : Measure ℕ).comap Subtype.val : Measure (Set.range φ))
      (Measure.count : Measure ℕ) := by
  let e : ℕ ≃ Set.range φ := Equiv.ofInjective φ hφ.injective
  refine ⟨fun s _ ↦ (e.symm ⁻¹' s).to_countable.measurableSet, Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.map_apply (fun t _ ↦ (e.symm ⁻¹' t).to_countable.measurableSet)
      MeasurableSet.of_discrete,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t _ ↦ (Subtype.val '' t).to_countable.measurableSet) _ MeasurableSet.of_discrete,
    ← Equiv.image_symm_eq_preimage e.symm s, Equiv.symm_symm,
    Measure.count_injective_image Subtype.val_injective (e '' s),
    Measure.count_injective_image e.injective s]

/-- Any strictly increasing sequence `φ : ℕ → ℕ` induces an $\mathbb{MO}$-isomorphism from
`(ℕ, Measure.count)` onto `(Set.range φ, Measure.count.comap Subtype.val)`. -/
noncomputable def strictMonoMOIsoCount {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MOIso (Measure.count : Measure ℕ)
      ((Measure.count : Measure ℕ).comap Subtype.val : Measure (Set.range φ)) where
  toEquiv := Equiv.ofInjective φ hφ.injective
  measurePreserving_toFun := measurePreserving_strictMono_comap_count hφ
  measurePreserving_symm := measurePreserving_strictMono_comap_count_symm hφ
  strictMono_toFun := fun _ _ hab ↦ Subtype.mk_lt_mk.2 (hφ hab)

@[simp] theorem strictMonoMOIsoCount_apply {φ : ℕ → ℕ} (hφ : StrictMono φ) (k : ℕ) :
    ((strictMonoMOIsoCount hφ k : Set.range φ) : ℕ) = φ k := by
  unfold strictMonoMOIsoCount
  exact congrArg Subtype.val (Equiv.ofInjective_apply φ hφ.injective k)

private lemma tendsto_zero_of_summable_basis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {b : UnconditionalSchauderBasis ℕ ℝ X} {c : ℕ → ℝ}
    (hc : Summable fun i => c i • b i) {δ : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) :
    Tendsto c atTop (𝓝 0) := by
  have htend : Tendsto (fun i => c i • b i) atTop (𝓝 0) :=
    hc.tendsto_cofinite_zero.mono_left Nat.cofinite_eq_atTop.symm.le
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend (ε * δ) (mul_pos hε hδ)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs] at h1
  rw [Real.dist_eq, sub_zero, ← mul_lt_mul_iff_left₀ hδ]
  exact (mul_le_mul_of_nonneg_left (hlow n) (abs_nonneg _)).trans_lt h1

/-- Extend an injective map `f` on a finite set `s : Finset ℕ` to a global permutation
`π : Equiv.Perm ℕ` supported inside `s ∪ s.image f`. -/
theorem exists_perm_support_subset {s : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f s) :
    ∃ π : Equiv.Perm ℕ, (∀ i ∈ s, π i = f i) ∧ ∀ i ∉ s ∪ s.image f, π i = i := by
  classical
  let U : Finset ℕ := s ∪ s.image f
  have hcard_diff : (U \ s).card = (U \ s.image f).card := by
    rw [Finset.card_sdiff_of_subset Finset.subset_union_left,
      Finset.card_sdiff_of_subset Finset.subset_union_right, Finset.card_image_of_injOn hf]
  let eOut : ↥(U \ s) ≃ ↥(U \ s.image f) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_diff])
  let eIn : ↥s ≃ ↥(s.image f) :=
    { toFun := fun x => ⟨f x.1, Finset.mem_image_of_mem f x.2⟩
      invFun := fun y => ⟨Classical.choose (Finset.mem_image.1 y.2),
        (Classical.choose_spec (Finset.mem_image.1 y.2)).1⟩
      left_inv := fun x => Subtype.ext <| hf (Classical.choose_spec
        (Finset.mem_image.1 (Finset.mem_image_of_mem f x.2))).1 x.2
        (Classical.choose_spec (Finset.mem_image.1 (Finset.mem_image_of_mem f x.2))).2
      right_inv := fun y => Subtype.ext (Classical.choose_spec (Finset.mem_image.1 y.2)).2 }
  let fwd : ℕ → ℕ := fun n =>
    if h1 : n ∈ s then (eIn ⟨n, h1⟩).1 else if h2 : n ∈ U \ s then (eOut ⟨n, h2⟩).1 else n
  let bwd : ℕ → ℕ := fun m =>
    if h1 : m ∈ s.image f then (eIn.symm ⟨m, h1⟩).1
    else if h2 : m ∈ U \ s.image f then (eOut.symm ⟨m, h2⟩).1 else m
  have hleft : LeftInverse bwd fwd := fun n => by
    by_cases hn1 : n ∈ s
    · have hfn : fwd n = (eIn ⟨n, hn1⟩).1 := by dsimp only [fwd]; simp only [hn1, ↓reduceDIte]
      have hmem : (eIn ⟨n, hn1⟩).1 ∈ s.image f := (eIn ⟨n, hn1⟩).2
      rw [hfn]; dsimp only [bwd]; simp only [hmem, ↓reduceDIte]
      exact congrArg Subtype.val (eIn.left_inv ⟨n, hn1⟩)
    · by_cases hn2 : n ∈ U \ s
      · have hfn : fwd n = (eOut ⟨n, hn2⟩).1 := by
          dsimp only [fwd]; simp only [hn1, hn2, ↓reduceDIte]
        have hmem2 : (eOut ⟨n, hn2⟩).1 ∈ U \ s.image f := (eOut ⟨n, hn2⟩).2
        have hnot1 : (eOut ⟨n, hn2⟩).1 ∉ s.image f := (Finset.mem_sdiff.1 hmem2).2
        rw [hfn]; dsimp only [bwd]; simp only [hnot1, hmem2, ↓reduceDIte]
        exact congrArg Subtype.val (eOut.left_inv ⟨n, hn2⟩)
      · have hnU : n ∉ U := fun hU ↦ hn2 (Finset.mem_sdiff.2 ⟨hU, hn1⟩)
        have hnot1 : n ∉ s.image f := fun h ↦ hnU (Finset.mem_union_right _ h)
        have hnot2 : n ∉ U \ s.image f := fun h ↦ hnU (Finset.mem_sdiff.1 h).1
        have hfn : fwd n = n := by dsimp only [fwd]; simp only [hn1, hn2, ↓reduceDIte]
        rw [hfn]; dsimp only [bwd]; simp only [hnot1, hnot2, ↓reduceDIte]
  have hright : RightInverse bwd fwd := fun m => by
    by_cases hm1 : m ∈ s.image f
    · have hbm : bwd m = (eIn.symm ⟨m, hm1⟩).1 := by dsimp only [bwd]; simp only [hm1, ↓reduceDIte]
      have hmem : (eIn.symm ⟨m, hm1⟩).1 ∈ s := (eIn.symm ⟨m, hm1⟩).2
      rw [hbm]; dsimp only [fwd]; simp only [hmem, ↓reduceDIte]
      exact congrArg Subtype.val (eIn.right_inv ⟨m, hm1⟩)
    · by_cases hm2 : m ∈ U \ s.image f
      · have hbm : bwd m = (eOut.symm ⟨m, hm2⟩).1 := by
          dsimp only [bwd]; simp only [hm1, hm2, ↓reduceDIte]
        have hmem2 : (eOut.symm ⟨m, hm2⟩).1 ∈ U \ s := (eOut.symm ⟨m, hm2⟩).2
        have hnot1 : (eOut.symm ⟨m, hm2⟩).1 ∉ s := (Finset.mem_sdiff.1 hmem2).2
        rw [hbm]; dsimp only [fwd]; simp only [hnot1, hmem2, ↓reduceDIte]
        exact congrArg Subtype.val (eOut.right_inv ⟨m, hm2⟩)
      · have hmU : m ∉ U := fun hU ↦ hm2 (Finset.mem_sdiff.2 ⟨hU, hm1⟩)
        have hnot1 : m ∉ s := fun h ↦ hmU (Finset.mem_union_left _ h)
        have hnot2 : m ∉ U \ s := fun h ↦ hmU (Finset.mem_sdiff.1 h).1
        have hbm : bwd m = m := by dsimp only [bwd]; simp only [hm1, hm2, ↓reduceDIte]
        rw [hbm]; dsimp only [fwd]; simp only [hnot1, hnot2, ↓reduceDIte]
  refine ⟨⟨fwd, bwd, hleft, hright⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · change fwd i = f i; simp [fwd, hi, eIn]
  · change fwd i = i
    have hi1 : i ∉ s := fun h ↦ hi (Finset.mem_union_left _ h)
    have hi2 : i ∉ U \ s := fun h ↦ hi (Finset.mem_sdiff.1 h).1
    dsimp only [fwd]; simp only [hi1, hi2, ↓reduceDIte]

/-- Block index `r` such that `m r ≤ k < m (r + 1)` for a strictly increasing sequence `m` with
`m 0 = 0`. -/
def natBlockIdx {m : ℕ → ℕ} (hm0 : m 0 = 0) (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter (fun n ↦ m n ≤ k)).max'
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos k), hm0.le.trans (Nat.zero_le k)⟩⟩

theorem natBlockIdx_spec {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) (k : ℕ) :
    m (natBlockIdx hm0 k) ≤ k ∧ k < m (natBlockIdx hm0 k + 1) := by
  have hmem := Finset.max'_mem ((Finset.range (k + 1)).filter (fun n ↦ m n ≤ k))
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos k), hm0.le.trans (Nat.zero_le k)⟩⟩
  refine ⟨(Finset.mem_filter.1 hmem).2, ?_⟩
  by_contra hle
  have hmk : m (natBlockIdx hm0 k + 1) ≤ k := not_lt.1 hle
  have h1 : natBlockIdx hm0 k + 1 ≤ m (natBlockIdx hm0 k + 1) := hm.id_le (natBlockIdx hm0 k + 1)
  have hmem' : natBlockIdx hm0 k + 1 ∈ (Finset.range (k + 1)).filter (fun n ↦ m n ≤ k) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (h1.trans hmk)), hmk⟩
  have hle' : natBlockIdx hm0 k + 1 ≤ natBlockIdx hm0 k := Finset.le_max' _ _ hmem'
  omega

theorem natBlockIdx_eq_of_mem {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) {n k : ℕ}
    (h1 : m n ≤ k) (h2 : k < m (n + 1)) : natBlockIdx hm0 k = n := by
  obtain ⟨hb1, hb2⟩ := natBlockIdx_spec hm0 hm k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : m (natBlockIdx hm0 k + 1) ≤ m n := hm.monotone (by omega : natBlockIdx hm0 k + 1 ≤ n)
    omega
  · have hle : m (n + 1) ≤ m (natBlockIdx hm0 k) :=
      hm.monotone (by omega : n + 1 ≤ natBlockIdx hm0 k)
    omega

/-! ### `1`-Unconditional, `1`-Symmetric, and `1`-Subsymmetric Bases -/

section BasisPredicates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real `ℕ`-indexed unconditional Schauder basis `b` is **`1`-unconditional** if finite
linear combinations satisfy `‖∑ i ∈ A, a i • b i‖ ≤ ‖∑ i ∈ A, c i • b i‖` whenever
`|a i| ≤ |c i|` for all `i ∈ A`. -/
def IsOneUnconditional (b : UnconditionalSchauderBasis ℕ ℝ X) : Prop :=
  ∀ (A : Finset ℕ) (a c : ℕ → ℝ), (∀ i ∈ A, |a i| ≤ |c i|) →
    ‖∑ i ∈ A, a i • b i‖ ≤ ‖∑ i ∈ A, c i • b i‖

theorem isOneUnconditional_def (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsOneUnconditional b =
      (∀ (A : Finset ℕ) (a c : ℕ → ℝ), (∀ i ∈ A, |a i| ≤ |c i|) →
        ‖∑ i ∈ A, a i • b i‖ ≤ ‖∑ i ∈ A, c i • b i‖) := by
  unfold IsOneUnconditional; rfl

@[simp] theorem isOneUnconditional_iff (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsOneUnconditional b ↔
      ∀ (A : Finset ℕ) (a c : ℕ → ℝ), (∀ i ∈ A, |a i| ≤ |c i|) →
        ‖∑ i ∈ A, a i • b i‖ ≤ ‖∑ i ∈ A, c i • b i‖ := Iff.rfl

theorem IsOneUnconditional.norm_sum_le {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {A : Finset ℕ} {a c : ℕ → ℝ} (h : ∀ i ∈ A, |a i| ≤ |c i|) :
    ‖∑ i ∈ A, a i • b i‖ ≤ ‖∑ i ∈ A, c i • b i‖ :=
  hb A a c h

theorem IsOneUnconditional.norm_sum_subset_le {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {B A : Finset ℕ} (hBA : B ⊆ A) (a : ℕ → ℝ) :
    ‖∑ i ∈ B, a i • b i‖ ≤ ‖∑ i ∈ A, a i • b i‖ := by
  classical
  have h_eq : ∑ i ∈ B, a i • b i = ∑ i ∈ A, (if i ∈ B then a i else 0) • b i := by
    simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hBA]
  rw [h_eq]
  exact hb.norm_sum_le fun i _ ↦ by split_ifs <;> simp

theorem IsOneUnconditional.norm_sum_abs {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) (A : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ A, |a i| • b i‖ = ‖∑ i ∈ A, a i • b i‖ :=
  le_antisymm
    (hb.norm_sum_le fun i _ => by rw [abs_abs])
    (hb.norm_sum_le fun i _ => by rw [abs_abs])

theorem IsOneUnconditional.reindex {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) (e : ℕ ≃ ℕ) : IsOneUnconditional (b.reindex e) := by
  classical
  intro A a c hac
  have h_eq : ∀ u : ℕ → ℝ, ∑ i ∈ A, u i • (b.reindex e) i =
      ∑ j ∈ A.image e.symm, u (e j) • b j := fun u ↦ by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [UnconditionalSchauderBasis.coe_reindex]
  rw [h_eq a, h_eq c]
  refine hb.norm_sum_le fun j hj ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
  simpa using hac i hi

/-- Every finite coordinate projection of a `1`-unconditional basis has operator norm `≤ 1`. -/
theorem IsOneUnconditional.norm_proj_le_one {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) (A : Finset ℕ) : ‖b.proj A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have htend : Tendsto (fun B : Finset ℕ => ‖b.proj B x‖) atTop (𝓝 ‖x‖) := by
    simpa [SummationFilter.unconditional_filter] using (b.tendsto_proj x).norm
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.eventually_atTop.2 ⟨A, ?_⟩)
  intro B hAB
  simp only [GeneralSchauderBasis.proj_apply]
  exact hb.norm_sum_subset_le hAB (fun i ↦ b.coord i x)

/-- Every `1`-unconditional basis of a real Banach space has unit projection constant
`UnconditionalSchauderBasis.nnnormProjBound b = 1`. -/
theorem IsOneUnconditional.nnnormProjBound_eq_one [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneUnconditional b) :
    UnconditionalSchauderBasis.nnNormProjBound b = 1 := by
  refine le_antisymm (ciSup_le fun A ↦ by exact_mod_cast hb.norm_proj_le_one A) ?_
  have h0 : ‖b 0‖ ≤ ‖b.proj ({0} : Finset ℕ)‖ * ‖b 0‖ := by
    have hproj : b.proj ({0} : Finset ℕ) (b 0) = b 0 := by
      rw [GeneralSchauderBasis.proj_apply, Finset.sum_singleton, b.ortho]; simp
    simpa only [hproj] using (b.proj ({0} : Finset ℕ)).le_opNorm (b 0)
  have h1 : (1 : ℝ) ≤ ‖b.proj ({0} : Finset ℕ)‖ :=
    (mul_le_mul_iff_left₀ (b.norm_pos 0)).1 (by simpa only [one_mul] using h0)
  have h1' : (1 : ℝ≥0) ≤ ‖b.proj ({0} : Finset ℕ)‖₊ := by exact_mod_cast h1
  exact h1'.trans (UnconditionalSchauderBasis.nnNorm_proj_le_nnNormProjBound b {0})

theorem IsOneUnconditional.summable_of_abs_le [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneUnconditional b) {a c : ℕ → ℝ}
    (hac : ∀ i, |a i| ≤ |c i|) (hc : Summable fun i => c i • b i) :
    Summable fun i => a i • b i := by
  refine summable_iff_vanishing_norm.2 fun ε hε => ?_
  obtain ⟨A₀, hA₀⟩ := summable_iff_vanishing_norm.1 hc ε hε
  exact ⟨A₀, fun B hB => (hb.norm_sum_le fun i _ => hac i).trans_lt (hA₀ B hB)⟩

theorem IsOneUnconditional.summable_abs_iff [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneUnconditional b) (a : ℕ → ℝ) :
    Summable (fun i => |a i| • b i) ↔ Summable (fun i => a i • b i) :=
  ⟨hb.summable_of_abs_le fun i => by rw [abs_abs],
    hb.summable_of_abs_le fun i => by rw [abs_abs]⟩

theorem IsOneUnconditional.norm_le_of_hasSum {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {a c : ℕ → ℝ} {x y : X}
    (ha : HasSum (fun i => a i • b i) x) (hc : HasSum (fun i => c i • b i) y)
    (hac : ∀ i, |a i| ≤ |c i|) : ‖x‖ ≤ ‖y‖ :=
  le_of_tendsto_of_tendsto ha.norm hc.norm (Eventually.of_forall fun _A ↦
    hb.norm_sum_le fun i _ ↦ hac i)

theorem IsOneUnconditional.norm_tsum_le [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneUnconditional b) {a c : ℕ → ℝ}
    (hac : ∀ i, |a i| ≤ |c i|) (hc : Summable fun i => c i • b i) :
    ‖∑' i, a i • b i‖ ≤ ‖∑' i, c i • b i‖ :=
  hb.norm_le_of_hasSum (hb.summable_of_abs_le hac hc).hasSum hc.hasSum hac

theorem IsOneUnconditional.norm_tsum_abs [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneUnconditional b) (a : ℕ → ℝ) :
    ‖∑' i, |a i| • b i‖ = ‖∑' i, a i • b i‖ := by
  by_cases ha : Summable fun i => a i • b i
  · exact le_antisymm
      (hb.norm_tsum_le (fun i => by rw [abs_abs]) ha)
      (hb.norm_tsum_le (fun i => by rw [abs_abs]) ((hb.summable_abs_iff a).2 ha))
  · have ha_abs : ¬ Summable fun i => |a i| • b i := mt (hb.summable_abs_iff a).1 ha
    rw [tsum_eq_zero_of_not_summable ha, tsum_eq_zero_of_not_summable ha_abs]

theorem IsOneUnconditional.norm_sum_le_norm_tsum {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {a c : ℕ → ℝ} {x : X}
    (hc : HasSum (fun i => c i • b i) x) (A : Finset ℕ) (hac : ∀ i ∈ A, |a i| ≤ |c i|) :
    ‖∑ i ∈ A, a i • b i‖ ≤ ‖x‖ := by
  have h1 : Tendsto (fun B : Finset ℕ => ‖∑ i ∈ B, c i • b i‖) atTop (𝓝 ‖x‖) := by
    simpa [HasSum, SummationFilter.unconditional_filter] using hc.norm
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h1
    (Filter.eventually_atTop.2 ⟨A, fun B hAB => (hb.norm_sum_le hac).trans
      (hb.norm_sum_subset_le hAB c)⟩)

theorem IsOneUnconditional.norm_sum_comp_le_norm_tsum {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {φ : ℕ → ℕ} (hφ : Injective φ) {a c : ℕ → ℝ} {x : X}
    (hc : HasSum (fun k => c k • b (φ k)) x) (A : Finset ℕ) (hac : ∀ k ∈ A, |a k| ≤ |c k|) :
    ‖∑ k ∈ A, a k • b (φ k)‖ ≤ ‖x‖ := by
  classical
  have h1 : Tendsto (fun B : Finset ℕ => ‖∑ k ∈ B, c k • b (φ k)‖) atTop (𝓝 ‖x‖) := by
    simpa [HasSum, SummationFilter.unconditional_filter] using hc.norm
  refine le_of_tendsto_of_tendsto tendsto_const_nhds h1 (Filter.eventually_atTop.2 ⟨A, ?_⟩)
  intro B hAB
  change ‖∑ k ∈ A, a k • b (φ k)‖ ≤ ‖∑ k ∈ B, c k • b (φ k)‖
  let c' : ℕ → ℝ := fun i ↦
    if h : ∃ k ∈ B, φ k = i then c (Classical.choose h) else 0
  have ha'' : ∑ k ∈ A, a k • b (φ k) =
      ∑ i ∈ B.image φ, (if h : ∃ k ∈ A, φ k = i then a (Classical.choose h) else 0) • b i := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ h)]
    have hfilt : (B.filter (· ∈ A)) = A := by
      ext k; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hAB h, h⟩⟩
    conv_lhs => rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkA : k ∈ A
    · have hex : ∃ j ∈ A, φ j = φ k := ⟨k, hkA, rfl⟩
      simp only [hkA, hex, ↓reduceIte, ↓reduceDIte, hφ (Classical.choose_spec hex).2]
    · have hnex : ¬ ∃ j ∈ A, φ j = φ k := fun ⟨j, hjA, hj⟩ ↦ hkA (hφ hj ▸ hjA)
      simp only [hkA, hnex, ↓reduceIte, ↓reduceDIte, zero_smul]
  have hc'' : ∑ k ∈ B, c k • b (φ k) = ∑ i ∈ B.image φ, c' i • b i := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ h)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h : ∃ j ∈ B, φ j = φ k := ⟨k, hk, rfl⟩
    dsimp only [c']; simp only [h, ↓reduceDIte]; rw [hφ (Classical.choose_spec h).2]
  rw [ha'', hc'']
  refine hb.norm_sum_le fun i hi ↦ ?_
  obtain ⟨k, hkB, rfl⟩ := Finset.mem_image.1 hi
  have hc_val : c' (φ k) = c k := by
    have h : ∃ j ∈ B, φ j = φ k := ⟨k, hkB, rfl⟩
    dsimp only [c']; simp only [h, ↓reduceDIte]; exact congrArg c (hφ (Classical.choose_spec h).2)
  rw [hc_val]
  split_ifs with h
  · have hspec := Classical.choose_spec h
    rw [hφ hspec.2]
    exact hac k (hφ hspec.2 ▸ hspec.1)
  · simp

/-- A real `ℕ`-indexed unconditional Schauder basis `b` is **`1`-symmetric** if every
permutation `π` of `ℕ` isometrically preserves norms of finite linear combinations. -/
def IsOneSymmetric (b : UnconditionalSchauderBasis ℕ ℝ X) : Prop :=
  ∀ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
    ‖∑ i ∈ A, a i • b (π i)‖ = ‖∑ i ∈ A, a i • b i‖

theorem isOneSymmetric_def (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsOneSymmetric b =
      (∀ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
        ‖∑ i ∈ A, a i • b (π i)‖ = ‖∑ i ∈ A, a i • b i‖) := by
  unfold IsOneSymmetric; rfl

@[simp] theorem isOneSymmetric_iff (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsOneSymmetric b ↔
      ∀ (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → ℝ),
        ‖∑ i ∈ A, a i • b (π i)‖ = ‖∑ i ∈ A, a i • b i‖ := Iff.rfl

/-- A real `ℕ`-indexed unconditional Schauder basis `b` is **`1`-subsymmetric** if every
strictly increasing subsequence `b ∘ φ` isometrically preserves norms of finite linear
combinations. -/
def IsOneSubsymmetric (b : UnconditionalSchauderBasis ℕ ℝ X) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (A : Finset ℕ) (a : ℕ → ℝ),
    ‖∑ i ∈ A, a i • b (φ i)‖ = ‖∑ i ∈ A, a i • b i‖

theorem isOneSubsymmetric_def (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsOneSubsymmetric b =
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (A : Finset ℕ) (a : ℕ → ℝ),
        ‖∑ i ∈ A, a i • b (φ i)‖ = ‖∑ i ∈ A, a i • b i‖) := by
  unfold IsOneSubsymmetric; rfl

@[simp] theorem isOneSubsymmetric_iff (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsOneSubsymmetric b ↔
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (A : Finset ℕ) (a : ℕ → ℝ),
        ‖∑ i ∈ A, a i • b (φ i)‖ = ‖∑ i ∈ A, a i • b i‖ := Iff.rfl

/-- Every `1`-symmetric basis is `1`-subsymmetric. -/
theorem IsOneSymmetric.isOneSubsymmetric {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneSymmetric b) : IsOneSubsymmetric b := by
  intro φ hφ A a
  obtain ⟨π, hπ, _⟩ := exists_perm_support_subset (s := A) hφ.injective.injOn
  have hsum : ∑ i ∈ A, a i • b (φ i) = ∑ i ∈ A, a i • b (π i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hπ i hi]
  rw [hsum, hb π A a]

/-- Every `1`-symmetric basis of a real Banach space is symmetric. -/
theorem IsOneSymmetric.isSymmetric [CompleteSpace X] {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneSymmetric b) : b.IsSymmetric := by
  rw [UnconditionalSchauderBasis.isSymmetric_def]
  intro e
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun A a ↦ ?_⟩
  have hnorm : ‖∑ i ∈ A, a i • b i‖ = ‖∑ i ∈ A, a i • (b.reindex e) i‖ := by
    simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply]
    exact (hb e.symm A a).symm
  simp only [one_mul, hnorm, le_refl, and_self]

/-- Every `1`-subsymmetric basis is subsymmetric (`NormedSpace.IsSubsymmetricSeq ℝ b`). -/
theorem IsOneSubsymmetric.isSubsymmetricSeq {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneSubsymmetric b) : NormedSpace.IsSubsymmetricSeq ℝ b := by
  rw [NormedSpace.isSubsymmetricSeq_iff]
  intro φ hφ
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff]
  refine ⟨⟨1, zero_lt_one, fun s a ↦ ?_⟩, ⟨1, zero_lt_one, fun s a ↦ ?_⟩⟩
  · simp only [Function.comp_apply, one_mul, hb φ hφ s a, le_refl]
  · simp only [Function.comp_apply, one_mul, hb φ hφ s a, le_refl]

theorem IsOneSubsymmetric.summable_comp_strictMono_iff [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneSubsymmetric b)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ → ℝ) :
    Summable (fun i ↦ a i • b (φ i)) ↔ Summable (fun i ↦ a i • b i) := by
  simp only [summable_iff_vanishing_norm, hb φ hφ]

theorem IsOneSubsymmetric.norm_tsum_comp_strictMono [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneSubsymmetric b)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ → ℝ) :
    ‖∑' i, a i • b (φ i)‖ = ‖∑' i, a i • b i‖ := by
  by_cases ha : Summable fun i ↦ a i • b i
  · have haφ : Summable fun i ↦ a i • b (φ i) := (hb.summable_comp_strictMono_iff hφ a).2 ha
    exact tendsto_nhds_unique haφ.hasSum.norm
      (by simpa only [hb φ hφ] using ha.hasSum.norm)
  · have haφ : ¬ Summable fun i ↦ a i • b (φ i) := mt (hb.summable_comp_strictMono_iff hφ a).1 ha
    rw [tsum_eq_zero_of_not_summable ha, tsum_eq_zero_of_not_summable haφ]

theorem IsOneSymmetric.summable_comp_perm_iff [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneSymmetric b)
    (π : Equiv.Perm ℕ) (a : ℕ → ℝ) :
    Summable (fun i ↦ a i • b (π i)) ↔ Summable (fun i ↦ a i • b i) := by
  simp only [summable_iff_vanishing_norm, hb π]

theorem IsOneSymmetric.norm_tsum_comp_perm [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ ℝ X} (hb : IsOneSymmetric b)
    (π : Equiv.Perm ℕ) (a : ℕ → ℝ) :
    ‖∑' i, a i • b (π i)‖ = ‖∑' i, a i • b i‖ := by
  by_cases ha : Summable fun i ↦ a i • b i
  · have haπ : Summable fun i ↦ a i • b (π i) := (hb.summable_comp_perm_iff π a).2 ha
    exact tendsto_nhds_unique haπ.hasSum.norm
      (by simpa only [hb π] using ha.hasSum.norm)
  · have haπ : ¬ Summable fun i ↦ a i • b (π i) := mt (hb.summable_comp_perm_iff π a).1 ha
    rw [tsum_eq_zero_of_not_summable ha, tsum_eq_zero_of_not_summable haπ]

end BasisPredicates

/-! ### Function Norm and Canonical Isometry (`Remark 2.2`) -/

section SeqFunctionSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def IsSeqNormSummable
    (b : UnconditionalSchauderBasis ℕ ℝ X) (f : ℕ → ℝ≥0∞) : Prop :=
  (∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i)

private noncomputable def seqFunctionNormVal
    (b : UnconditionalSchauderBasis ℕ ℝ X) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact if IsSeqNormSummable b f then ENNReal.ofReal ‖∑' i, (f i).toReal • b i‖ else ⊤

private lemma seqFunctionNormVal_pos
    (b : UnconditionalSchauderBasis ℕ ℝ X) {f : ℕ → ℝ≥0∞}
    (hf : (∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i)) :
    seqFunctionNormVal b f = ENNReal.ofReal ‖∑' i, (f i).toReal • b i‖ := by
  classical
  have hf' : IsSeqNormSummable b f := hf
  dsimp only [seqFunctionNormVal]
  simp only [hf', ↓reduceIte]

private lemma seqFunctionNormVal_neg
    (b : UnconditionalSchauderBasis ℕ ℝ X) {f : ℕ → ℝ≥0∞}
    (hf : ¬ ((∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i))) :
    seqFunctionNormVal b f = ⊤ := by
  classical
  have hf' : ¬ IsSeqNormSummable b f := hf
  dsimp only [seqFunctionNormVal]
  simp only [hf', ↓reduceIte]

variable [CompleteSpace X]

/-- The function norm `ρ_X` on `(ℕ, Measure.count)` associated to a `1`-unconditional basis `b`
of a real Banach space `X` (`Remark 2.2`). -/
noncomputable def seqFunctionNorm (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) : FunctionNorm (Measure.count : Measure ℕ) where
  toFun := seqFunctionNormVal b
  add_le' {f g} _ _ := by
    by_cases hfg : ((∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i)) ∧
        ((∀ i, g i ≠ ⊤) ∧ Summable (fun i ↦ (g i).toReal • b i))
    · rcases hfg with ⟨⟨hf_top, hf_sum⟩, ⟨hg_top, hg_sum⟩⟩
      have h_top : ∀ i, (f + g) i ≠ ⊤ := fun i ↦ by
        rw [Pi.add_apply]; exact ENNReal.add_ne_top.2 ⟨hf_top i, hg_top i⟩
      have h_eq : (fun i ↦ ((f + g) i).toReal • b i) =
          fun i ↦ (f i).toReal • b i + (g i).toReal • b i := by
        ext i; rw [Pi.add_apply, ENNReal.toReal_add (hf_top i) (hg_top i), add_smul]
      have h_sum : Summable (fun i ↦ ((f + g) i).toReal • b i) := by
        rw [h_eq]; exact hf_sum.add hg_sum
      rw [seqFunctionNormVal_pos b ⟨hf_top, hf_sum⟩, seqFunctionNormVal_pos b ⟨hg_top, hg_sum⟩,
        seqFunctionNormVal_pos b ⟨h_top, h_sum⟩,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h_eq, hf_sum.tsum_add hg_sum]
      exact norm_add_le _ _
    · rw [not_and_or] at hfg
      rcases hfg with hf | hg
      · rw [seqFunctionNormVal_neg b hf, top_add]; exact le_top
      · rw [seqFunctionNormVal_neg b hg, add_top]; exact le_top
  smul' {a} ha {f} _ := by
    have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
    by_cases hf : (∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i)
    · rcases hf with ⟨hf_top, hf_sum⟩
      have h_top : ∀ i, ENNReal.ofReal a * f i ≠ ⊤ := fun i ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf_top i)
      have h_eq : (fun i ↦ (ENNReal.ofReal a * f i).toReal • b i) =
          fun i ↦ a • ((f i).toReal • b i) := by
        ext i; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, smul_smul]
      have h_sum : Summable (fun i ↦ (ENNReal.ofReal a * f i).toReal • b i) := by
        rw [h_eq]; exact hf_sum.const_smul a
      rw [seqFunctionNormVal_pos b ⟨hf_top, hf_sum⟩, seqFunctionNormVal_pos b ⟨h_top, h_sum⟩,
        h_eq, (hf_sum.hasSum.const_smul a).tsum_eq, norm_smul, Real.norm_of_nonneg ha.le,
        ENNReal.ofReal_mul ha.le]
    · have h_not : ¬ ((∀ i, ENNReal.ofReal a * f i ≠ ⊤) ∧
          Summable (fun i ↦ (ENNReal.ofReal a * f i).toReal • b i)) := by
        rintro ⟨h_top, h_sum⟩
        apply hf
        refine ⟨fun i htop ↦ h_top i (by rw [htop, ENNReal.mul_top ha0]), ?_⟩
        have h_eq : (fun i ↦ (f i).toReal • b i) =
            fun i ↦ a⁻¹ • ((ENNReal.ofReal a * f i).toReal • b i) := by
          ext i
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, smul_smul,
            inv_mul_cancel_left₀ ha.ne']
        rw [h_eq]
        exact h_sum.const_smul a⁻¹
      rw [seqFunctionNormVal_neg b hf, seqFunctionNormVal_neg b h_not, ENNReal.mul_top ha0]
  eq_zero_iff' {f} _ := by
    rw [EventuallyEq, Measure.ae_count_iff]
    constructor
    · intro h
      by_cases hf : (∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i)
      · rw [seqFunctionNormVal_pos b hf, ENNReal.ofReal_eq_zero, norm_le_zero_iff] at h
        intro i
        have hi := b.coord_eq_of_hasSum hf.2.hasSum i
        rw [h, map_zero, eq_comm, ENNReal.toReal_eq_zero_iff] at hi
        exact hi.resolve_right (hf.1 i)
      · rw [seqFunctionNormVal_neg b hf] at h; exact absurd h ENNReal.top_ne_zero
    · intro h
      have hf_top : ∀ i, f i ≠ ⊤ := fun i ↦ by rw [h i]; exact ENNReal.zero_ne_top
      have hf_eq : ∀ i, (f i).toReal • b i = 0 := fun i ↦ by simp [h i]
      have hf_sum : Summable (fun i ↦ (f i).toReal • b i) := by
        simp only [hf_eq]; exact summable_zero
      rw [seqFunctionNormVal_pos b ⟨hf_top, hf_sum⟩]
      simp [hf_eq]
  mono' {f g} _ _ hfg := by
    by_cases hg : (∀ i, g i ≠ ⊤) ∧ Summable (fun i ↦ (g i).toReal • b i)
    · rcases hg with ⟨hg_top, hg_sum⟩
      have hf_top : ∀ i, f i ≠ ⊤ := fun i ↦ ne_top_of_le_ne_top (hg_top i) (hfg i)
      have habs : ∀ i, |(f i).toReal| ≤ |(g i).toReal| := fun i ↦ by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono (hg_top i) (hfg i)
      have hf_sum := hb.summable_of_abs_le habs hg_sum
      rw [seqFunctionNormVal_pos b ⟨hf_top, hf_sum⟩, seqFunctionNormVal_pos b ⟨hg_top, hg_sum⟩]
      exact ENNReal.ofReal_le_ofReal (hb.norm_tsum_le habs hg_sum)
    · rw [seqFunctionNormVal_neg b hg]; exact le_top

theorem seqFunctionNorm_apply_of_summable {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {f : ℕ → ℝ≥0∞} (hf_top : ∀ i, f i ≠ ⊤)
    (hf_sum : Summable fun i ↦ (f i).toReal • b i) :
    seqFunctionNorm b hb f = ENNReal.ofReal ‖∑' i, (f i).toReal • b i‖ :=
  seqFunctionNormVal_pos b ⟨hf_top, hf_sum⟩

theorem seqFunctionNorm_apply_of_not {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {f : ℕ → ℝ≥0∞}
    (hf : ¬ ((∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i))) :
    seqFunctionNorm b hb f = ⊤ :=
  seqFunctionNormVal_neg b hf

theorem seqFunctionNorm_lt_top_iff {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {f : ℕ → ℝ≥0∞} :
    seqFunctionNorm b hb f < ⊤ ↔
      (∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i) := by
  by_cases h : (∀ i, f i ≠ ⊤) ∧ Summable (fun i ↦ (f i).toReal • b i)
  · rw [seqFunctionNorm_apply_of_summable hb h.1 h.2]
    exact ⟨fun _ ↦ h, fun _ ↦ ENNReal.ofReal_lt_top⟩
  · rw [seqFunctionNorm_apply_of_not hb h]
    exact ⟨fun hlt ↦ absurd hlt (lt_irrefl ⊤), fun h' ↦ False.elim (h h')⟩

theorem seqFunctionNorm_apply_enorm_of_summable {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {f : ℕ → ℝ} (hf : Summable fun i ↦ f i • b i) :
    seqFunctionNorm b hb (fun i ↦ ‖f i‖ₑ) = ENNReal.ofReal ‖∑' i, f i • b i‖ := by
  have htop : ∀ i, ‖f i‖ₑ ≠ ⊤ := fun i ↦ by simp [Real.eNorm_eq_ofReal_abs]
  have htoReal : (fun i ↦ (‖f i‖ₑ).toReal • b i) = fun i ↦ |f i| • b i := by
    ext i; simp [Real.eNorm_eq_ofReal_abs]
  rw [seqFunctionNorm_apply_of_summable hb htop (htoReal.symm ▸ (hb.summable_abs_iff f).2 hf),
    htoReal, hb.norm_tsum_abs]

theorem seqFunctionNorm_apply_enorm_of_not_summable {b : UnconditionalSchauderBasis ℕ ℝ X}
    (hb : IsOneUnconditional b) {f : ℕ → ℝ} (hf : ¬ Summable fun i ↦ f i • b i) :
    seqFunctionNorm b hb (fun i ↦ ‖f i‖ₑ) = ⊤ := by
  have htoReal : (fun i ↦ (‖f i‖ₑ).toReal • b i) = fun i ↦ |f i| • b i := by
    ext i; simp [Real.eNorm_eq_ofReal_abs]
  refine seqFunctionNorm_apply_of_not hb ?_
  rintro ⟨_, h_abs⟩
  rw [htoReal, hb.summable_abs_iff] at h_abs
  exact hf h_abs

theorem seqFunctionNorm_evalAEEqFun (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) (f : ℕ →ₘ[Measure.count] ℝ) :
    (seqFunctionNorm b hb).evalAEEqFun f = seqFunctionNorm b hb (fun i ↦ ‖f i‖ₑ) :=
  (seqFunctionNorm b hb).evalAEEqFun_eq_of_ae_eq Measurable.of_discrete.eNorm EventuallyEq.rfl

theorem summable_of_mem_seqFunctionSpace {b : UnconditionalSchauderBasis ℕ ℝ X}
    {hb : IsOneUnconditional b} (f : FunctionSpace (seqFunctionNorm b hb)) :
    Summable fun i ↦ f.val i • b i := by
  have hlt := f.lt_top
  rw [seqFunctionNorm_evalAEEqFun] at hlt
  by_contra hnot
  rw [seqFunctionNorm_apply_enorm_of_not_summable hb hnot] at hlt
  exact lt_irrefl ⊤ hlt

theorem summable_abs_of_mem_seqFunctionSpace {b : UnconditionalSchauderBasis ℕ ℝ X}
    {hb : IsOneUnconditional b} (f : FunctionSpace (seqFunctionNorm b hb)) :
    Summable fun i ↦ |f.val i| • b i :=
  (hb.summable_abs_iff (f.val : ℕ → ℝ)).2 (summable_of_mem_seqFunctionSpace f)

theorem tendsto_zero_of_seqFunctionNorm_lt_top {b : UnconditionalSchauderBasis ℕ ℝ X}
    {hb : IsOneUnconditional b} (hsemi : b.IsSeminormalized) {f : ℕ → ℝ≥0∞}
    (hfin : seqFunctionNorm b hb f < ⊤) :
    Tendsto (fun i ↦ (f i).toNNReal) atTop (𝓝 0) := by
  obtain ⟨⟨δ, hδ, hlow⟩, _⟩ := GeneralSchauderBasis.isSeminormalized_iff.1 hsemi
  obtain ⟨_, hsum⟩ := (seqFunctionNorm_lt_top_iff hb).1 hfin
  have htend := tendsto_zero_of_summable_basis hsum hδ hlow
  simpa only [← NNReal.tendsto_coe, ENNReal.coe_toNNReal_eq_toReal, NNReal.coe_zero] using htend

theorem tendsto_zero_of_mem_seqFunctionSpace {b : UnconditionalSchauderBasis ℕ ℝ X}
    {hb : IsOneUnconditional b} (hsemi : b.IsSeminormalized)
    (f : FunctionSpace (seqFunctionNorm b hb)) :
    Tendsto (fun i ↦ ‖f.val i‖₊) atTop (𝓝 0) := by
  obtain ⟨⟨δ, hδ, hlow⟩, _⟩ := GeneralSchauderBasis.isSeminormalized_iff.1 hsemi
  have htend := tendsto_zero_of_summable_basis (summable_of_mem_seqFunctionSpace f) hδ hlow
  have hnorm : Tendsto (fun i ↦ ‖f.val i‖) atTop (𝓝 0) := by
    simpa using htend.norm
  simpa only [← NNReal.tendsto_coe, coe_nnNorm, NNReal.coe_zero] using hnorm

theorem norm_seqFunctionSpace {b : UnconditionalSchauderBasis ℕ ℝ X}
    {hb : IsOneUnconditional b} (f : FunctionSpace (seqFunctionNorm b hb)) :
    ‖f‖ = ‖∑' i, f.val i • b i‖ := by
  rw [FunctionSpace.norm_def, seqFunctionNorm_evalAEEqFun,
    seqFunctionNorm_apply_enorm_of_summable hb (summable_of_mem_seqFunctionSpace f),
    ENNReal.toReal_ofReal (norm_nonneg _)]

private noncomputable def seqCoordToFunctionSpace (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) (x : X) : FunctionSpace (seqFunctionNorm b hb) :=
  FunctionSpace.ofMeasurable (ρ := seqFunctionNorm b hb) (g := fun i ↦ b.coord i x)
    Measurable.of_discrete (by
      rw [seqFunctionNorm_apply_enorm_of_summable hb (b.expansion x).summable]
      exact ENNReal.ofReal_lt_top)

private lemma seqCoordToFunctionSpace_val (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) (x : X) (i : ℕ) :
    (seqCoordToFunctionSpace b hb x).val i = b.coord i x := by
  unfold seqCoordToFunctionSpace
  rw [FunctionSpace.val_ofMeasurable]
  exact Measure.ae_count_iff.1
    (AEEqFun.coeFn_mk (fun j ↦ b.coord j x) Measurable.of_discrete.aestronglyMeasurable) i

/-- Canonical linear isometry equivalence between `FunctionSpace (seqFunctionNorm b hb)` and
`X`, mapping a sequence `f` to `∑' i, f i • b i` (`Remark 2.2`). -/
noncomputable def seqFunctionSpaceEquiv (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) : FunctionSpace (seqFunctionNorm b hb) ≃ₗᵢ[ℝ] X where
  toFun f := ∑' i, f.val i • b i
  map_add' f g := by
    have ha : (fun i ↦ (f + g).val i • b i) = fun i ↦ f.val i • b i + g.val i • b i := by
      ext i
      have h := Measure.ae_count_iff.1 (AEEqFun.coeFn_add f.val g.val) i
      rw [FunctionSpace.val_add, h, Pi.add_apply, add_smul]
    rw [ha, (summable_of_mem_seqFunctionSpace f).tsum_add (summable_of_mem_seqFunctionSpace g)]
  map_smul' c f := by
    have hs : (fun i ↦ (c • f).val i • b i) = fun i ↦ c • (f.val i • b i) := by
      ext i
      have h := Measure.ae_count_iff.1 (AEEqFun.coeFn_smul c f.val) i
      rw [FunctionSpace.val_smul, h, Pi.smul_apply, smul_eq_mul, smul_smul]
    rw [hs, ((summable_of_mem_seqFunctionSpace f).hasSum.const_smul c).tsum_eq, RingHom.id_apply]
  invFun := seqCoordToFunctionSpace b hb
  left_inv f := by
    apply FunctionSpace.ext; apply AEEqFun.ext
    refine Measure.ae_count_iff.2 fun i ↦ ?_
    rw [seqCoordToFunctionSpace_val]
    exact b.coord_eq_of_hasSum (summable_of_mem_seqFunctionSpace f).hasSum i
  right_inv x := by
    simp only [seqCoordToFunctionSpace_val]
    exact (b.expansion x).tsum_eq
  norm_map' f := (norm_seqFunctionSpace f).symm

@[simp] theorem seqFunctionSpaceEquiv_apply (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) (f : FunctionSpace (seqFunctionNorm b hb)) :
    seqFunctionSpaceEquiv b hb f = ∑' i, f.val i • b i := by
  unfold seqFunctionSpaceEquiv; rfl

theorem seqFunctionSpaceEquiv_symm_val (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) (x : X) (i : ℕ) :
    ((seqFunctionSpaceEquiv b hb).symm x).val i = b.coord i x := by
  unfold seqFunctionSpaceEquiv
  exact seqCoordToFunctionSpace_val b hb x i

theorem completeSpace_seqFunctionSpace (b : UnconditionalSchauderBasis ℕ ℝ X)
    (hb : IsOneUnconditional b) : CompleteSpace (FunctionSpace (seqFunctionNorm b hb)) :=
  (seqFunctionSpaceEquiv b hb).toIsometryEquiv.completeSpace_iff.2 inferInstance

end SeqFunctionSpace

end Papers.arxiv_1903_04009
