module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melkior Ornik, Ufuk Topcu, "Learning and
   Planning for Time-Varying MDPs Using Maximum Likelihood Estimation", JMLR 22 (2021), Paper
   20-006 (arXiv:1911.12976v1, revised 2021-02-08, https://arxiv.org/abs/1911.12976). Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_1911_12976.UncertaintyDefs

import PaperLib.Probability.BorelCantelli.Conditional
import Mathlib.Data.EReal.BigOperators

/-!
# Asymptotic Consistency and Vanishing Uncertainty in Eventually Time-Invariant TVMDPs

Martingale strong laws of large numbers along TVMDP trajectories, asymptotic consistency of
Change-Conscious Maximum Likelihood Estimation (CCMLE) in the eventually time-invariant (ETI)
regime, and almost-sure vanishing of estimate uncertainty for *Learning and Planning for
Time-Varying MDPs Using Maximum Likelihood Estimation* (`arXiv:1911.12976v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.ae_tendsto_empirical_freq_timeInvariant`: martingale strong law of
  large numbers `#(s,a,s') / #(s,a) → P(s,a,s',0)` a.s. on `{#(s,a) → ∞}` for time-invariant MDPs.
- `Papers.arxiv_1911_12976.ae_tendsto_tail_empirical_freq_of_eti`: ETI tail strong law of large
  numbers `#_N^T(s,a,s') / #_N^T(s,a) → P(s,a,s',N)` a.s. on `{#(s,a) → ∞}` and null vanishing.
- `Papers.arxiv_1911_12976.sq_dist_le_four_mul_discreteKLDiv`: Hellinger–KL Euclidean bound
  `∑ s', (p s' - q s')^2 ≤ 4 * discreteKLDiv p q` on the finite probability simplex.
- `Papers.arxiv_1911_12976.tendsto_ccmle_of_tail_freq_tendsto`: deterministic KL-squeeze
  convergence of ETI CCMLE estimates from tail empirical frequency convergence.
- `Papers.arxiv_1911_12976.ae_tendsto_ccmle_eti`: almost-sure asymptotic consistency
  `P̃^T(s,a,s',T-1) - P(s,a,s',T-1) → 0` on `{#(s,a) → ∞}` when `ε_t = 0` for all `t ≥ N`.
- `Papers.arxiv_1911_12976.ae_tendsto_ccmleUncertainty_zero_of_eti`: almost-sure convergence
  `U^T_{σ,α}(s,a) → 0` on `{#(s,a) → ∞}` in the ETI regime.

## Source correspondence

- Section 2 (`\label{probdef}`, `main.tex:142-146`), Eq. (1):
  `ae_tendsto_empirical_freq_timeInvariant`.
- Section 3 (`\label{estim}`, `main.tex:227-230`) & Appendix A (`main.tex:703-797`), Theorem 4:
  `ae_tendsto_tail_empirical_freq_of_eti`, `sq_dist_le_four_mul_discreteKLDiv`,
  `tendsto_ccmle_of_tail_freq_tendsto`, `ae_tendsto_ccmle_eti`.
- Section 4 (`\label{unc}`, `main.tex:310-312`), Remark 11:
  `ae_tendsto_ccmleUncertainty_zero_of_eti`.
-/

public section
noncomputable section

open Filter Finset InformationTheory MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1911_12976

section MartingaleLLN

private def tailTransEvent {S A : Type*} (π : HistoryPolicy S A) (N : ℕ)
    (s : S) (a : A) (s' : S) : ℕ → Set (ℕ → S)
  | 0 => ∅
  | k + 1 =>
    if N ≤ k then {ω : ℕ → S | ω k = s ∧ policyActionAt π ω k = a ∧ ω (k + 1) = s'} else ∅

private lemma measurableSet_tailTransEvent {S A : Type*} [Countable S]
    (π : HistoryPolicy S A) (N : ℕ) (s : S) (a : A) (s' : S) (n : ℕ) :
    let _ : MeasurableSpace S := ⊤
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] (tailTransEvent π N s a s' n) := by
  intro _
  cases n with
  | zero => exact @MeasurableSet.empty _ (Filtration.piLE 0)
  | succ k =>
    dsimp only [tailTransEvent]; split_ifs with hNk
    · rw [Filtration.piLE_eq_comap_frestrictLe]
      let _ : DiscreteMeasurableSpace (Finset.Iic (k + 1) → S) := inferInstance
      refine ⟨{y | y ⟨k, Finset.mem_Iic.mpr (Nat.le_succ k)⟩ = s ∧
        π k (frestrictLe₂ (π := fun _ : ℕ ↦ S) (Nat.le_succ k) y) = a ∧
        y ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ = s'}, MeasurableSet.of_discrete, ?_⟩
      ext ω
      have hfr : frestrictLe₂ (π := fun _ : ℕ ↦ S) (Nat.le_succ k) (frestrictLe (k + 1) ω) =
          frestrictLe k ω :=
        congr_fun (Preorder.frestrictLe₂_comp_frestrictLe (π := fun _ : ℕ ↦ S) (Nat.le_succ k)) ω
      simp [policyActionAt_apply, Preorder.frestrictLe_apply, hfr]
    · exact @MeasurableSet.empty _ (Filtration.piLE (k + 1))

private lemma condEventProb_tailTransEvent_ae {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A)
    (N : ℕ) (s : S) (a : A) (s' : S) (k : ℕ) :
    let _ : MeasurableSpace S := ⊤
    condEventProb (Filtration.piLE (X := fun _ : ℕ ↦ S)) (tvmdpTrajMeasure hP s₀ π)
      (tailTransEvent π N s a s') k =ᵐ[tvmdpTrajMeasure hP s₀ π]
      fun ω ↦ by
        classical
        exact if N ≤ k ∧ ω k = s ∧ policyActionAt π ω k = a then P s a s' k else 0 := by
  intro _; classical
  set μ := tvmdpTrajMeasure hP s₀ π; set ℱ := Filtration.piLE (X := fun _ : ℕ ↦ S)
  set E := tailTransEvent π N s a s'
  by_cases hNk : N ≤ k
  · set g : (ℕ → S) → ℝ :=
      fun ω ↦ if ω k = s ∧ policyActionAt π ω k = a then P s a s' k else 0
    have hE_eq : E (k + 1) = {ω | ω k = s ∧ policyActionAt π ω k = a ∧ ω (k + 1) = s'} := by
      simp [E, tailTransEvent, hNk]
    have hg_eq : (fun ω ↦ if N ≤ k ∧ ω k = s ∧ policyActionAt π ω k = a then P s a s' k else 0) =
        g := by ext ω; simp [g, hNk]
    rw [condEventProb_def, hg_eq]
    let _ : DiscreteMeasurableSpace (Finset.Iic k → S) := inferInstance
    let g₀ : (Finset.Iic k → S) → ℝ :=
      fun x ↦ if x ⟨k, Finset.mem_Iic.mpr le_rfl⟩ = s ∧ π k x = a then P s a s' k else 0
    have hg_sm : StronglyMeasurable[ℱ k] g := by
      have hg_comp : g = g₀ ∘ frestrictLe k := by
        ext ω
        simp only [Function.comp_apply, g, g₀, policyActionAt_apply, Preorder.frestrictLe_apply]
        rfl
      rw [show ℱ k = MeasurableSpace.pi.comap (frestrictLe (π := fun _ : ℕ ↦ S) k) from
        Filtration.piLE_eq_comap_frestrictLe k, hg_comp]
      exact (Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hg_int : Integrable g μ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hg_sm.mono (ℱ.le k)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [g]; split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (hP.nonneg s a s' k)]; exact hP.le_one s a s' k
          · simp)
    have hEm : MeasurableSet (E (k + 1)) :=
      ℱ.le (k + 1) _ (measurableSet_tailTransEvent π N s a s' (k + 1))
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k)
      ((integrable_const (1 : ℝ)).indicator hEm)
      (fun _ _ _ ↦ hg_int.integrableOn) (fun U hU _ ↦ ?_) hg_sm.aestronglyMeasurable
    rw [show ℱ k = MeasurableSpace.pi.comap (frestrictLe (π := fun _ : ℕ ↦ S) k) from
      Filtration.piLE_eq_comap_frestrictLe k] at hU
    rcases hU with ⟨A₀, hA₀, rfl⟩
    let B₀ : Set (Finset.Iic k → S) :=
      {x ∈ A₀ | x ⟨k, Finset.mem_Iic.mpr le_rfl⟩ = s ∧ π k x = a}
    have hB₀ : MeasurableSet B₀ := MeasurableSet.of_discrete
    have hs' : MeasurableSet ({s'} : Set S) := trivial
    have hZ : Measurable (frestrictLe (π := fun _ : ℕ ↦ S) k) :=
      Measurable.of_comap_le ((Filtration.piLE_eq_comap_frestrictLe k).symm.trans_le (ℱ.le k))
    have hL : ∫ ω in frestrictLe k ⁻¹' A₀, g ω ∂μ =
        ((μ.map (frestrictLe k) ⊗ₘ policyStepKernel hP π k) (B₀ ×ˢ {s'})).toReal := by
      rw [Measure.compProd_apply_prod hB₀ hs', ← integral_toReal
        ((policyStepKernel hP π k).measurable_coe hs').aemeasurable.restrict
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _),
        setIntegral_congr_fun hB₀ (fun x hx ↦ by
          rw [policyStepKernel_apply_singleton,
            ENNReal.toReal_ofReal (hP.nonneg _ _ _ _), hx.2.1, hx.2.2]),
        setIntegral_const, smul_eq_mul, measureReal_def, Measure.map_apply hZ hB₀]
      have hind : ∫ ω in frestrictLe k ⁻¹' A₀, g ω ∂μ =
          ∫ ω in frestrictLe k ⁻¹' B₀, P s a s' k ∂μ := by
        have hsub : frestrictLe (π := fun _ : ℕ ↦ S) k ⁻¹' A₀ ∩
            frestrictLe (π := fun _ : ℕ ↦ S) k ⁻¹' B₀ =
            frestrictLe (π := fun _ : ℕ ↦ S) k ⁻¹' B₀ := by
          ext ω; simp [B₀]; tauto
        rw [← hsub, ← setIntegral_indicator (hZ hB₀)]
        refine setIntegral_congr_fun (hZ hA₀) fun ω hωA ↦ ?_
        dsimp only [g]
        by_cases hωs : ω k = s ∧ policyActionAt π ω k = a
        · have hωB : ω ∈ frestrictLe k ⁻¹' B₀ :=
            ⟨hωA, by simpa [Preorder.frestrictLe_apply] using hωs.1,
              by simpa [policyActionAt_apply] using hωs.2⟩
          rw [Set.indicator_of_mem hωB, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hωs)]
        · have hωB : ω ∉ frestrictLe k ⁻¹' B₀ := fun h ↦
            hωs ⟨by simpa [Preorder.frestrictLe_apply] using h.2.1,
              by simpa [policyActionAt_apply] using h.2.2⟩
          rw [Set.indicator_of_notMem hωB, ite_eq_right_iff.mpr fun hc ↦ False.elim (hωs hc)]
      rw [hind, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    have hR : ∫ ω in frestrictLe k ⁻¹' A₀, (E (k + 1)).indicator (1 : (ℕ → S) → ℝ) ω ∂μ =
        ((μ.map (fun ω ↦ (frestrictLe k ω, ω (k + 1)))) (B₀ ×ˢ {s'})).toReal := by
      rw [setIntegral_indicator hEm, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.map_apply (hZ.prodMk (measurable_pi_apply (k + 1))) (hB₀.prod hs')]
      congr 2; ext ω; simp [B₀, hE_eq, policyActionAt_apply, Preorder.frestrictLe_apply]; tauto
    rw [hL, hR, tvmdpTrajMeasure_map_frestrictLe_compProd]
  · have hE_eq : E (k + 1) = ∅ := by simp [E, tailTransEvent, hNk]
    have hg_eq : (fun ω : ℕ → S ↦
        if N ≤ k ∧ ω k = s ∧ policyActionAt π ω k = a then P s a s' k else 0) = 0 := by
      ext ω; simp [hNk]
    rw [condEventProb_def, hE_eq, Set.indicator_empty, hg_eq]
    exact (condExp_zero (μ := μ) (m := ℱ k)).eventuallyEq

private lemma ae_forall_pos_prob_along_run {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) :
    let _ : MeasurableSpace S := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      ∀ t : ℕ, 0 < P (ω t) (policyActionAt π ω t) (ω (t + 1)) t := by
  intro _; set μ := tvmdpTrajMeasure hP s₀ π; rw [ae_all_iff]; intro t
  have hZ : Measurable (frestrictLe (π := fun _ : ℕ ↦ S) t) :=
    Measurable.of_comap_le ((Filtration.piLE_eq_comap_frestrictLe t).symm.trans_le
      ((Filtration.piLE (X := fun _ : ℕ ↦ S)).le t))
  suffices hnull : ∀ s' : S,
      μ {ω : ℕ → S | ω (t + 1) = s' ∧ P (ω t) (policyActionAt π ω t) s' t = 0} = 0 by
    have hunion : {ω : ℕ → S | ¬ 0 < P (ω t) (policyActionAt π ω t) (ω (t + 1)) t} ⊆
        ⋃ s' : S, {ω : ℕ → S | ω (t + 1) = s' ∧ P (ω t) (policyActionAt π ω t) s' t = 0} :=
      fun ω hω ↦ Set.mem_iUnion.mpr ⟨ω (t + 1), rfl, by
        linarith [hP.nonneg (ω t) (policyActionAt π ω t) (ω (t + 1)) t, not_lt.mp hω]⟩
    rw [ae_iff]; exact measure_mono_null hunion (measure_iUnion_null hnull)
  intro s'
  let _ : DiscreteMeasurableSpace (Finset.Iic t → S) := inferInstance
  let B₀ : Set (Finset.Iic t → S) := {x | P (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (π t x) s' t = 0}
  have hB₀ : MeasurableSet B₀ := MeasurableSet.of_discrete
  have hs' : MeasurableSet ({s'} : Set S) := trivial
  have hpre : {ω : ℕ → S | ω (t + 1) = s' ∧ P (ω t) (policyActionAt π ω t) s' t = 0} =
      (fun ω : ℕ → S ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' (B₀ ×ˢ {s'}) := by
    ext ω; simp [B₀, policyActionAt_apply, Preorder.frestrictLe_apply, and_comm]
  rw [hpre, ← Measure.map_apply (hZ.prodMk (measurable_pi_apply (t + 1))) (hB₀.prod hs'),
    ← tvmdpTrajMeasure_map_frestrictLe_compProd, Measure.compProd_apply_prod hB₀ hs']
  exact setLIntegral_eq_zero hB₀ fun x hx ↦ by
    change policyStepKernel hP π t x {s'} = 0
    rw [policyStepKernel_apply_singleton, hx, ENNReal.ofReal_zero]

private lemma sum_range_ite_ge_eq {α : Type*} [AddCommMonoid α] (N T : ℕ) (p : ℕ → Prop)
    [DecidablePred p] (c : α) :
    (∑ k ∈ Finset.range T, if N ≤ k ∧ p k then c else 0) =
      (((Finset.Ico N T).filter p).card : ℕ) • c := by
  by_cases hNT : N ≤ T
  · rw [← Finset.sum_range_add_sum_Ico _ hNT, Finset.sum_eq_zero (fun k hk ↦ by
      simp [not_le.mpr (Finset.mem_range.mp hk)]), zero_add, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Ico.mp hk).1]
  · rw [Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hNT), Finset.filter_empty, Finset.card_empty,
      zero_smul]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hkN : ¬ N ≤ k := fun hle ↦ hNT (hle.trans (Finset.mem_range.mp hk).le)
      simp [hkN]

private lemma visitCountBetween_tendsto_atTop {S A : Type*} {σ : ℕ → S} {α : ℕ → A}
    {N : ℕ} {s : S} {a : A} (hvis : Tendsto (fun T ↦ visitCount σ α T s a) atTop atTop) :
    Tendsto (fun T ↦ visitCountBetween σ α N T s a) atTop atTop := by
  rw [Filter.tendsto_atTop] at hvis ⊢; intro b
  filter_upwards [hvis (visitCount σ α N s a + b), eventually_ge_atTop N] with T hTb hNT
  rw [visitCount_split σ α hNT s a] at hTb; omega

/-- Tail empirical frequency strong law of large numbers in eventually time-invariant TVMDPs:
along a single infinite run under `tvmdpTrajMeasure hP s₀ π`, if `P` is time-invariant from `N`
onward, then almost surely:
1. if `P s a s' N = 0`, `transCountBetween ω (policyActionAt π ω) N T s a s' = 0` for all `T`;
2. on the event `visitCount ω (policyActionAt π ω) T s a → ∞`, the tail empirical frequency
   `transCountBetween ... N T s a s' / visitCountBetween ... N T s a` converges to `P s a s' N`. -/
theorem ae_tendsto_tail_empirical_freq_of_eti {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) {N : ℕ}
    (hETI : IsEventuallyTimeInvariantKernel P N)
    (s₀ : S) (π : HistoryPolicy S A) (s : S) (a : A) (s' : S) :
    let _ : MeasurableSpace S := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      (P s a s' N = 0 → ∀ T : ℕ, transCountBetween ω (policyActionAt π ω) N T s a s' = 0) ∧
        (Tendsto (fun T ↦ visitCount ω (policyActionAt π ω) T s a) atTop atTop →
          Tendsto (fun T : ℕ ↦
            (transCountBetween ω (policyActionAt π ω) N T s a s' : ℝ) /
              (visitCountBetween ω (policyActionAt π ω) N T s a : ℝ))
            atTop (𝓝 (P s a s' N))) := by
  intro _; classical
  filter_upwards [ae_forall_pos_prob_along_run hP s₀ π,
    ae_all_iff.mpr (condEventProb_tailTransEvent_ae hP s₀ π N s a s'),
    ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop
      (ℱ := Filtration.piLE (X := fun _ : ℕ ↦ S)) (μ := tvmdpTrajMeasure hP s₀ π)
      (measurableSet_tailTransEvent π N s a s')] with ω hpos hcond hrat
  have hzero_count : P s a s' N = 0 →
      ∀ T : ℕ, transCountBetween ω (policyActionAt π ω) N T s a s' = 0 := fun hp0 T ↦ by
    rw [transCountBetween_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht ⟨hts, hta, hts'⟩
    have hpt := hpos t
    rw [hts, hta, hts', isEventuallyTimeInvariantKernel_iff.mp hETI s a s' t
      (Finset.mem_Ico.mp ht).1, hp0] at hpt
    exact lt_irrefl 0 hpt
  refine ⟨hzero_count, fun hvis ↦ ?_⟩
  by_cases hp0 : P s a s' N = 0
  · rw [hp0]
    exact tendsto_const_nhds.congr fun T ↦ by rw [hzero_count hp0 T, Nat.cast_zero, zero_div]
  · have hp_pos : 0 < P s a s' N := lt_of_le_of_ne (hP.nonneg s a s' N) (Ne.symm hp0)
    have hproc : ∀ T, BorelCantelli.process (tailTransEvent π N s a s') T ω =
        (transCountBetween ω (policyActionAt π ω) N T s a s' : ℝ) := fun T ↦ by
      rw [BorelCantelli.process, Finset.sum_apply, transCountBetween_def]
      have h1 := sum_range_ite_ge_eq N T
        (fun k ↦ ω k = s ∧ policyActionAt π ω k = a ∧ ω (k + 1) = s') (1 : ℝ)
      rw [nsmul_eq_mul, mul_one] at h1; rw [← h1]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [tailTransEvent]; split_ifs with hNk hmem <;> simp_all
    have hcum : ∀ T, cumCondEventProb (Filtration.piLE (X := fun _ : ℕ ↦ S))
        (tvmdpTrajMeasure hP s₀ π) (tailTransEvent π N s a s') T ω =
        (visitCountBetween ω (policyActionAt π ω) N T s a : ℝ) * P s a s' N := fun T ↦ by
      rw [cumCondEventProb_apply, visitCountBetween_def, ← nsmul_eq_mul, ← sum_range_ite_ge_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hcond k]; split_ifs with hk
        · exact isEventuallyTimeInvariantKernel_iff.mp hETI s a s' k hk.1
        · rfl
    have hvis_tail := visitCountBetween_tendsto_atTop (N := N) hvis
    have hcum_top : Tendsto (fun T ↦
        cumCondEventProb (Filtration.piLE (X := fun _ : ℕ ↦ S)) (tvmdpTrajMeasure hP s₀ π)
          (tailTransEvent π N s a s') T ω) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hvis_tail).atTop_mul_const hp_pos).congr
        fun T ↦ (hcum T).symm
    have h1 := (hrat hcum_top).mul_const (P s a s' N); rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hvis_tail.eventually_gt_atTop 0] with T hTpos
    rw [hproc T, hcum T]
    field_simp [Nat.cast_ne_zero.mpr hTpos.ne', hp0]

/-- Strong law of large numbers for empirical transition frequencies in time-invariant TVMDPs:
if `P` is time-invariant, then almost surely under `tvmdpTrajMeasure hP s₀ π`, on the event
`visitCount ω (policyActionAt π ω) T s a → ∞`, the empirical frequency
`transCount ω (policyActionAt π ω) T s a s' / visitCount ω (policyActionAt π ω) T s a`
converges to `P s a s' 0`. -/
theorem ae_tendsto_empirical_freq_timeInvariant {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (hTI : IsTimeInvariantKernel P)
    (s₀ : S) (π : HistoryPolicy S A) (s : S) (a : A) (s' : S) :
    let _ : MeasurableSpace S := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      Tendsto (fun T ↦ visitCount ω (policyActionAt π ω) T s a) atTop atTop →
        Tendsto (fun T : ℕ ↦
          (transCount ω (policyActionAt π ω) T s a s' : ℝ) /
            (visitCount ω (policyActionAt π ω) T s a : ℝ))
          atTop (𝓝 (P s a s' 0)) := by
  intro _
  have hETI : IsEventuallyTimeInvariantKernel P 0 :=
    isEventuallyTimeInvariantKernel_iff.mpr fun s₁ a₁ s₂ t _ ↦
      isTimeInvariantKernel_iff.mp hTI s₁ a₁ s₂ t
  filter_upwards [ae_tendsto_tail_empirical_freq_of_eti hP hETI s₀ π s a s'] with ω hω hvis
  exact (hω.2 hvis).congr fun T ↦ by rw [transCount_def, visitCount_def]

end MartingaleLLN

section KLSqueeze

private lemma sq_sub_le_four_mul_kl_summand {u v : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (hsupp : v = 0 → u = 0) :
    (u - v) ^ 2 ≤ 4 * ((if u = 0 then 0 else u * Real.log (u / v)) - u + v) := by
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_sub, even_two, Even.neg_pow, ↓reduceIte]; nlinarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu₀ (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_le_of_ne hv₀ (Ne.symm (mt hsupp hu0))
    rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hu0 hc)]
    set x := u / v; set t := Real.sqrt x
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hu_pos hv_pos)
    have ht_sq : t ^ 2 = x := Real.sq_sqrt (div_nonneg hu₀ hv₀)
    have hkl_t : 0 ≤ t * Real.log t + 1 - t := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos); rw [Real.log_inv] at hlog
      have h1 : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hlog ht_pos.le]
    have hsq_kl : (t - 1) ^ 2 ≤ x * Real.log x + 1 - x := by
      have hid : (x * Real.log x + 1 - x) - (t - 1) ^ 2 = 2 * t * (t * Real.log t + 1 - t) := by
        rw [← ht_sq, Real.log_pow]; push_cast; ring
      nlinarith
    have hv_mul : v * (t - 1) ^ 2 = (Real.sqrt u - Real.sqrt v) ^ 2 := by
      have htv : Real.sqrt v * t = Real.sqrt u := by
        dsimp only [t, x]; rw [Real.sqrt_div hu₀]; field_simp [(Real.sqrt_pos.mpr hv_pos).ne']
      calc v * (t - 1) ^ 2 = (Real.sqrt v) ^ 2 * (t - 1) ^ 2 := by rw [Real.sq_sqrt hv₀]
        _ = (Real.sqrt v * t - Real.sqrt v) ^ 2 := by ring
        _ = (Real.sqrt u - Real.sqrt v) ^ 2 := by rw [htv]
    have hv_rhs : v * (x * Real.log x + 1 - x) = u * Real.log (u / v) - u + v := by
      dsimp only [x]; field_simp [hv_pos.ne']; ring
    have h1 : (Real.sqrt u - Real.sqrt v) ^ 2 ≤ u * Real.log (u / v) - u + v := by
      rw [← hv_mul, ← hv_rhs]; exact mul_le_mul_of_nonneg_left hsq_kl hv₀
    have hdiff : u - v = (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
      nlinarith [Real.sq_sqrt hu₀, Real.sq_sqrt hv₀]
    have hsum_le : Real.sqrt u + Real.sqrt v ≤ 2 := by
      linarith [Real.sqrt_le_one.mpr hu₁, Real.sqrt_le_one.mpr hv₁]
    have hpow_le : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ 4 := by
      nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
    rw [hdiff, mul_pow]; nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v)]

/-- Hellinger–KL Euclidean distance bound on the finite probability simplex: for probability
vectors `p, q : S → ℝ` with `supp(p) ⊆ supp(q)`,
`∑ s', (p s' - q s') ^ 2 ≤ 4 * discreteKLDiv p q`. -/
theorem sq_dist_le_four_mul_discreteKLDiv {S : Type*} [Fintype S] {p q : S → ℝ}
    (hp₀ : ∀ s', 0 ≤ p s') (hq₀ : ∀ s', 0 ≤ q s')
    (hp₁ : ∑ s', p s' = 1) (hq₁ : ∑ s', q s' = 1)
    (hsupp : ∀ s', q s' = 0 → p s' = 0) :
    ∑ s' : S, (p s' - q s') ^ 2 ≤ 4 * discreteKLDiv p q := by
  have hp_le : ∀ s', p s' ≤ 1 := fun s' ↦
    hp₁ ▸ Finset.single_le_sum (fun x _ ↦ hp₀ x) (Finset.mem_univ s')
  have hq_le : ∀ s', q s' ≤ 1 := fun s' ↦
    hq₁ ▸ Finset.single_le_sum (fun x _ ↦ hq₀ x) (Finset.mem_univ s')
  calc
    ∑ s' : S, (p s' - q s') ^ 2
      ≤ ∑ s' : S, 4 * ((if p s' = 0 then 0 else p s' * Real.log (p s' / q s')) - p s' + q s') :=
        Finset.sum_le_sum fun s' _ ↦
          sq_sub_le_four_mul_kl_summand (hp₀ s') (hp_le s') (hq₀ s') (hq_le s') (hsupp s')
    _ = 4 * ((∑ s' : S, if p s' = 0 then 0 else p s' * Real.log (p s' / q s')) -
          ∑ s' : S, p s' + ∑ s' : S, q s') := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 4 * discreteKLDiv p q := by rw [← discreteKLDiv_def, hp₁, hq₁]; ring

private lemma feasible_const_from_N {S A : Type*} [Fintype S]
    {ε : ℕ → ℝ} {N T : ℕ} (hε : ∀ t ≥ N, ε t = 0)
    {Q : S → A → S → Fin T → ℝ} (hQ : IsCCMLEFeasible ε T Q)
    (s : S) (a : A) (s' : S) {t₁ t₂ : Fin T} (ht₁ : N ≤ t₁.1) (ht₂ : N ≤ t₂.1) :
    Q s a s' t₁ = Q s a s' t₂ := by
  have hchain : ∀ k : ℕ, N ≤ k → (hk : k < T) → (hN : N < T) →
      Q s a s' ⟨k, hk⟩ = Q s a s' ⟨N, hN⟩ := by
    intro k hNk
    induction k, hNk using Nat.le_induction with
    | base => intro _ _; rfl
    | succ m hm ih =>
      intro hm1 hN
      have hd := hQ.drift s a s' m hm1; rw [hε m hm] at hd
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp hd)).trans (ih (Nat.lt_of_succ_lt hm1) hN)
  have hNT : N < T := lt_of_le_of_lt ht₁ t₁.2
  exact (hchain t₁.1 ht₁ t₁.2 hNT).trans (hchain t₂.1 ht₂ t₂.2 hNT).symm

private lemma neg_ennreal_log_sum_coe {ι : Type*} (u : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ u, 0 < f i) :
    (∑ i ∈ u, -ENNReal.log (ENNReal.ofReal (f i))) =
      (((∑ i ∈ u, -Real.log (f i)) : ℝ) : EReal) := by
  rw [EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [ENNReal.log_ofReal_of_pos (hf i hi), EReal.coe_neg]

private lemma pos_of_neg_ennreal_log_sum_lt_top {ι : Type*} (u : Finset ι) (f : ι → ℝ)
    (hf₁ : ∀ i ∈ u, f i ≤ 1)
    (hlt : (∑ i ∈ u, -ENNReal.log (ENNReal.ofReal (f i))) < ⊤) {i : ι} (hi : i ∈ u) :
    0 < f i := by
  by_contra hle
  have htop : -ENNReal.log (ENNReal.ofReal (f i)) = ⊤ := by
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle), ENNReal.log_zero, EReal.neg_bot]
  have hle_s := Finset.single_le_sum (f := fun j ↦ -ENNReal.log (ENNReal.ofReal (f j)))
    (fun j hj ↦ EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr
      (ENNReal.ofReal_le_one.mpr (hf₁ j hj)))) hi
  rw [htop] at hle_s; exact (lt_of_le_of_lt hle_s hlt).false

private def etiMasterRadius {S A : Type*} [Fintype S]
    (P : S → A → S → ℕ → ℝ) (σ : ℕ → S) (α : ℕ → A) (N T : ℕ) (s : S) (a : A) : ℝ :=
  let n : ℝ := (visitCountBetween σ α N T s a : ℝ)
  let pHat : S → ℝ := fun s' ↦ (transCountBetween σ α N T s a s' : ℝ) / n
  let C : ℝ := (∑ τ ∈ Finset.range N, -Real.log (P (σ τ) (α τ) (σ (τ + 1)) τ)) +
    (N : ℝ) + 1 + Fintype.card S
  Real.sqrt (8 * (C / n + 4 / Real.sqrt n + discreteKLDiv pHat (fun s' ↦ P s a s' N)) +
    2 * ∑ s' : S, (pHat s' - P s a s' N) ^ 2)

private lemma sq_dist_le_etiMasterRadius_sq {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {ε : ℕ → ℝ} (hdrift : SatisfiesDriftBound P ε)
    {N T M : ℕ} (hε_zero : ∀ t ≥ N, ε t = 0)
    {σ : ℕ → S} {α : ℕ → A} (hpos_init : ∀ τ < N, 0 < P (σ τ) (α τ) (σ (τ + 1)) τ)
    {s : S} {a : A}
    (hzero_supp : ∀ s' : S, P s a s' N = 0 → transCountBetween σ α N T s a s' = 0)
    (hn_pos : 0 < visitCountBetween σ α N T s a)
    {Ptilde : S → A → S → Fin M → ℝ} (hFeas : IsCCMLEFeasible ε M Ptilde)
    (emb : Fin T → Fin M) (hemb_val : ∀ τ : Fin T, (emb τ).1 = τ.1)
    (hPtilde_pos : ∀ τ : Fin T, 0 < Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (emb τ))
    (t₀ : Fin M) (ht₀ : N ≤ t₀.1)
    (hOpt_pert : ∀ Q : S → A → S → Fin M → ℝ, IsCCMLEFeasible ε M Q →
      (∀ s' t, (((visitCountBetween σ α N T s a : ℝ) + 1) * Fintype.card S)⁻¹ ≤ Q s a s' t) →
      (∀ τ : Fin T, 0 < Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (emb τ)) →
      (∑ τ : Fin T, -Real.log (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (emb τ))) ≤
        (∑ τ : Fin T, -Real.log (Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (emb τ))) +
          Real.log (((visitCountBetween σ α N T s a : ℝ) + 1) * Fintype.card S)) :
    ∑ s' : S, (Ptilde s a s' t₀ - P s a s' N) ^ 2 ≤ (etiMasterRadius P σ α N T s a) ^ 2 := by
  classical
  have hETI := hdrift.eventuallyTimeInvariant_of_eq_zero hε_zero
  have _ : Nonempty S := ⟨s⟩
  set n : ℝ := (visitCountBetween σ α N T s a : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
  have hn_real : 0 < n := Nat.cast_pos.mpr hn_pos
  have hc_pos : (0 : ℝ) < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  set η : ℝ := (n + 1)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (by linarith)
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have h1mη_le1 : 1 - η ≤ 1 := by linarith
  let Qsa : S → Fin M → ℝ := fun s' t ↦ (1 - η) * P s a s' t.1 + η * (Fintype.card S : ℝ)⁻¹
  let Q : S → A → S → Fin M → ℝ := fun s₁ a₁ s' t ↦
    if s₁ = s ∧ a₁ = a then Qsa s' t else Ptilde s₁ a₁ s' t
  have hQsa_pos : ∀ s' t, 0 < Qsa s' t := fun s' t ↦
    add_pos_of_nonneg_of_pos (mul_nonneg h1mη_pos.le (hP.nonneg s a s' t.1)) (mul_pos hη_pos hc_pos)
  have hQ_feas : IsCCMLEFeasible ε M Q := by
    rw [isCCMLEFeasible_iff]
    refine ⟨fun s₁ a₁ s' t ↦ ?_, fun s₁ a₁ t ↦ ?_, fun s₁ a₁ s' t ht ↦ ?_⟩
    · dsimp only [Q]; split_ifs; exacts [(hQsa_pos s' t).le, hFeas.nonneg _ _ _ _]
    · dsimp only [Q]; split_ifs with hsa
      · dsimp only [Qsa]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP.sum_eq_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]; ring
      · exact hFeas.sum_eq_one s₁ a₁ t
    · dsimp only [Q]; split_ifs with hsa
      · dsimp only [Qsa]
        have hdiff : ((1 - η) * P s a s' (t + 1) + η * (Fintype.card S : ℝ)⁻¹) -
            ((1 - η) * P s a s' t + η * (Fintype.card S : ℝ)⁻¹) =
            (1 - η) * (P s a s' (t + 1) - P s a s' t) := by ring
        rw [hdiff, abs_mul, abs_of_pos h1mη_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1mη_le1).trans
          (satisfiesDriftBound_iff.mp hdrift s a s' t)
      · exact hFeas.drift s₁ a₁ s' t ht
  have hopt := hOpt_pert Q hQ_feas (fun s' t ↦ by
    dsimp only [Q]; rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc ⟨rfl, rfl⟩)]
    dsimp only [Qsa, η]
    rw [show ((n + 1) * (Fintype.card S : ℝ))⁻¹ = (n + 1)⁻¹ * (Fintype.card S : ℝ)⁻¹ from
      mul_inv_rev (n + 1) (Fintype.card S : ℝ) ▸ mul_comm (Fintype.card S : ℝ)⁻¹ (n + 1)⁻¹]
    exact le_add_of_nonneg_left (mul_nonneg h1mη_pos.le (hP.nonneg s a s' t.1)))
    (fun τ ↦ by dsimp only [Q]; split_ifs; exacts [hQsa_pos _ _, hPtilde_pos τ])
  let predSA := Finset.univ.filter fun τ : Fin T ↦ σ τ.1 = s ∧ α τ.1 = a
  let tailSA := predSA.filter fun τ : Fin T ↦ N ≤ τ.1
  let headSA := predSA.filter fun τ : Fin T ↦ ¬ N ≤ τ.1
  have hdiff_le : ((∑ τ ∈ tailSA, -Real.log (Ptilde s a (σ (τ.1 + 1)) (emb τ))) +
        ∑ τ ∈ headSA, -Real.log (Ptilde s a (σ (τ.1 + 1)) (emb τ))) -
      ((∑ τ ∈ tailSA, -Real.log (Qsa (σ (τ.1 + 1)) (emb τ))) +
        ∑ τ ∈ headSA, -Real.log (Qsa (σ (τ.1 + 1)) (emb τ))) ≤
      Real.log ((n + 1) * Fintype.card S) := by
    have hsplit : ∀ g : Fin T → ℝ, (∑ τ ∈ tailSA, g τ) + ∑ τ ∈ headSA, g τ =
        ∑ τ : Fin T, if σ τ.1 = s ∧ α τ.1 = a then g τ else 0 := fun g ↦ by
      rw [Finset.sum_filter_add_sum_filter_not predSA (fun τ ↦ N ≤ τ.1), Finset.sum_filter]
    rw [hsplit, hsplit, ← Finset.sum_sub_distrib]
    have hsub : (∑ τ : Fin T,
        ((if σ τ.1 = s ∧ α τ.1 = a then -Real.log (Ptilde s a (σ (τ.1 + 1)) (emb τ)) else 0) -
          if σ τ.1 = s ∧ α τ.1 = a then -Real.log (Qsa (σ (τ.1 + 1)) (emb τ)) else 0)) =
        (∑ τ : Fin T, -Real.log (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (emb τ))) -
          ∑ τ : Fin T, -Real.log (Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (emb τ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      dsimp only [Q]; by_cases hsa : σ τ.1 = s ∧ α τ.1 = a
      · rcases hsa with ⟨hs, ha⟩; simp [hs, ha]
      · simp [hsa]
    linarith
  set δ := -Real.log (1 - η)
  have hδ_nn : 0 ≤ δ := neg_nonneg.mpr (Real.log_nonpos h1mη_pos.le h1mη_le1)
  have hQsa_bound : ∀ s' (t : Fin M), 0 < P s a s' t.1 →
      -Real.log (Qsa s' t) ≤ -Real.log (P s a s' t.1) + δ := fun s' t hp ↦ by
    have hge : (1 - η) * P s a s' t.1 ≤ Qsa s' t := by
      dsimp only [Qsa]; linarith [mul_pos hη_pos hc_pos]
    have hlog := Real.log_le_log (mul_pos h1mη_pos hp) hge
    rw [Real.log_mul h1mη_pos.ne' hp.ne'] at hlog; linarith
  have hheadP_nn : 0 ≤ ∑ τ ∈ headSA, -Real.log (Ptilde s a (σ (τ.1 + 1)) (emb τ)) :=
    Finset.sum_nonneg fun τ hτ ↦ by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2 with ⟨hs, ha⟩
      have hp : 0 < Ptilde s a (σ (τ.1 + 1)) (emb τ) := by simpa [hs, ha] using hPtilde_pos τ
      exact neg_nonneg.mpr (Real.log_nonpos hp.le (hFeas.le_one s a _ _))
  have hheadQ_le : (∑ τ ∈ headSA, -Real.log (Qsa (σ (τ.1 + 1)) (emb τ))) ≤
      (∑ τ ∈ Finset.range N, -Real.log (P (σ τ) (α τ) (σ (τ + 1)) τ)) + (N : ℝ) * δ := by
    have h1 : (∑ τ ∈ headSA, -Real.log (Qsa (σ (τ.1 + 1)) (emb τ))) ≤
        ∑ τ ∈ headSA, (-Real.log (P (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.1) + δ) :=
      Finset.sum_le_sum fun τ hτ ↦ by
        rcases Finset.mem_filter.mp hτ with ⟨hpred, hnotN⟩
        rcases (Finset.mem_filter.mp hpred).2 with ⟨hs, ha⟩
        have hp : 0 < P s a (σ (τ.1 + 1)) (emb τ).1 := by
          rw [hemb_val τ, ← hs, ← ha]; exact hpos_init τ.1 (Nat.lt_of_not_ge hnotN)
        simpa [hemb_val τ, hs, ha] using hQsa_bound (σ (τ.1 + 1)) (emb τ) hp
    have h2 : (∑ τ ∈ headSA, (-Real.log (P (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.1) + δ)) ≤
        ∑ k ∈ Finset.range N, (-Real.log (P (σ k) (α k) (σ (k + 1)) k) + δ) := by
      rw [← Finset.sum_image (f := fun k ↦ -Real.log (P (σ k) (α k) (σ (k + 1)) k) + δ)
        (g := Fin.val) (fun _ _ _ _ h ↦ Fin.ext h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦ add_nonneg
        (neg_nonneg.mpr (Real.log_nonpos (hpos_init k (Finset.mem_range.mp hk)).le
          (hP.le_one _ _ _ _))) hδ_nn)
      rcases Finset.mem_image.mp hk with ⟨τ, hτ, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hτ).2)
    have h2' := h1.trans h2
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2'
  have hfiber : ∀ s' : S,
      (tailSA.filter (fun τ ↦ σ (τ.1 + 1) = s')).card = transCountBetween σ α N T s a s' := by
    intro s'; rw [transCountBetween_def, ← Finset.card_image_of_injective _ Fin.val_injective]
    congr 1; ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, Finset.mem_univ, true_and,
      tailSA, predSA]
    exact ⟨fun ⟨τ, ⟨⟨⟨hs, ha⟩, hN⟩, hs'⟩, hτk⟩ ↦ hτk ▸ ⟨⟨hN, τ.2⟩, hs, ha, hs'⟩,
      fun ⟨⟨hN, hT⟩, hs, ha, hs'⟩ ↦ ⟨⟨k, hT⟩, ⟨⟨⟨hs, ha⟩, hN⟩, hs'⟩, rfl⟩⟩
  have hgroup : ∀ f : S → ℝ, (∑ τ ∈ tailSA, f (σ (τ.1 + 1))) =
      ∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * f s' := fun f ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Fin T ↦ σ (τ.1 + 1))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun s' _ ↦ by
      rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]),
        Finset.sum_const, nsmul_eq_mul, hfiber s']
  have htailP_eq : (∑ τ ∈ tailSA, -Real.log (Ptilde s a (σ (τ.1 + 1)) (emb τ))) =
      ∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * -Real.log (Ptilde s a s' t₀) := by
    rw [← hgroup]
    exact Finset.sum_congr rfl fun τ hτ ↦ by
      rw [feasible_const_from_N hε_zero hFeas s a (σ (τ.1 + 1))
        (hemb_val τ ▸ (Finset.mem_filter.mp hτ).2) ht₀]
  have htailQ_le : (∑ τ ∈ tailSA, -Real.log (Qsa (σ (τ.1 + 1)) (emb τ))) ≤
      (∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * -Real.log (P s a s' N)) + n * δ := by
    have h1 : (∑ τ ∈ tailSA, -Real.log (Qsa (σ (τ.1 + 1)) (emb τ))) ≤
        ∑ τ ∈ tailSA, (-Real.log (P s a (σ (τ.1 + 1)) N) + δ) :=
      Finset.sum_le_sum fun τ hτ ↦ by
        rcases Finset.mem_filter.mp hτ with ⟨h1, hNτ⟩
        rcases (Finset.mem_filter.mp h1).2 with ⟨hs, ha⟩
        have hp_ne : P s a (σ (τ.1 + 1)) N ≠ 0 := fun hp0 ↦ by
          have hcnt := hzero_supp (σ (τ.1 + 1)) hp0
          rw [transCountBetween_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcnt
          exact hcnt (Finset.mem_Ico.mpr ⟨hNτ, τ.2⟩) ⟨hs, ha, rfl⟩
        have heti := isEventuallyTimeInvariantKernel_iff.mp hETI s a (σ (τ.1 + 1)) (emb τ).1
          (hemb_val τ ▸ hNτ)
        have hp : 0 < P s a (σ (τ.1 + 1)) (emb τ).1 :=
          heti.symm ▸ lt_of_le_of_ne (hP.nonneg _ _ _ _) (Ne.symm hp_ne)
        simpa [heti] using hQsa_bound (σ (τ.1 + 1)) (emb τ) hp
    have hcard_tail : (tailSA.card : ℝ) = n := by
      have hsum_f := hgroup (fun _ ↦ (1 : ℝ))
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum,
        sum_transCountBetween_eq_visitCountBetween] using hsum_f
    rw [Finset.sum_add_distrib, hgroup (fun s' ↦ -Real.log (P s a s' N)),
      Finset.sum_const, nsmul_eq_mul, hcard_tail] at h1
    exact h1
  have hq_pos : ∀ s', transCountBetween σ α N T s a s' ≠ 0 → 0 < Ptilde s a s' t₀ :=
    fun s' hne ↦ by
      rcases Finset.card_pos.mp (hfiber s' ▸ Nat.pos_of_ne_zero hne) with ⟨τ, hτ⟩
      rcases Finset.mem_filter.mp hτ with ⟨h1, hts'⟩
      rcases Finset.mem_filter.mp h1 with ⟨h2, hNτ⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hs, ha⟩
      rw [← feasible_const_from_N hε_zero hFeas s a s' (hemb_val τ ▸ hNτ) ht₀, ← hts']
      simpa [hs, ha] using hPtilde_pos τ
  have hδ_le : ((N : ℝ) + n) * δ ≤ (N : ℝ) + 1 := by
    have h1m : 1 - η = ((n + 1) / n)⁻¹ := by dsimp only [η]; field_simp [hn_real.ne']; ring
    have hδ_inv : δ ≤ n⁻¹ := by
      dsimp only [δ]; rw [h1m, Real.log_inv, neg_neg]
      have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < n + 1) hn_real)
      have hsub : (n + 1) / n - 1 = n⁻¹ := by field_simp [hn_real.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hδ_inv (by positivity : (0 : ℝ) ≤ (N : ℝ) + n)
    have hinv_le : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge1
    have hprod : ((N : ℝ) + n) * n⁻¹ = (N : ℝ) * n⁻¹ + 1 := by field_simp [hn_real.ne']
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hlog_le : Real.log ((n + 1) * Fintype.card S) ≤ (Fintype.card S : ℝ) + 4 * Real.sqrt n := by
    have hcard_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    rw [Real.log_mul (by linarith) hcard_pos.ne']
    have hl1 : Real.log (Fintype.card S : ℝ) ≤ Fintype.card S := by
      linarith [Real.log_le_sub_one_of_pos hcard_pos]
    have hl2 : Real.log (n + 1) ≤ 4 * Real.sqrt n := by
      have hsq : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
      have hle1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < n + 1))
      have hsq2 : Real.sqrt (n + 1) ≤ 2 * Real.sqrt n := by
        have h4 : (2 : ℝ) * Real.sqrt n = Real.sqrt ((2 * Real.sqrt n) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        rw [h4, mul_pow, Real.sq_sqrt hn_real.le]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [← hsq, Real.log_pow]; push_cast; linarith
    linarith
  set pHat : S → ℝ := fun s' ↦ (transCountBetween σ α N T s a s' : ℝ) / n
  set C : ℝ := (∑ τ ∈ Finset.range N, -Real.log (P (σ τ) (α τ) (σ (τ + 1)) τ)) +
    (N : ℝ) + 1 + Fintype.card S
  have hpHat_pos_q : ∀ s', pHat s' ≠ 0 → 0 < Ptilde s a s' t₀ := fun s' hp ↦
    hq_pos s' fun hc0 ↦ hp (by simp [pHat, hc0])
  have hpHat_pos_p : ∀ s', pHat s' ≠ 0 → 0 < P s a s' N := fun s' hp ↦ by
    by_contra hle
    exact hp (by simp [pHat, hzero_supp s' (le_antisymm (not_lt.mp hle) (hP.nonneg s a s' N))])
  have hkl_diff : discreteKLDiv pHat (fun s' ↦ Ptilde s a s' t₀) -
      discreteKLDiv pHat (fun s' ↦ P s a s' N) =
      ((∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * -Real.log (Ptilde s a s' t₀)) -
        ∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * -Real.log (P s a s' N)) / n := by
    rw [discreteKLDiv_def, discreteKLDiv_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    by_cases hp0 : pHat s' = 0
    · simp [hp0, (div_eq_zero_iff.mp hp0).resolve_right hn_real.ne']
    · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hp0 hc),
        ite_eq_right_iff.mpr fun hc ↦ False.elim (hp0 hc)]
      have hpp : 0 < pHat s' :=
        lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) hn_real.le) (Ne.symm hp0)
      rw [Real.log_div hpp.ne' (hpHat_pos_q s' hp0).ne',
        Real.log_div hpp.ne' (hpHat_pos_p s' hp0).ne']
      dsimp only [pHat]; field_simp [hn_real.ne']; ring
  have hkl_le : discreteKLDiv pHat (fun s' ↦ Ptilde s a s' t₀) ≤
      C / n + 4 / Real.sqrt n + discreteKLDiv pHat (fun s' ↦ P s a s' N) := by
    have hnum : (∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * -Real.log (Ptilde s a s' t₀)) -
        (∑ s' : S, (transCountBetween σ α N T s a s' : ℝ) * -Real.log (P s a s' N)) ≤
        C + 4 * Real.sqrt n := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hn_real.le
    have hsq_div : (C + 4 * Real.sqrt n) / n = C / n + 4 / Real.sqrt n := by
      have hne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_real).ne'
      rw [add_div]; congr 1
      rw [div_eq_div_iff hn_real.ne' hne]; nlinarith [Real.mul_self_sqrt hn_real.le]
    linarith
  have hsq_pq : ∑ s' : S, (pHat s' - Ptilde s a s' t₀) ^ 2 ≤
      4 * discreteKLDiv pHat (fun s' ↦ Ptilde s a s' t₀) :=
    sq_dist_le_four_mul_discreteKLDiv (fun _ ↦ div_nonneg (Nat.cast_nonneg _) hn_real.le)
      (fun s' ↦ hFeas.nonneg s a s' t₀)
      (by dsimp only [pHat]; rw [← Finset.sum_div, ← Nat.cast_sum,
        sum_transCountBetween_eq_visitCountBetween, div_self hn_real.ne'])
      (hFeas.sum_eq_one s a t₀) fun s' hq0 ↦ by by_contra hp; linarith [hpHat_pos_q s' hp]
  have htri : ∑ s' : S, (Ptilde s a s' t₀ - P s a s' N) ^ 2 ≤
      2 * ∑ s' : S, (pHat s' - Ptilde s a s' t₀) ^ 2 +
        2 * ∑ s' : S, (pHat s' - P s a s' N) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s' _ ↦ by
      nlinarith [sq_nonneg ((pHat s' - Ptilde s a s' t₀) + (pHat s' - P s a s' N))]
  have hsq : ∑ s' : S, (Ptilde s a s' t₀ - P s a s' N) ^ 2 ≤
      8 * (C / n + 4 / Real.sqrt n + discreteKLDiv pHat (fun s' ↦ P s a s' N)) +
        2 * ∑ s' : S, (pHat s' - P s a s' N) ^ 2 := by linarith
  have hrad_nn := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hsq
  dsimp only [etiMasterRadius, C, pHat, n] at hsq hrad_nn ⊢
  rwa [Real.sq_sqrt hrad_nn]

private lemma ccmle_sq_le_etiMasterRadius_sq {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {ε : ℕ → ℝ} (hdrift : SatisfiesDriftBound P ε) {N T : ℕ} (hε_zero : ∀ t ≥ N, ε t = 0)
    {σ : ℕ → S} {α : ℕ → A} (hpos_init : ∀ τ < N, 0 < P (σ τ) (α τ) (σ (τ + 1)) τ)
    {s : S} {a : A}
    (hzero_supp : ∀ s' : S, P s a s' N = 0 → transCountBetween σ α N T s a s' = 0)
    (hn_pos : 0 < visitCountBetween σ α N T s a)
    {Ptilde : S → A → S → Fin T → ℝ} (hCCMLE : IsCCMLE σ α ε T Ptilde)
    (t₀ : Fin T) (ht₀ : N ≤ t₀.1) :
    ∑ s' : S, (Ptilde s a s' t₀ - P s a s' N) ^ 2 ≤ (etiMasterRadius P σ α N T s a) ^ 2 := by
  rcases isCCMLE_iff.mp hCCMLE with ⟨hFeas, hOpt⟩
  have hε_nn : ∀ t, 0 ≤ ε t := fun t ↦
    (abs_nonneg _).trans (satisfiesDriftBound_iff.mp hdrift s a s t)
  have _ : Nonempty S := ⟨s⟩
  have hc_pos : (0 : ℝ) < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hlt_top : negLogLikelihood σ α T Ptilde < ⊤ := by
    refine (hOpt _ (isCCMLEFeasible_uniformCCMLETable hε_nn T)).trans_lt ?_
    rw [negLogLikelihood_def, neg_ennreal_log_sum_coe Finset.univ (fun _ _ ↦ by
      rw [uniformCCMLETable_apply]; exact hc_pos)]
    exact EReal.coe_lt_top _
  have hPtilde_pos : ∀ τ : Fin T, 0 < Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ := fun τ ↦
    pos_of_neg_ennreal_log_sum_lt_top Finset.univ
      (fun j : Fin T ↦ Ptilde (σ j.1) (α j.1) (σ (j.1 + 1)) j)
      (fun _ _ ↦ hFeas.le_one _ _ _ _) (negLogLikelihood_def σ α T Ptilde ▸ hlt_top)
      (Finset.mem_univ τ)
  refine sq_dist_le_etiMasterRadius_sq hP hdrift hε_zero hpos_init hzero_supp hn_pos hFeas
    (fun τ ↦ τ) (fun _ ↦ rfl) hPtilde_pos t₀ ht₀ fun Q hQ_feas _ hQ_pos ↦ ?_
  have hopt := hOpt Q hQ_feas
  rw [negLogLikelihood_def, negLogLikelihood_def,
    neg_ennreal_log_sum_coe Finset.univ (fun τ _ ↦ hPtilde_pos τ),
    neg_ennreal_log_sum_coe Finset.univ (fun τ _ ↦ hQ_pos τ), EReal.coe_le_coe_iff] at hopt
  have hlog_nn : 0 ≤ Real.log (((visitCountBetween σ α N T s a : ℝ) + 1) * Fintype.card S) :=
    Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (visitCountBetween σ α N T s a : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (visitCountBetween σ α N T s a)]
      have h2 : (1 : ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
      nlinarith)
  linarith

private lemma tendsto_etiMasterRadius_zero {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {σ : ℕ → S} {α : ℕ → A} {N : ℕ} {s : S} {a : A}
    (hzero_supp : ∀ s' : S, P s a s' N = 0 → ∀ T : ℕ, transCountBetween σ α N T s a s' = 0)
    (hfreq : ∀ s' : S, Tendsto (fun T : ℕ ↦
      (transCountBetween σ α N T s a s' : ℝ) / (visitCountBetween σ α N T s a : ℝ))
      atTop (𝓝 (P s a s' N)))
    (hvis_tail : Tendsto (fun T ↦ visitCountBetween σ α N T s a) atTop atTop) :
    Tendsto (fun T : ℕ ↦ etiMasterRadius P σ α N T s a) atTop (𝓝 0) := by
  have hn_real : Tendsto (fun T : ℕ ↦ (visitCountBetween σ α N T s a : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hvis_tail
  have hsqrt_top : Tendsto (fun T : ℕ ↦ Real.sqrt (visitCountBetween σ α N T s a : ℝ))
      atTop atTop := by
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [hn_real.eventually_ge_atTop ((max b 0) ^ 2)] with T hT
    exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)) ▸ Real.sqrt_le_sqrt hT)
  let C : ℝ := (∑ τ ∈ Finset.range N, -Real.log (P (σ τ) (α τ) (σ (τ + 1)) τ)) +
    (N : ℝ) + 1 + Fintype.card S
  have hC_div : Tendsto (fun T : ℕ ↦ C / (visitCountBetween σ α N T s a : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hn_real)
  have h4_div : Tendsto (fun T : ℕ ↦ 4 / Real.sqrt (visitCountBetween σ α N T s a : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_top)
  have hsum_tendsto : ∀ (g : S → ℕ → ℝ), (∀ s' : S, Tendsto (g s') atTop (𝓝 0)) →
      Tendsto (fun T : ℕ ↦ ∑ s' : S, g s' T) atTop (𝓝 0) := fun g hg ↦ by
    have haux : ∀ u : Finset S, Tendsto (fun T : ℕ ↦ ∑ s' ∈ u, g s' T) atTop (𝓝 0) := fun u ↦ by
      induction u using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simpa [Finset.sum_cons] using (hg a).add ih
    exact haux Finset.univ
  have hkl_zero : Tendsto (fun T : ℕ ↦
      discreteKLDiv (fun s' ↦ (transCountBetween σ α N T s a s' : ℝ) /
        (visitCountBetween σ α N T s a : ℝ)) (fun s' ↦ P s a s' N)) atTop (𝓝 0) := by
    simp_rw [discreteKLDiv_def]
    refine hsum_tendsto _ fun s' ↦ ?_
    by_cases hp0 : P s a s' N = 0
    · exact tendsto_const_nhds.congr fun T ↦ by simp [hzero_supp s' hp0 T]
    · have hp_pos : 0 < P s a s' N := lt_of_le_of_ne (hP.nonneg s a s' N) (Ne.symm hp0)
      have hcont : ContinuousAt (fun u : ℝ ↦ u * Real.log (u / P s a s' N)) (P s a s' N) :=
        continuousAt_id.mul
          ((continuousAt_id.div_const (P s a s' N)).log (div_self hp0 ▸ one_ne_zero))
      have hlim : Tendsto (fun T : ℕ ↦
          ((transCountBetween σ α N T s a s' : ℝ) / (visitCountBetween σ α N T s a : ℝ)) *
            Real.log (((transCountBetween σ α N T s a s' : ℝ) /
              (visitCountBetween σ α N T s a : ℝ)) / P s a s' N)) atTop (𝓝 0) := by
        simpa [Function.comp_def, div_self hp0] using hcont.tendsto.comp (hfreq s')
      refine hlim.congr' ?_
      filter_upwards [(hfreq s').eventually (Ioi_mem_nhds (half_lt_self hp_pos))] with T hTgt
      have hne : (transCountBetween σ α N T s a s' : ℝ) /
          (visitCountBetween σ α N T s a : ℝ) ≠ 0 := by linarith
      exact (ite_eq_right_iff.mpr fun hc ↦ False.elim (hne hc)).symm
  have hsq_zero := hsum_tendsto
    (fun s' T ↦ ((transCountBetween σ α N T s a s' : ℝ) /
      (visitCountBetween σ α N T s a : ℝ) - P s a s' N) ^ 2)
    fun s' ↦ by simpa using ((hfreq s').sub_const (P s a s' N)).pow 2
  have hinner : Tendsto (fun T : ℕ ↦
      8 * (C / (visitCountBetween σ α N T s a : ℝ) +
        4 / Real.sqrt (visitCountBetween σ α N T s a : ℝ) +
        discreteKLDiv (fun s' ↦ (transCountBetween σ α N T s a s' : ℝ) /
          (visitCountBetween σ α N T s a : ℝ)) (fun s' ↦ P s a s' N)) +
      2 * ∑ s' : S, ((transCountBetween σ α N T s a s' : ℝ) /
        (visitCountBetween σ α N T s a : ℝ) - P s a s' N) ^ 2) atTop (𝓝 0) := by
    simpa using (((hC_div.add h4_div).add hkl_zero).const_mul 8).add (hsq_zero.const_mul 2)
  have hsqrt : Tendsto (fun T : ℕ ↦ etiMasterRadius P σ α N T s a) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).congr fun T ↦ rfl
  rwa [Real.sqrt_zero] at hsqrt

/-- Deterministic ETI CCMLE convergence theorem: along any trajectory `(σ, α)` with positive true
probabilities on `[0, N)`, zero occurrences of null-probability tail transitions, unbounded visits
`visitCount σ α T s a → ∞`, and converging tail empirical frequencies
`#_N^T(s,a,s') / #_N^T(s,a) → P(s,a,s',N)`, every sequence of CCMLEs `Ptilde T` satisfies
`Ptilde T s a s' (T - 1) → P(s, a, s', N)`. -/
theorem tendsto_ccmle_of_tail_freq_tendsto {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {ε : ℕ → ℝ} (hdrift : SatisfiesDriftBound P ε)
    {N : ℕ} (hε_zero : ∀ t ≥ N, ε t = 0)
    {σ : ℕ → S} {α : ℕ → A}
    (hpos_init : ∀ τ < N, 0 < P (σ τ) (α τ) (σ (τ + 1)) τ)
    {s : S} {a : A}
    (hzero_supp : ∀ s' : S, P s a s' N = 0 → ∀ T : ℕ, transCountBetween σ α N T s a s' = 0)
    (hfreq : ∀ s' : S, Tendsto (fun T : ℕ ↦
      (transCountBetween σ α N T s a s' : ℝ) / (visitCountBetween σ α N T s a : ℝ))
      atTop (𝓝 (P s a s' N)))
    (hvis : Tendsto (fun T ↦ visitCount σ α T s a) atTop atTop)
    {Ptilde : (T : ℕ) → S → A → S → Fin T → ℝ}
    (hCCMLE : ∀ T : ℕ, IsCCMLE σ α ε T (Ptilde T)) (s' : S) :
    Tendsto (fun T : ℕ ↦
      if hT : 0 < T then Ptilde T s a s' ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ else 0)
      atTop (𝓝 (P s a s' N)) := by
  have hvis_tail := visitCountBetween_tendsto_atTop (N := N) hvis
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_etiMasterRadius_zero hP hzero_supp hfreq hvis_tail)
  filter_upwards [eventually_gt_atTop N, hvis_tail.eventually_gt_atTop 0] with T hTN hn_pos
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hTN
  split_ifs; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  have hbnd := ccmle_sq_le_etiMasterRadius_sq hP hdrift hε_zero hpos_init
    (fun s'' hs'' ↦ hzero_supp s'' hs'' T) hn_pos (hCCMLE T)
    ⟨T - 1, Nat.sub_lt hT_pos zero_lt_one⟩ (Nat.le_sub_one_of_lt hTN)
  exact (Real.sqrt_le_sqrt ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ s')).trans hbnd)).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))

/-- Asymptotic consistency of Change-Conscious Maximum Likelihood Estimation in eventually
time-invariant TVMDPs: if there exists `N` such that `ε_t = 0` for all `t ≥ N`, then along any
policy `π` from initial state `s₀`, almost surely under `tvmdpTrajMeasure hP s₀ π`, on the event
`visitCount ω (policyActionAt π ω) T s a → ∞`, every sequence of CCMLEs `Ptilde T` satisfies
`Ptilde T s a s' (T - 1) - P s a s' (T - 1) → 0` as `T → ∞`. -/
theorem ae_tendsto_ccmle_eti {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {ε : ℕ → ℝ} (hdrift : SatisfiesDriftBound P ε)
    (hETI_ε : ∃ N : ℕ, ∀ t ≥ N, ε t = 0)
    (s₀ : S) (π : HistoryPolicy S A) (s : S) (a : A) (s' : S) :
    let _ : MeasurableSpace S := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      Tendsto (fun T ↦ visitCount ω (policyActionAt π ω) T s a) atTop atTop →
        ∀ Ptilde : (T : ℕ) → S → A → S → Fin T → ℝ,
          (∀ T : ℕ, IsCCMLE ω (policyActionAt π ω) ε T (Ptilde T)) →
            Tendsto (fun T : ℕ ↦
              if hT : 0 < T then
                Ptilde T s a s' ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ - P s a s' (T - 1)
              else 0) atTop (𝓝 0) := by
  intro _; rcases hETI_ε with ⟨N, hε_zero⟩
  have hETI := hdrift.eventuallyTimeInvariant_of_eq_zero hε_zero
  filter_upwards [ae_forall_pos_prob_along_run hP s₀ π,
    ae_all_iff.mpr (fun s'' : S ↦ ae_tendsto_tail_empirical_freq_of_eti hP hETI s₀ π s a s'')]
    with ω hpos hall hvis Ptilde hCCMLE
  have hsub := (tendsto_ccmle_of_tail_freq_tendsto hP hdrift hε_zero
    (fun τ _ ↦ hpos τ) (fun s'' hs'' ↦ (hall s'').1 hs'')
    (fun s'' ↦ (hall s'').2 hvis) hvis hCCMLE s').sub_const (P s a s' N)
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop N] with T hTN
  have hT_pos : 0 < T := Nat.zero_lt_of_lt hTN
  split_ifs
  rw [isEventuallyTimeInvariantKernel_iff.mp hETI s a s' (T - 1) (Nat.le_sub_one_of_lt hTN)]

end KLSqueeze

section ETIUncertainty

private lemma isCCMLE_restrictFinSucc_of_isExtendedCCMLE {S A : Type*} [Fintype S]
    {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} (hε_nn : ∀ t, 0 ≤ ε t) {T : ℕ}
    {Ptilde : S → A → S → Fin (T + 1) → ℝ} (hExt : IsExtendedCCMLE σ α ε T Ptilde) :
    IsCCMLE σ α ε T (restrictFinSucc T Ptilde) := by
  rcases isExtendedCCMLE_iff.mp hExt with ⟨hFeasExt, hOptExt⟩
  rw [isCCMLEExtendedFeasible_iff] at hFeasExt
  have hFeas : IsCCMLEFeasible ε T (restrictFinSucc T Ptilde) := by
    rw [isCCMLEFeasible_iff]
    refine ⟨fun s a s' t ↦ ?_, fun s a t ↦ ?_, fun s a s' t ht ↦ ?_⟩
    · rw [restrictFinSucc_apply]; exact hFeasExt.nonneg s a s' t.castSucc
    · simp_rw [restrictFinSucc_apply]; exact hFeasExt.sum_eq_one s a t.castSucc
    · simp only [restrictFinSucc_apply]; exact hFeasExt.drift s a s' t (Nat.lt_succ_of_lt ht)
  refine isCCMLE_iff.mpr ⟨hFeas, fun Q hQ ↦ ?_⟩
  by_cases hT0 : T = 0
  · subst hT0; simp [negLogLikelihood_def]
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT0
    let Qext : S → A → S → Fin (T + 1) → ℝ := fun s a s' t ↦
      if ht : t.1 < T then Q s a s' ⟨t.1, ht⟩ else Q s a s' ⟨T - 1, Nat.sub_lt hT_pos zero_lt_one⟩
    have hQext_feas : IsCCMLEExtendedFeasible ε T Qext := by
      rw [isCCMLEExtendedFeasible_iff, isCCMLEFeasible_iff]
      refine ⟨fun s a s' t ↦ ?_, fun s a t ↦ ?_, fun s a s' t ht ↦ ?_⟩
      · dsimp only [Qext]; split_ifs <;> exact hQ.nonneg s a s' _
      · dsimp only [Qext]; by_cases hlt : t.1 < T <;> simp [hlt, hQ.sum_eq_one]
      · dsimp only [Qext]; by_cases hlt : t + 1 < T
        · simpa [hlt, Nat.lt_of_succ_lt hlt] using hQ.drift s a s' t hlt
        · have ht_eq : t = T - 1 := by omega
          subst ht_eq; simp [hlt, Nat.sub_lt hT_pos zero_lt_one, hε_nn (T - 1)]
    have hrestrict : restrictFinSucc T Qext = Q := by
      ext s a s' t; rw [restrictFinSucc_apply]; dsimp only [Qext]; split_ifs with ht
      · rfl
      · exact False.elim (ht t.2)
    rw [← hrestrict]; exact hOptExt Qext hQext_feas

private lemma augmented_sq_le_etiMasterRadius_sq {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {ε : ℕ → ℝ} (hdrift : SatisfiesDriftBound P ε)
    {N T : ℕ} (hNT : N ≤ T) (hε_zero : ∀ t ≥ N, ε t = 0)
    {σ : ℕ → S} {α : ℕ → A} (hpos_init : ∀ τ < N, 0 < P (σ τ) (α τ) (σ (τ + 1)) τ)
    {s s'' : S} {a : A}
    (hzero_supp : ∀ s' : S, P s a s' N = 0 → transCountBetween σ α N T s a s' = 0)
    (hn_pos : 0 < visitCountBetween σ α N T s a)
    {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (hAug : IsAugmentedCCMLE σ α ε T s a s'' Ptilde) :
    ∑ s' : S, (Ptilde s a s' (Fin.last T) - P s a s' N) ^ 2 ≤
      (etiMasterRadius P σ α N T s a) ^ 2 := by
  rcases isAugmentedCCMLE_iff.mp hAug with ⟨hFeas, hOpt⟩
  have hε_nn : ∀ t, 0 ≤ ε t := fun t ↦
    (abs_nonneg _).trans (satisfiesDriftBound_iff.mp hdrift s a s t)
  have _ : Nonempty S := ⟨s⟩
  have hc_pos : (0 : ℝ) < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hlt_top : augmentedNegLogLikelihood σ α T s a s'' Ptilde < ⊤ := by
    refine (hOpt _ (isCCMLEFeasible_uniformCCMLETable hε_nn (T + 1))).trans_lt ?_
    rw [augmentedNegLogLikelihood_def, neg_ennreal_log_sum_coe Finset.univ (fun _ _ ↦ by
      rw [uniformCCMLETable_apply]; exact hc_pos),
      show -ENNReal.log (ENNReal.ofReal (uniformCCMLETable (T + 1) s a s'' (Fin.last T))) =
        ((-Real.log (Fintype.card S : ℝ)⁻¹ : ℝ) : EReal) from by
        rw [uniformCCMLETable_apply, ENNReal.log_ofReal_of_pos hc_pos, EReal.coe_neg],
      ← EReal.coe_add]
    exact EReal.coe_lt_top _
  have hlast_nn : 0 ≤ -ENNReal.log (ENNReal.ofReal (Ptilde s a s'' (Fin.last T))) :=
    EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr
      (ENNReal.ofReal_le_one.mpr (hFeas.le_one _ _ _ _)))
  have hsum_nn : 0 ≤ ∑ τ : Fin T, -ENNReal.log
      (ENNReal.ofReal (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc)) :=
    Finset.sum_nonneg fun _ _ ↦ EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr
      (ENNReal.ofReal_le_one.mpr (hFeas.le_one _ _ _ _)))
  have hsum_lt : (∑ τ : Fin T, -ENNReal.log
      (ENNReal.ofReal (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc))) < ⊤ :=
    (le_add_of_nonneg_right hlast_nn).trans_lt
      (augmentedNegLogLikelihood_def σ α T s a s'' Ptilde ▸ hlt_top)
  have hPtilde_pos : ∀ τ : Fin T, 0 < Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc := fun τ ↦
    pos_of_neg_ennreal_log_sum_lt_top Finset.univ
      (fun j : Fin T ↦ Ptilde (σ j.1) (α j.1) (σ (j.1 + 1)) j.castSucc)
      (fun _ _ ↦ hFeas.le_one _ _ _ _) hsum_lt (Finset.mem_univ τ)
  have hPtilde_last_pos : 0 < Ptilde s a s'' (Fin.last T) := by
    by_contra hle
    have hle2 : (⊤ : EReal) ≤ augmentedNegLogLikelihood σ α T s a s'' Ptilde := by
      rw [augmentedNegLogLikelihood_def, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle),
        ENNReal.log_zero, EReal.neg_bot]
      exact le_add_of_nonneg_of_le hsum_nn le_rfl
    exact (lt_of_le_of_lt hle2 hlt_top).false
  refine sq_dist_le_etiMasterRadius_sq hP hdrift hε_zero hpos_init hzero_supp hn_pos hFeas
    Fin.castSucc (fun _ ↦ rfl) hPtilde_pos (Fin.last T) hNT fun Q hQ_feas hQ_sa_lb hQ_pos ↦ ?_
  have hinv_pos : 0 < (((visitCountBetween σ α N T s a : ℝ) + 1) * Fintype.card S)⁻¹ :=
    inv_pos.mpr (mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos))
  have hQ_last_pos : 0 < Q s a s'' (Fin.last T) := hinv_pos.trans_le (hQ_sa_lb s'' (Fin.last T))
  have hopt := hOpt Q hQ_feas
  rw [augmentedNegLogLikelihood_def, augmentedNegLogLikelihood_def,
    neg_ennreal_log_sum_coe Finset.univ (fun τ _ ↦ hPtilde_pos τ),
    neg_ennreal_log_sum_coe Finset.univ (fun τ _ ↦ hQ_pos τ),
    show -ENNReal.log (ENNReal.ofReal (Ptilde s a s'' (Fin.last T))) =
      ((-Real.log (Ptilde s a s'' (Fin.last T)) : ℝ) : EReal) from by
      rw [ENNReal.log_ofReal_of_pos hPtilde_last_pos, EReal.coe_neg],
    show -ENNReal.log (ENNReal.ofReal (Q s a s'' (Fin.last T))) =
      ((-Real.log (Q s a s'' (Fin.last T)) : ℝ) : EReal) from by
      rw [ENNReal.log_ofReal_of_pos hQ_last_pos, EReal.coe_neg],
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hopt
  have hlast_Ptilde_nn : 0 ≤ -Real.log (Ptilde s a s'' (Fin.last T)) :=
    neg_nonneg.mpr (Real.log_nonpos hPtilde_last_pos.le (hFeas.le_one s a s'' (Fin.last T)))
  have hlog_Q_le : -Real.log (Q s a s'' (Fin.last T)) ≤
      Real.log (((visitCountBetween σ α N T s a : ℝ) + 1) * Fintype.card S) := by
    have hlog := Real.log_le_log hinv_pos (hQ_sa_lb s'' (Fin.last T))
    rw [Real.log_inv] at hlog; linarith
  linarith

/-- Almost-sure vanishing of CCMLE estimate uncertainty in eventually time-invariant TVMDPs: if
there exists `N` such that `ε_t = 0` for all `t ≥ N`, then along any policy `π` from initial state
`s₀`, almost surely under `tvmdpTrajMeasure hP s₀ π`, on the event
`visitCount ω (policyActionAt π ω) T s a → ∞`, the estimate uncertainty
`ccmleUncertainty ω (policyActionAt π ω) ε T s a (Fin.last T)` converges to `0` as `T → ∞`. -/
theorem ae_tendsto_ccmleUncertainty_zero_of_eti {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    {ε : ℕ → ℝ} (hdrift : SatisfiesDriftBound P ε)
    (hETI_ε : ∃ N : ℕ, ∀ t ≥ N, ε t = 0)
    (s₀ : S) (π : HistoryPolicy S A) (s : S) (a : A) :
    let _ : MeasurableSpace S := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      Tendsto (fun T ↦ visitCount ω (policyActionAt π ω) T s a) atTop atTop →
        Tendsto (fun T : ℕ ↦
          ccmleUncertainty ω (policyActionAt π ω) ε T s a (Fin.last T))
          atTop (𝓝 0) := by
  intro _; rcases hETI_ε with ⟨N, hε_zero⟩
  have hETI := hdrift.eventuallyTimeInvariant_of_eq_zero hε_zero
  have hε_nn : ∀ t, 0 ≤ ε t := fun t ↦
    (abs_nonneg _).trans (satisfiesDriftBound_iff.mp hdrift s a s t)
  filter_upwards [ae_forall_pos_prob_along_run hP s₀ π,
    ae_all_iff.mpr (fun s' : S ↦ ae_tendsto_tail_empirical_freq_of_eti hP hETI s₀ π s a s')]
    with ω hpos hall hvis
  let α := policyActionAt π ω
  have hvis_tail := visitCountBetween_tendsto_atTop (N := N) hvis
  have hr_lim : Tendsto (fun T : ℕ ↦ 2 * etiMasterRadius P ω α N T s a) atTop (𝓝 0) := by
    simpa using (tendsto_etiMasterRadius_zero hP
      (fun s' hs' ↦ (hall s').1 hs') (fun s' ↦ (hall s').2 hvis) hvis_tail).const_mul 2
  let pTrue : EuclideanSpace ℝ S := WithLp.toLp 2 (fun s' ↦ P s a s' N)
  refine squeeze_zero' (Filter.Eventually.of_forall fun T ↦ by
      rw [ccmleUncertainty_def]; exact le_max_of_le_right Metric.diam_nonneg) ?_ hr_lim
  filter_upwards [eventually_gt_atTop N, hvis_tail.eventually_gt_atTop 0] with T hTN hn_pos
  have hrad_nn : 0 ≤ etiMasterRadius P ω α N T s a := Real.sqrt_nonneg _
  have hx_dist : ∀ x ∈ ccmleSlicePolytope ω α ε T s a (Fin.last T),
      dist x pTrue ≤ etiMasterRadius P ω α N T s a := by
    intro x hx; rcases mem_ccmleSlicePolytope_iff.mp hx with ⟨Ptilde, hExt, rfl⟩
    have hFeasExt := isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hExt).1
    let tLast : Fin T := ⟨T - 1, Nat.sub_lt (Nat.zero_lt_of_lt hTN) zero_lt_one⟩
    have htLast : N ≤ tLast.1 := Nat.le_sub_one_of_lt hTN
    have hconst : ∀ s', Ptilde s a s' (Fin.last T) = restrictFinSucc T Ptilde s a s' tLast :=
      fun s' ↦ by
        rw [restrictFinSucc_apply]
        exact feasible_const_from_N hε_zero hFeasExt s a s' hTN.le htLast
    rw [EuclideanSpace.dist_eq]
    have hsum_eq : (∑ s' : S, dist (WithLp.toLp 2 (fun s'' ↦ Ptilde s a s'' (Fin.last T)) s')
        (pTrue s') ^ 2) = ∑ s' : S, (restrictFinSucc T Ptilde s a s' tLast - P s a s' N) ^ 2 :=
      Finset.sum_congr rfl fun s' _ ↦ by simp [pTrue, Real.dist_eq, sq_abs, hconst s']
    rw [hsum_eq]
    exact (Real.sqrt_le_sqrt (ccmle_sq_le_etiMasterRadius_sq hP hdrift hε_zero
      (fun τ _ ↦ hpos τ) (fun s' hs' ↦ (hall s').1 hs' T) hn_pos
      (isCCMLE_restrictFinSucc_of_isExtendedCCMLE hε_nn hExt) tLast htLast)).trans_eq
      (Real.sqrt_sq hrad_nn)
  have hy_dist : ∀ s'' : S, ∀ y ∈ augmentedSlicePolytope ω α ε T s a s'' (Fin.last T),
      dist y pTrue ≤ etiMasterRadius P ω α N T s a := by
    intro s'' y hy; rcases mem_augmentedSlicePolytope_iff.mp hy with ⟨Ptilde, hAug, rfl⟩
    rw [EuclideanSpace.dist_eq]
    have hsum_eq : (∑ s' : S, dist (WithLp.toLp 2 (fun s₁ ↦ Ptilde s a s₁ (Fin.last T)) s')
        (pTrue s') ^ 2) = ∑ s' : S, (Ptilde s a s' (Fin.last T) - P s a s' N) ^ 2 :=
      Finset.sum_congr rfl fun s' _ ↦ by simp [pTrue, Real.dist_eq, sq_abs]
    rw [hsum_eq]
    exact (Real.sqrt_le_sqrt (augmented_sq_le_etiMasterRadius_sq hP hdrift hTN.le hε_zero
      (fun τ _ ↦ hpos τ) (fun s' hs' ↦ (hall s').1 hs' T) hn_pos hAug)).trans_eq
      (Real.sqrt_sq hrad_nn)
  have hdiam_le : Metric.diam (ccmleSlicePolytope ω α ε T s a (Fin.last T)) ≤
      2 * etiMasterRadius P ω α N T s a :=
    Metric.diam_le_of_forall_dist_le (by positivity) fun x hx x' hx' ↦ by
      linarith [dist_triangle_right x x' pTrue, hx_dist x hx, hx_dist x' hx']
  have hsens_le : ccmleSensitivity ω α ε T s a (Fin.last T) ≤
      2 * etiMasterRadius P ω α N T s a := by
    rw [ccmleSensitivity_def]
    set S_dist := {r : ℝ | ∃ s'' : S, ∃ x ∈ ccmleSlicePolytope ω α ε T s a (Fin.last T),
      ∃ y ∈ augmentedSlicePolytope ω α ε T s a s'' (Fin.last T), r = dist x y}
    by_cases hne : S_dist.Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨s'', x, hx, y, hy, rfl⟩
      linarith [dist_triangle_right x y pTrue, hx_dist x hx, hy_dist s'' y hy]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity
  rw [ccmleUncertainty_def]; exact max_le hsens_le hdiam_le

end ETIUncertainty

end Papers.arxiv_1911_12976

end
