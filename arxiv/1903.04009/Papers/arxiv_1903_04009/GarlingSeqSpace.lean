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

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Papers.arxiv_1903_04009.FunctionSpaces
public import Papers.arxiv_1903_04009.MeasureIso

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.OrderIsoNat

/-!
# Garling Sequence Spaces `g(w, p)`

Formalization of the Garling sequence spaces `g(w, p)`, their `MO`-characterization
(`Proposition 3.1`), completeness, and subrearrangement-invariance from Section 3 of Ben Wallis,
*"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean
axioms:

- **Garling sequence weights**: `IsGarlingSeqWeight`, `garlingWeightSum`, and `harmonicWeight`.
- **`MO`-characterization (`Proposition 3.1`)**: `garlingSeqNorm`, `garlingSeqMOExpr`, and
  `garlingSeqMOExpr_eq_garlingSeqNorm`.
- **Banach function space structure and subrearrangement-invariance**:
  `garlingSeqFunctionNorm`, `GarlingSeqSpace`, `instCompleteSpaceGarlingSeqSpace`, and
  `isSubrearrangementInvariant_garlingSeqFunctionNorm`.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Garling Sequence Weights -/

/-- A weight sequence `w : ℕ → ℝ` for a Garling sequence space `g(w, p)`: strictly positive,
nonincreasing, tending to `0`, and not summable (`w ∈ c₀ \ ℓ₁`). -/
structure IsGarlingSeqWeight (w : ℕ → ℝ) : Prop where
  /-- Every weight term is strictly positive. -/
  pos : ∀ k : ℕ, 0 < w k
  /-- The weight sequence is nonincreasing. -/
  antitone : Antitone w
  /-- The weight sequence tends to `0`. -/
  tendsto_zero : Tendsto w atTop (𝓝 0)
  /-- The weight sequence is not summable. -/
  not_summable : ¬ Summable w

@[simp] theorem isGarlingSeqWeight_iff (w : ℕ → ℝ) :
    IsGarlingSeqWeight w ↔
      (∀ k : ℕ, 0 < w k) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧ ¬ Summable w :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem IsGarlingSeqWeight.nonneg {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) (k : ℕ) :
    0 ≤ w k :=
  (hw.pos k).le

/-- Partial weight sum `∑ k < n, w k`. -/
def garlingWeightSum (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, w k

theorem garlingWeightSum_def (w : ℕ → ℝ) (n : ℕ) :
    garlingWeightSum w n = ∑ k ∈ Finset.range n, w k := by
  unfold garlingWeightSum; rfl

@[simp] theorem garlingWeightSum_zero (w : ℕ → ℝ) : garlingWeightSum w 0 = 0 := by
  simp [garlingWeightSum]

theorem garlingWeightSum_succ (w : ℕ → ℝ) (n : ℕ) :
    garlingWeightSum w (n + 1) = garlingWeightSum w n + w n := by
  simp [garlingWeightSum, Finset.sum_range_succ]

theorem garlingWeightSum_nonneg {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) (n : ℕ) :
    0 ≤ garlingWeightSum w n :=
  Finset.sum_nonneg fun k _ => hw.nonneg k

theorem garlingWeightSum_pos {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) {n : ℕ} (hn : 0 < n) :
    0 < garlingWeightSum w n :=
  Finset.sum_pos (fun k _ => hw.pos k) ⟨0, Finset.mem_range.2 hn⟩

theorem garlingWeightSum_strictMono {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) :
    StrictMono (garlingWeightSum w) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [garlingWeightSum_succ]
    exact lt_add_of_pos_right _ (hw.pos n)

theorem garlingWeightSum_monotone {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) :
    Monotone (garlingWeightSum w) :=
  (garlingWeightSum_strictMono hw).monotone

theorem garlingWeightSum_mul_le_sum {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) (n : ℕ) :
    (n : ℝ) * w n ≤ garlingWeightSum w n := by
  calc (n : ℝ) * w n
    _ = ∑ _k ∈ Finset.range n, w n := by simp
    _ ≤ ∑ k ∈ Finset.range n, w k :=
        Finset.sum_le_sum fun k hk => hw.antitone (Finset.mem_range.1 hk).le
    _ = garlingWeightSum w n := (garlingWeightSum_def w n).symm

theorem tendsto_garlingWeightSum_atTop {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w) :
    Tendsto (garlingWeightSum w) atTop atTop := by
  have h_not : ¬ Summable w := hw.not_summable
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg hw.nonneg, not_not] at h_not
  exact h_not

/-- Canonical normalized Garling weight `w k = 1 / (k + 1)`. -/
noncomputable def harmonicWeight (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

theorem harmonicWeight_def (k : ℕ) : harmonicWeight k = 1 / (k + 1 : ℝ) := by
  unfold harmonicWeight; rfl

@[simp] theorem harmonicWeight_zero : harmonicWeight 0 = 1 := by
  simp [harmonicWeight]

theorem isGarlingSeqWeight_harmonicWeight : IsGarlingSeqWeight harmonicWeight := by
  refine ⟨fun k => by rw [harmonicWeight_def]; positivity, fun m n hmn => ?_, ?_, ?_⟩
  · simp only [harmonicWeight_def, one_div]
    exact inv_anti₀ (by positivity) (by gcongr)
  · refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => ?_
    simp [harmonicWeight_def]
  · intro hsum
    have h_tend : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ico n (2 * n), harmonicWeight k)
        atTop (𝓝 0) := by
      have h_sub : (fun n : ℕ => ∑ k ∈ Finset.Ico n (2 * n), harmonicWeight k) =
          fun n : ℕ => (∑ k ∈ Finset.range (2 * n), harmonicWeight k) -
            ∑ k ∈ Finset.range n, harmonicWeight k := by
        ext n
        rw [eq_sub_iff_add_eq', Finset.sum_range_add_sum_Ico _ (by omega)]
      rw [h_sub]
      simpa [sub_self] using
        (hsum.hasSum.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' two_pos)).sub
          hsum.hasSum.tendsto_sum_nat
    have h_ge : ∀ n : ℕ, 1 ≤ n →
        (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico n (2 * n), harmonicWeight k := fun n hn => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      calc (1 / 2 : ℝ)
        _ = (n : ℝ) * (1 / (2 * (n : ℝ))) := by field_simp
        _ = ∑ _k ∈ Finset.Ico n (2 * n), (1 / (2 * (n : ℝ))) := by
            simp [Nat.card_Ico, show 2 * n - n = n by omega]
        _ ≤ ∑ k ∈ Finset.Ico n (2 * n), harmonicWeight k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < 2 * n := (Finset.mem_Ico.1 hk).2
            have hk_le : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
            rw [harmonicWeight_def]
            exact one_div_le_one_div_of_le (by positivity) hk_le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_tend (1 / 2) (by positivity)
    have h_lt := hN (max N 1) (le_max_left _ _)
    have h_ge' := h_ge (max N 1) (le_max_right _ _)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by linarith)] at h_lt
    linarith

/-! ### Garling Sequence Norm and `MO`-Characterization (`Proposition 3.1`) -/

/-- Extended-real Garling sequence norm
`‖f‖_g = sup_{φ strictMono} (∑' k, f(φ k)^p w(k))^(1/p)`. -/
noncomputable def garlingSeqNorm (w : ℕ → ℝ) (p : ℝ) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ φ : {φ : ℕ → ℕ // StrictMono φ},
    (∑' k : ℕ, f (φ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p)

theorem garlingSeqNorm_def (w : ℕ → ℝ) (p : ℝ) (f : ℕ → ℝ≥0∞) :
    garlingSeqNorm w p f =
      ⨆ φ : {φ : ℕ → ℕ // StrictMono φ},
        (∑' k : ℕ, f (φ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p) := by
  unfold garlingSeqNorm; rfl

/-- `MO`-isomorphism supremum characterizing `garlingSeqNorm` (`Proposition 3.1`). -/
noncomputable def garlingSeqMOExpr (w : ℕ → ℝ) (p : ℝ) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (E : Set ℕ) (F : Set ℕ)
    (m : MOIso (Measure.count : Measure E) (Measure.count : Measure F)),
    (∑' k : E, f (m k).1 ^ p * ENNReal.ofReal (w k.1)) ^ (1 / p)

theorem garlingSeqMOExpr_def (w : ℕ → ℝ) (p : ℝ) (f : ℕ → ℝ≥0∞) :
    garlingSeqMOExpr w p f =
      ⨆ (E : Set ℕ) (F : Set ℕ)
        (m : MOIso (Measure.count : Measure E) (Measure.count : Measure F)),
        (∑' k : E, f (m k).1 ^ p * ENNReal.ofReal (w k.1)) ^ (1 / p) := by
  unfold garlingSeqMOExpr; rfl

/-- Every bijection from a countable singleton-measurable space preserves counting measure. -/
theorem equiv_measurePreserving_count {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (e : α ≃ β) :
    MeasurePreserving e Measure.count Measure.count := by
  refine ⟨measurable_of_countable e, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_of_countable e) hs,
    Measure.count_apply (measurable_of_countable e hs),
    Measure.count_apply hs, ← e.image_symm_eq_preimage, e.symm.injective.encard_image]

/-- Any strictly increasing map `Fin N → ℕ` dominates the canonical coercion. -/
theorem le_apply_of_strictMono_fin {N : ℕ} {f : Fin N → ℕ} (hf : StrictMono f) (i : Fin N) :
    (i : ℕ) ≤ f i := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn' : n < N := Nat.lt_of_succ_lt hn
    exact Nat.succ_le_of_lt ((ih hn').trans_lt (hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self n))))

/-- Any strictly increasing map `ℕ → ℕ` dominates the identity. -/
theorem le_apply_of_strictMono_nat {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) : n ≤ f n :=
  hf.id_le n

/-- **Proposition 3.1**: the `MO`-isomorphism expression `garlingSeqMOExpr` coincides with the
Garling sequence norm `garlingSeqNorm` for `1 ≤ p` and any Garling weight `w`. -/
theorem garlingSeqMOExpr_eq_garlingSeqNorm (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    {p : ℝ} (hp : 1 ≤ p) (f : ℕ → ℝ≥0∞) :
    garlingSeqMOExpr w p f = garlingSeqNorm w p f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv_nonneg : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  refine le_antisymm ?_ ?_
  · refine iSup_le fun E => iSup_le fun F => iSup_le fun m => ?_
    suffices h : ∃ φ : {φ : ℕ → ℕ // StrictMono φ},
        ∑' k : E, f (m k).1 ^ p * ENNReal.ofReal (w k.1) ≤
          ∑' j : ℕ, f (φ.1 j) ^ p * ENNReal.ofReal (w j) by
      rcases h with ⟨φ, hφ⟩
      exact (ENNReal.rpow_le_rpow hφ hp_inv_nonneg).trans
        (le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
          (∑' j : ℕ, f (ψ.1 j) ^ p * ENNReal.ofReal (w j)) ^ (1 / p)) φ)
    by_cases hE : E.Infinite
    · have : Infinite E := hE.to_subtype
      let n : ℕ ≃o E := Nat.Subtype.orderIsoOfNat E
      let φ : ℕ → ℕ := fun j => (m (n j)).1
      have hφ_mono : StrictMono φ := fun i j hij =>
        Subtype.coe_lt_coe.2 (m.strictMono_toFun (n.strictMono hij))
      refine ⟨⟨φ, hφ_mono⟩, ?_⟩
      rw [← n.toEquiv.tsum_eq]
      refine tsum_le_tsum fun j => ?_
      have hj_le : j ≤ (n j).1 :=
        le_apply_of_strictMono_nat (fun a b hab => n.strictMono hab) j
      change f (m (n j)).1 ^ p * ENNReal.ofReal (w (n j).1) ≤
        f (m (n j)).1 ^ p * ENNReal.ofReal (w j)
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hw.antitone hj_le)) zero_le
    · have hE_fin : Finite E := (Set.not_infinite.1 hE).to_subtype
      have : Fintype E := Fintype.ofFinite E
      let N : ℕ := Fintype.card E
      let e : Fin N ≃o E := Fintype.orderIsoFinOfCardEq E rfl
      let B : ℕ := Finset.univ.sup (fun k : E => (m k).1) + 1
      let φ : ℕ → ℕ := fun j => if hj : j < N then (m (e ⟨j, hj⟩)).1 else B + j
      have hφ_mono : StrictMono φ := fun i j hij => by
        by_cases hj : j < N
        · have hi : i < N := hij.trans hj
          simp only [φ, hi, hj, ↓reduceDIte]
          exact Subtype.coe_lt_coe.2 (m.strictMono_toFun (e.strictMono (Fin.mk_lt_mk.2 hij)))
        · by_cases hi : i < N
          · simp only [φ, hi, hj, ↓reduceDIte]
            have hle : (m (e ⟨i, hi⟩)).1 ≤ Finset.univ.sup (fun k : E => (m k).1) :=
              Finset.le_sup (f := fun k : E => (m k).1) (Finset.mem_univ (e ⟨i, hi⟩))
            omega
          · simp only [φ, hi, hj, ↓reduceDIte]
            omega
      refine ⟨⟨φ, hφ_mono⟩, ?_⟩
      rw [← e.toEquiv.tsum_eq, tsum_fintype]
      have h_le_fin :
          ∑ j : Fin N, f (m (e j)).1 ^ p * ENNReal.ofReal (w (e j).1) ≤
            ∑ j : Fin N, f (φ j.1) ^ p * ENNReal.ofReal (w j.1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj_le : (j : ℕ) ≤ (e j).1 :=
          le_apply_of_strictMono_fin (fun a b hab => e.strictMono hab) j
        have hφj : φ j.1 = (m (e j)).1 := by simp [φ, j.2]
        change f (m (e j)).1 ^ p * ENNReal.ofReal (w (e j).1) ≤
          f (φ j.1) ^ p * ENNReal.ofReal (w j.1)
        rw [hφj]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hw.antitone hj_le)) zero_le
      refine h_le_fin.trans ?_
      rw [Fin.sum_univ_eq_sum_range (fun j => f (φ j) ^ p * ENNReal.ofReal (w j))]
      exact sum_le_tsum (Finset.range N)
  · refine iSup_le fun φ => ?_
    let E : Set ℕ := Set.univ
    let F : Set ℕ := Set.range φ.1
    let e : E ≃ F := (Equiv.Set.univ ℕ).trans (Equiv.ofInjective φ.1 φ.2.injective)
    have he_mono : StrictMono e := fun a b hab => φ.2 hab
    let m : MOIso (Measure.count : Measure E) (Measure.count : Measure F) :=
      ⟨⟨e, equiv_measurePreserving_count e, equiv_measurePreserving_count e.symm⟩, he_mono⟩
    have h_eq : (∑' k : ℕ, f (φ.1 k) ^ p * ENNReal.ofReal (w k)) =
        ∑' k : E, f (m k).1 ^ p * ENNReal.ofReal (w k.1) := by
      rw [← (Equiv.Set.univ ℕ).symm.tsum_eq]
      rfl
    rw [h_eq]
    exact le_iSup₂_of_le E F <| le_iSup
      (fun m' : MOIso (Measure.count : Measure E) (Measure.count : Measure F) =>
        (∑' k : E, f (m' k).1 ^ p * ENNReal.ofReal (w k.1)) ^ (1 / p)) m

/-! ### `FunctionNorm`, Completeness, and Subrearrangement-Invariance -/

private noncomputable def garlingWeightMeasure (w : ℕ → ℝ) : Measure ℕ :=
  Measure.count.withDensity (fun k => ENNReal.ofReal (w k))

private lemma lintegral_garlingWeightMeasure (w : ℕ → ℝ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂(garlingWeightMeasure w) = ∑' k : ℕ, g k * ENNReal.ofReal (w k) := by
  rw [garlingWeightMeasure,
    lintegral_withDensity_eq_lintegral_mul Measure.count (measurable_of_countable _)
      (measurable_of_countable g),
    lintegral_count]
  refine tsum_congr fun k => ?_
  rw [Pi.mul_apply, mul_comm]

private lemma garlingSeqNorm_tsum_le (w : ℕ → ℝ) {p : ℝ} (hp : 1 ≤ p) (g : ℕ → ℕ → ℝ≥0∞) :
    garlingSeqNorm w p (fun n => ∑' m, g m n) ≤ ∑' m, garlingSeqNorm w p (g m) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 < 1 / p := one_div_pos.2 hp_pos
  refine iSup_le fun φ => ?_
  let μw : Measure ℕ := garlingWeightMeasure w
  let s_fun : ℕ → ℕ → ℝ≥0∞ := fun N k => ∑ m ∈ Finset.range N, g m (φ.1 k)
  have h_sum_eq : (fun k => (∑' m, g m (φ.1 k)) ^ p) =
      fun k => ⨆ N : ℕ, s_fun N k ^ p := by
    ext k
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp_pos]
  have h_mono : Monotone fun N k => s_fun N k ^ p := fun N₁ N₂ hN k =>
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) hp_pos.le
  rw [← lintegral_garlingWeightMeasure, h_sum_eq,
    lintegral_iSup (fun N => measurable_of_countable _) h_mono,
    ENNReal.iSup_rpow_of_pos hp_inv]
  refine iSup_le fun N => ?_
  have h_fin : ∀ M : ℕ,
      (∫⁻ k, (∑ m ∈ Finset.range M, g m (φ.1 k)) ^ p ∂μw) ^ (1 / p) ≤
        ∑ m ∈ Finset.range M, (∫⁻ k, g m (φ.1 k) ^ p ∂μw) ^ (1 / p) := by
    intro M
    induction M with
    | zero => simp [hp_pos]
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      have h_add := ENNReal.lintegral_Lp_add_le (μ := μw)
        (f := fun k => ∑ m ∈ Finset.range M, g m (φ.1 k))
        (g := fun k => g M (φ.1 k))
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable hp
      exact h_add.trans (add_le_add ih le_rfl)
  refine (h_fin N).trans ?_
  calc ∑ m ∈ Finset.range N, (∫⁻ k, g m (φ.1 k) ^ p ∂μw) ^ (1 / p)
    _ ≤ ∑ m ∈ Finset.range N, garlingSeqNorm w p (g m) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [lintegral_garlingWeightMeasure]
      exact le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
        (∑' k : ℕ, g m (ψ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p)) φ
    _ ≤ ∑' m, garlingSeqNorm w p (g m) := sum_le_tsum (Finset.range N)

/-- The Garling sequence function norm `ρ_{g(w,p)}` on `(ℕ, Measure.count)`. -/
noncomputable def garlingSeqFunctionNorm (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) : FunctionNorm (Measure.count : Measure ℕ) where
  toFun := garlingSeqMOExpr w p
  add_le' {f g} _ _ := by
    rw [garlingSeqMOExpr_eq_garlingSeqNorm w hw hp, garlingSeqMOExpr_eq_garlingSeqNorm w hw hp,
      garlingSeqMOExpr_eq_garlingSeqNorm w hw hp]
    refine iSup_le fun φ => ?_
    have h_eq : ∀ h : ℕ → ℝ≥0∞,
        (∑' k : ℕ, h (φ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p) =
          (∫⁻ k, h (φ.1 k) ^ p ∂(garlingWeightMeasure w)) ^ (1 / p) := fun h => by
      rw [lintegral_garlingWeightMeasure]
    rw [h_eq (f + g)]
    have h_add := ENNReal.lintegral_Lp_add_le (μ := garlingWeightMeasure w)
      (f := fun k => f (φ.1 k)) (g := fun k => g (φ.1 k))
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable hp
    refine h_add.trans (add_le_add ?_ ?_)
    · rw [← h_eq f]
      exact le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
        (∑' k : ℕ, f (ψ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p)) φ
    · rw [← h_eq g]
      exact le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
        (∑' k : ℕ, g (ψ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p)) φ
  smul' {a} _ {f} _ := by
    rw [garlingSeqMOExpr_eq_garlingSeqNorm w hw hp, garlingSeqMOExpr_eq_garlingSeqNorm w hw hp]
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
    rw [garlingSeqNorm, garlingSeqNorm, ENNReal.mul_iSup]
    refine iSup_congr fun φ => ?_
    have h_term : ∀ k : ℕ, (ENNReal.ofReal a * f (φ.1 k)) ^ p * ENNReal.ofReal (w k) =
        ENNReal.ofReal a ^ p * (f (φ.1 k) ^ p * ENNReal.ofReal (w k)) := fun k => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, mul_assoc]
    simp_rw [h_term, ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hp_inv,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  eq_zero_iff' {f} _ := by
    rw [garlingSeqMOExpr_eq_garlingSeqNorm w hw hp]
    change garlingSeqNorm w p f = 0 ↔ ∀ᵐ n ∂Measure.count, f n = 0
    rw [Measure.ae_count_iff]
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp_inv_pos : 0 < 1 / p := one_div_pos.2 hp_pos
    constructor
    · intro h n
      have h_id : (∑' k : ℕ, f k ^ p * ENNReal.ofReal (w k)) ^ (1 / p) = 0 :=
        le_antisymm (h ▸ le_iSup (fun φ : {φ : ℕ → ℕ // StrictMono φ} =>
          (∑' k : ℕ, f (φ.1 k) ^ p * ENNReal.ofReal (w k)) ^ (1 / p)) ⟨id, strictMono_id⟩)
          zero_le
      rw [ENNReal.rpow_eq_zero_iff] at h_id
      rcases h_id with ⟨hsum, _⟩ | ⟨_, hneg⟩
      · have h_term := tsum_eq_zero_iff.1 hsum n
        rcases mul_eq_zero.1 h_term with hpow | hw0
        · rw [ENNReal.rpow_eq_zero_iff] at hpow
          exact hpow.elim (fun h1 => h1.1) (fun h2 => absurd h2.2 (not_lt.2 hp_pos.le))
        · exact absurd hw0 (ENNReal.ofReal_pos.2 (hw.pos n)).ne'
      · exact absurd hneg (not_lt.2 hp_inv_pos.le)
    · intro hf0
      refine le_antisymm (iSup_le fun φ => ?_) zero_le
      have hsum0 : (∑' k : ℕ, f (φ.1 k) ^ p * ENNReal.ofReal (w k)) = 0 := by
        simp [hf0, ENNReal.zero_rpow_of_pos hp_pos]
      rw [hsum0, ENNReal.zero_rpow_of_pos hp_inv_pos]
  mono' {f g} _ _ hfg := by
    rw [garlingSeqMOExpr_eq_garlingSeqNorm w hw hp, garlingSeqMOExpr_eq_garlingSeqNorm w hw hp]
    refine iSup_mono fun φ => ENNReal.rpow_le_rpow ?_ (one_div_pos.2 (zero_lt_one.trans_le hp)).le
    exact tsum_le_tsum fun k =>
      mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hfg (φ.1 k))
        (zero_lt_one.trans_le hp).le) zero_le

@[simp] theorem garlingSeqFunctionNorm_apply (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (f : ℕ → ℝ≥0∞) :
    garlingSeqFunctionNorm w hw p hp f = garlingSeqNorm w p f :=
  garlingSeqMOExpr_eq_garlingSeqNorm w hw hp f

theorem garlingSeqFunctionNorm_tsum_le (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    {p : ℝ} (hp : 1 ≤ p) (g : ℕ → ℕ → ℝ≥0∞) :
    garlingSeqFunctionNorm w hw p hp (fun n => ∑' m, g m n) ≤
      ∑' m, garlingSeqFunctionNorm w hw p hp (g m) := by
  simp_rw [garlingSeqFunctionNorm_apply]
  exact garlingSeqNorm_tsum_le w hp g

/-- The Garling sequence space `g(w, p)`. -/
abbrev GarlingSeqSpace (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (p : ℝ) (hp : 1 ≤ p) : Type :=
  FunctionSpace (garlingSeqFunctionNorm w hw p hp)

/-- Completeness of `g(w, p)` via countable subadditivity (`completeSpace_of_tsum_le`). -/
instance instCompleteSpaceGarlingSeqSpace (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) : CompleteSpace (GarlingSeqSpace w hw p hp) :=
  FunctionSpace.completeSpace_of_tsum_le fun g _ => garlingSeqFunctionNorm_tsum_le w hw hp g

/-- Pointwise extensionality for sequences in `g(w, p)`. -/
theorem garlingSeqSpace_ext {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} {f g : GarlingSeqSpace w hw p hp}
    (h : ∀ n : ℕ, f.val n = g.val n) : f = g :=
  FunctionSpace.ext (AEEqFun.ext (Measure.ae_count_iff.2 h))

theorem garlingSeq_val_add {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w} {p : ℝ} {hp : 1 ≤ p}
    (f g : GarlingSeqSpace w hw p hp) (n : ℕ) : (f + g).val n = f.val n + g.val n := by
  rw [FunctionSpace.val_add]
  exact Measure.ae_count_iff.1 (AEEqFun.coeFn_add f.val g.val) n

theorem garlingSeq_val_sub {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w} {p : ℝ} {hp : 1 ≤ p}
    (f g : GarlingSeqSpace w hw p hp) (n : ℕ) : (f - g).val n = f.val n - g.val n := by
  rw [FunctionSpace.val_sub]
  exact Measure.ae_count_iff.1 (AEEqFun.coeFn_sub f.val g.val) n

theorem garlingSeq_val_smul {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w} {p : ℝ} {hp : 1 ≤ p}
    (c : ℝ) (f : GarlingSeqSpace w hw p hp) (n : ℕ) : (c • f).val n = c * f.val n := by
  rw [FunctionSpace.val_smul]
  exact Measure.ae_count_iff.1 (AEEqFun.coeFn_smul c f.val) n

theorem garlingSeq_val_sum {ι : Type*} {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (s : Finset ι) (u : ι → GarlingSeqSpace w hw p hp) (n : ℕ) :
    (∑ i ∈ s, u i).val n = ∑ i ∈ s, (u i).val n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Measure.ae_count_iff.1 (AEEqFun.coeFn_zero (α := ℕ) (β := ℝ) (μ := Measure.count)) n]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, garlingSeq_val_add, ih]

theorem garlingSeq_val_ofMeasurable {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} {g : ℕ → ℝ} (hg : Measurable g)
    (hfin : garlingSeqFunctionNorm w hw p hp (fun n => ‖g n‖ₑ) < ⊤) (n : ℕ) :
    (FunctionSpace.ofMeasurable hg hfin).val n = g n := by
  rw [FunctionSpace.val_ofMeasurable]
  exact Measure.ae_count_iff.1 (AEEqFun.coeFn_mk g hg.aestronglyMeasurable) n

theorem garlingSeq_val_indicator {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSeqSpace w hw p hp) {F : Set ℕ} (hF : MeasurableSet F)
    (n : ℕ) : (f.indicator hF).val n = F.indicator f.val n := by
  rw [FunctionSpace.val_indicator]
  exact Measure.ae_count_iff.1
    (AEEqFun.coeFn_mk (F.indicator f.val) (f.val.aestronglyMeasurable.indicator hF)) n

theorem ennreal_norm_eq_garlingSeqNorm {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSeqSpace w hw p hp) :
    ENNReal.ofReal ‖f‖ = garlingSeqNorm w p (fun n => ‖f.val n‖ₑ) := by
  have h1 := FunctionSpace.ennreal_norm_eq_of_ae_eq f
    (g := fun n => ‖f.val n‖ₑ) (measurable_of_countable _) EventuallyEq.rfl
  simpa only [garlingSeqFunctionNorm_apply] using h1

theorem norm_rpow_eq_iSup {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSeqSpace w hw p hp) :
    ENNReal.ofReal (‖f‖ ^ p) =
      ⨆ φ : {φ : ℕ → ℕ // StrictMono φ},
        ∑' k : ℕ, ‖f.val (φ.1 k)‖ₑ ^ p * ENNReal.ofReal (w k) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) hp_pos.le, ennreal_norm_eq_garlingSeqNorm,
    garlingSeqNorm, ENNReal.iSup_rpow_of_pos hp_pos]
  refine iSup_congr fun φ => ?_
  rw [one_div, ENNReal.rpow_inv_rpow hp_pos.ne']

theorem norm_le_norm_of_abs_le {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} {f g : GarlingSeqSpace w hw p hp}
    (hfg : ∀ n : ℕ, |f.val n| ≤ |g.val n|) : ‖f‖ ≤ ‖g‖ := by
  refine HasSolidNorm.solid ?_
  rw [← FunctionSpace.val_le_val, FunctionSpace.val_abs, FunctionSpace.val_abs,
    ← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs f.val, AEEqFun.coeFn_abs g.val,
    Measure.ae_count_iff.2 hfg] with n hfa hga hn
  rw [hfa, hga]
  exact hn

theorem sum_rpow_le_norm_rpow {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSeqSpace w hw p hp)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (s : Finset ℕ) :
    ∑ k ∈ s, |f.val (φ k)| ^ p * w k ≤ ‖f‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg f) p),
    norm_rpow_eq_iSup]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (|f.val (φ k)| ^ p * w k) =
      ‖f.val (φ k)‖ₑ ^ p * ENNReal.ofReal (w k) := fun k => by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.eNorm_eq_ofReal_abs]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    (hw.nonneg k))]
  simp_rw [hterm]
  exact (sum_le_tsum s).trans
    (le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
      ∑' k : ℕ, ‖f.val (ψ.1 k)‖ₑ ^ p * ENNReal.ofReal (w k)) ⟨φ, hφ⟩)

/-- `g(w, p)` is subrearrangement-invariant on `(ℕ, Measure.count)`. -/
theorem isSubrearrangementInvariant_garlingSeqFunctionNorm (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    {p : ℝ} (hp : 1 ≤ p) :
    (garlingSeqFunctionNorm w hw p hp).IsSubrearrangementInvariant := by
  classical
  rw [FunctionNorm.isSubrearrangementInvariant_iff]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  intro f F hF m
  have hm_strict : StrictMono (fun n => (m n).1) := fun _ _ h =>
    Subtype.coe_lt_coe.2 (m.strictMono_toFun h)
  have h1 : (garlingSeqFunctionNorm w hw p hp).evalAEEqFun (moPrecomp hF m f.val) =
      garlingSeqNorm w p (fun n => ‖f.val (m n).1‖ₑ) := by
    rw [← garlingSeqFunctionNorm_apply]
    refine (garlingSeqFunctionNorm w hw p hp).evalAEEqFun_eq_of_ae_eq
      (measurable_of_countable _) ?_
    filter_upwards [moPrecomp_eq_mk hF m f.val] with n hn
    rw [hn]
  have h2 : (garlingSeqFunctionNorm w hw p hp).evalAEEqFun (f.indicator hF).val =
      garlingSeqNorm w p (fun n => if n ∈ F then ‖f.val n‖ₑ else 0) := by
    rw [← garlingSeqFunctionNorm_apply]
    refine (garlingSeqFunctionNorm w hw p hp).evalAEEqFun_eq_of_ae_eq
      (measurable_of_countable _) ?_
    refine Measure.ae_count_iff.2 fun n => ?_
    dsimp only
    rw [garlingSeq_val_indicator f hF n]
    by_cases hn : n ∈ F <;> simp [hn]
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun φ => ?_
    have hψ : StrictMono (fun k => (m (φ.1 k)).1) := hm_strict.comp φ.2
    have h_sum_eq : (∑' k : ℕ, ‖f.val (m (φ.1 k)).1‖ₑ ^ p * ENNReal.ofReal (w k)) =
        ∑' k : ℕ, (if (m (φ.1 k)).1 ∈ F then ‖f.val (m (φ.1 k)).1‖ₑ else 0) ^ p *
          ENNReal.ofReal (w k) :=
      tsum_congr fun k => by simp only [(m (φ.1 k)).2, ↓reduceIte]
    rw [h_sum_eq]
    exact le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
      (∑' k : ℕ, (if ψ.1 k ∈ F then ‖f.val (ψ.1 k)‖ₑ else 0) ^ p * ENNReal.ofReal (w k)) ^
        (1 / p)) ⟨fun k => (m (φ.1 k)).1, hψ⟩
  · refine iSup_le fun φ => ?_
    have h_le : ∃ ψ : {ψ : ℕ → ℕ // StrictMono ψ},
        ∑' k : ℕ, (if φ.1 k ∈ F then ‖f.val (φ.1 k)‖ₑ else 0) ^ p * ENNReal.ofReal (w k) ≤
          ∑' j : ℕ, ‖f.val (m (ψ.1 j)).1‖ₑ ^ p * ENNReal.ofReal (w j) := by
      let S : Set ℕ := {k : ℕ | φ.1 k ∈ F}
      have h_zero : ∀ k ∉ S,
          (if φ.1 k ∈ F then ‖f.val (φ.1 k)‖ₑ else 0) ^ p * ENNReal.ofReal (w k) = 0 := by
        intro k hk
        have hnk : φ.1 k ∉ F := hk
        simp [hnk, ENNReal.zero_rpow_of_pos hp_pos]
      rw [← tsum_subtype_eq_of_support_subset (s := S) (fun k hk => by
        by_contra hkS; exact hk (h_zero k hkS))]
      by_cases hS : S.Infinite
      · have : Infinite S := hS.to_subtype
        let eS : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
        let ψ : ℕ → ℕ := fun j => m.symm ⟨φ.1 (eS j).1, (eS j).2⟩
        have hψ_mono : StrictMono ψ := fun i j hij =>
          m.strictMono_symm (Subtype.mk_lt_mk.2 (φ.2 (eS.strictMono hij)))
        refine ⟨⟨ψ, hψ_mono⟩, ?_⟩
        rw [← eS.toEquiv.tsum_eq]
        refine tsum_le_tsum fun j => ?_
        have h_mψ : (m (ψ j)).1 = φ.1 (eS j).1 :=
          congrArg Subtype.val (m.apply_symm_apply ⟨φ.1 (eS j).1, (eS j).2⟩)
        have hj_le : j ≤ (eS j).1 :=
          le_apply_of_strictMono_nat (fun a b hab => eS.strictMono hab) j
        have hmemF : φ.1 (eS j).1 ∈ F := (eS j).2
        change (if φ.1 (eS j).1 ∈ F then ‖f.val (φ.1 (eS j).1)‖ₑ else 0) ^ p *
            ENNReal.ofReal (w (eS j).1) ≤
          ‖f.val (m (ψ j)).1‖ₑ ^ p * ENNReal.ofReal (w j)
        simp only [hmemF, ↓reduceIte, h_mψ]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hw.antitone hj_le)) zero_le
      · have hS_fin : Finite S := (Set.not_infinite.1 hS).to_subtype
        have : Fintype S := Fintype.ofFinite S
        let M : ℕ := Fintype.card S
        let eS : Fin M ≃o S := Fintype.orderIsoFinOfCardEq S rfl
        let B : ℕ := Finset.univ.sup (fun k : S => m.symm ⟨φ.1 k.1, k.2⟩) + 1
        let ψ : ℕ → ℕ := fun j =>
          if hj : j < M then m.symm ⟨φ.1 (eS ⟨j, hj⟩).1, (eS ⟨j, hj⟩).2⟩ else B + j
        have hψ_mono : StrictMono ψ := fun i j hij => by
          by_cases hj : j < M
          · have hi : i < M := hij.trans hj
            simp only [ψ, hi, hj, ↓reduceDIte]
            exact m.strictMono_symm (Subtype.mk_lt_mk.2
              (φ.2 (eS.strictMono (Fin.mk_lt_mk.2 hij))))
          · by_cases hi : i < M
            · simp only [ψ, hi, hj, ↓reduceDIte]
              have hle : m.symm ⟨φ.1 (eS ⟨i, hi⟩).1, (eS ⟨i, hi⟩).2⟩ ≤
                  Finset.univ.sup (fun k : S => m.symm ⟨φ.1 k.1, k.2⟩) :=
                Finset.le_sup (f := fun k : S => m.symm ⟨φ.1 k.1, k.2⟩)
                  (Finset.mem_univ (eS ⟨i, hi⟩))
              omega
            · simp only [ψ, hi, hj, ↓reduceDIte]
              omega
        refine ⟨⟨ψ, hψ_mono⟩, ?_⟩
        rw [← eS.toEquiv.tsum_eq, tsum_fintype]
        have h_le_fin : ∑ j : Fin M,
            (if φ.1 (eS j).1 ∈ F then ‖f.val (φ.1 (eS j).1)‖ₑ else 0) ^ p *
              ENNReal.ofReal (w (eS j).1) ≤
            ∑ j : Fin M, ‖f.val (m (ψ j.1)).1‖ₑ ^ p * ENNReal.ofReal (w j.1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj_le : (j : ℕ) ≤ (eS j).1 :=
            le_apply_of_strictMono_fin (fun a b hab => eS.strictMono hab) j
          have hψj : ψ j.1 = m.symm ⟨φ.1 (eS j).1, (eS j).2⟩ := by simp [ψ, j.2]
          have hmψ : (m (ψ j.1)).1 = φ.1 (eS j).1 := by
            rw [hψj]
            exact congrArg Subtype.val (m.apply_symm_apply ⟨φ.1 (eS j).1, (eS j).2⟩)
          have hmemF : φ.1 (eS j).1 ∈ F := (eS j).2
          change (if φ.1 (eS j).1 ∈ F then ‖f.val (φ.1 (eS j).1)‖ₑ else 0) ^ p *
              ENNReal.ofReal (w (eS j).1) ≤
            ‖f.val (m (ψ j.1)).1‖ₑ ^ p * ENNReal.ofReal (w j.1)
          simp only [hmemF, ↓reduceIte, hmψ]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hw.antitone hj_le)) zero_le
        refine h_le_fin.trans ?_
        rw [Fin.sum_univ_eq_sum_range (fun j => ‖f.val (m (ψ j)).1‖ₑ ^ p * ENNReal.ofReal (w j))]
        exact sum_le_tsum (Finset.range M)
    rcases h_le with ⟨ψ, hψ⟩
    exact (ENNReal.rpow_le_rpow hψ hp_inv).trans
      (le_iSup (fun ψ' : {ψ' : ℕ → ℕ // StrictMono ψ'} =>
        (∑' j : ℕ, ‖f.val (m (ψ'.1 j)).1‖ₑ ^ p * ENNReal.ofReal (w j)) ^ (1 / p)) ψ)

end Papers.arxiv_1903_04009
