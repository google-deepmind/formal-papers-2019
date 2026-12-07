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

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Basic
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_1903_04009.MeasureIso

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Function Norms, Function Spaces, and Subrearrangement-Invariance

Formalization of Section 2 of Ben Wallis, *"Subrearrangement-invariant function spaces"*
(`arXiv:1903.04009v2`), proved under standard Lean axioms:

- **Function norms and function spaces (`Definition 2.1`) and Formalization Note 1**:
  `IsPaperFunctionNorm` records the paper's three axioms (subadditivity, positive homogeneity,
  and a.e.-definiteness), and `erratum1_counterexample_nat` shows that on `(ℕ, Measure.count)` a
  map satisfying `IsPaperFunctionNorm` can fail the triangle inequality without monotonicity.
  `FunctionNorm μ` adds the standard monotonicity axiom `mono'`, from which `FunctionNorm.congr_ae`,
  a.e.-finiteness of extended-real functions with finite norm (`ae_ne_top_of_apply_lt_top`), and
  the normed vector lattice `FunctionSpace ρ` (`KoetheFunctionSpace` when complete, via
  `completeSpace_of_tsum_le`) follow.
- **Rearrangement- and subrearrangement-invariance (`Definitions 2.3, 2.6`)**:
  `FunctionNorm.IsRearrangementInvariant`, `FunctionNorm.IsSubrearrangementInvariant`,
  `IsEssentiallyRearrangementInvariantNorm`, `IsEssentiallySubrearrangementInvariantNorm`,
  `mpt_equimeasurable` (`Proposition 2.9`), and
  `FunctionNorm.IsRearrangementInvariant.isSubrearrangementInvariant` (`Proposition 2.10`).
-/

public section

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Extended-Real Absolute Value and Monotonicity Counterexample (`Definition 2.1`) -/

/-- Extended-real absolute value taking values in `ℝ≥0∞`. -/
noncomputable def erealAbs (x : EReal) : ℝ≥0∞ :=
  if x = ⊥ ∨ x = ⊤ then ⊤ else ENNReal.ofReal |x.toReal|

@[simp] theorem erealAbs_coe (r : ℝ) : erealAbs (r : EReal) = ‖r‖ₑ := by
  simp [erealAbs, Real.eNorm_eq_ofReal_abs]

@[simp] theorem erealAbs_bot : erealAbs ⊥ = ⊤ := by simp [erealAbs]
@[simp] theorem erealAbs_top : erealAbs ⊤ = ⊤ := by simp [erealAbs]

theorem erealAbs_eq_top_iff {x : EReal} : erealAbs x = ⊤ ↔ x = ⊥ ∨ x = ⊤ := by
  by_cases h : x = ⊥ ∨ x = ⊤
  · simp [erealAbs, h]
  · simp [erealAbs, h]

/-- The paper's three axioms for a function norm (`Definition 2.1`), omitting monotonicity. -/
def IsPaperFunctionNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ : (Ω → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  (∀ f g : Ω → ℝ≥0∞, Measurable f → Measurable g → ρ (f + g) ≤ ρ f + ρ g) ∧
    (∀ (a : ℝ), 0 < a → ∀ f : Ω → ℝ≥0∞, Measurable f →
      ρ (fun x => ENNReal.ofReal a * f x) = ENNReal.ofReal a * ρ f) ∧
    (∀ f : Ω → ℝ≥0∞, Measurable f → (ρ f = 0 ↔ f =ᵐ[μ] 0))

private noncomputable def badDiffTerm (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = ⊤ ∨ b = ⊤ then ⊤ else ENNReal.ofReal |a.toReal - b.toReal|

private lemma badDiffTerm_add_le (a₁ b₁ a₂ b₂ : ℝ≥0∞) :
    badDiffTerm (a₁ + a₂) (b₁ + b₂) ≤ badDiffTerm a₁ b₁ + badDiffTerm a₂ b₂ := by
  by_cases h₁ : a₁ = ⊤ ∨ b₁ = ⊤
  · have htop : badDiffTerm a₁ b₁ = ⊤ := by simp [badDiffTerm, h₁]
    rw [htop, top_add]; exact le_top
  · by_cases h₂ : a₂ = ⊤ ∨ b₂ = ⊤
    · have htop : badDiffTerm a₂ b₂ = ⊤ := by simp [badDiffTerm, h₂]
      rw [htop, add_top]; exact le_top
    · push Not at h₁ h₂
      have h12 : ¬ ((a₁ + a₂ = ⊤) ∨ (b₁ + b₂ = ⊤)) := by
        simp [ENNReal.add_eq_top, h₁.1, h₁.2, h₂.1, h₂.2]
      simp only [badDiffTerm, h₁, h₂, h12, ↓reduceIte, or_self]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_add h₁.1 h₂.1, ENNReal.toReal_add h₁.2 h₂.2]
      have h_eq : (a₁.toReal + a₂.toReal) - (b₁.toReal + b₂.toReal) =
          (a₁.toReal - b₁.toReal) + (a₂.toReal - b₂.toReal) := by ring
      rw [h_eq]; exact abs_add_le _ _

private lemma badDiffTerm_smul {c : ℝ} (hc : 0 < c) (a b : ℝ≥0∞) :
    badDiffTerm (ENNReal.ofReal c * a) (ENNReal.ofReal c * b) =
      ENNReal.ofReal c * badDiffTerm a b := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  by_cases h : a = ⊤ ∨ b = ⊤
  · have h' : ENNReal.ofReal c * a = ⊤ ∨ ENNReal.ofReal c * b = ⊤ := by
      rcases h with rfl | rfl
      · exact Or.inl (ENNReal.mul_top hc0)
      · exact Or.inr (ENNReal.mul_top hc0)
    simp only [badDiffTerm, h, h', ↓reduceIte]
    exact (ENNReal.mul_top hc0).symm
  · push Not at h
    have h' : ¬ (ENNReal.ofReal c * a = ⊤ ∨ ENNReal.ofReal c * b = ⊤) := by
      simp [ENNReal.mul_eq_top, hc0, hct, h.1, h.2]
    simp only [badDiffTerm, h, h', ↓reduceIte, or_self]
    rw [← ENNReal.ofReal_mul hc.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]
    have h_eq : c * a.toReal - c * b.toReal = c * (a.toReal - b.toReal) := by ring
    rw [h_eq, abs_mul, abs_of_pos hc]

/-- Counterexample norm on `(ℕ, Measure.count)` illustrating Formalization Note 1:
`ρ(f) = 2 * |f 0 - f 1| + ∑' n, f n`. -/
noncomputable def badPaperNorm (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  2 * badDiffTerm (f 0) (f 1) + ∑' n, f n

theorem badPaperNorm_isPaperFunctionNorm :
    IsPaperFunctionNorm (Measure.count : Measure ℕ) badPaperNorm := by
  refine ⟨fun f g _ _ => ?_, fun a ha f _ => ?_, fun f _ => ?_⟩
  · simp only [badPaperNorm, Pi.add_apply]
    calc 2 * badDiffTerm (f 0 + g 0) (f 1 + g 1) + ∑' n, (f n + g n)
      _ ≤ 2 * (badDiffTerm (f 0) (f 1) + badDiffTerm (g 0) (g 1)) +
            ((∑' n, f n) + ∑' n, g n) := by
          gcongr
          · exact badDiffTerm_add_le _ _ _ _
          · rw [tsum_add]
      _ = (2 * badDiffTerm (f 0) (f 1) + ∑' n, f n) +
            (2 * badDiffTerm (g 0) (g 1) + ∑' n, g n) := by ring
  · simp only [badPaperNorm]
    rw [badDiffTerm_smul ha, ENNReal.tsum_mul_left, mul_add, mul_left_comm]
  · simp only [badPaperNorm, add_eq_zero]
    constructor
    · rintro ⟨_, htsum⟩
      have hf0 : ∀ n, f n = 0 := tsum_eq_zero_iff.1 htsum
      exact Filter.Eventually.of_forall hf0
    · intro hzero
      have hf0 : ∀ n, f n = 0 := fun n => by
        by_contra hne
        have h_ae : ¬ (f =ᵐ[(Measure.count : Measure ℕ)] 0) := by
          intro h_eq
          rw [Filter.EventuallyEq, ae_iff] at h_eq
          have hmem : n ∈ {x : ℕ | ¬ f x = 0} := hne
          have h_pos : (0 : ℝ≥0∞) < Measure.count {x : ℕ | ¬ f x = 0} :=
            lt_of_lt_of_le (by simp) (measure_mono (Set.singleton_subset_iff.2 hmem))
          exact h_pos.ne' h_eq
        exact h_ae hzero
      simp [badDiffTerm, hf0 0, hf0 1, hf0]

/-- **Formalization Note 1 counterexample (`Definition 2.1`)**: without monotonicity,
`IsPaperFunctionNorm` allows `u, v : ℕ → ℝ` with finite norms to violate `‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
theorem erratum1_counterexample_nat :
    ∃ (ρ : (ℕ → ℝ≥0∞) → ℝ≥0∞), IsPaperFunctionNorm (Measure.count : Measure ℕ) ρ ∧
      ∃ (u v : ℕ → ℝ),
        ρ (fun n => ‖u n‖ₑ) = 2 ∧ ρ (fun n => ‖v n‖ₑ) = 2 ∧
          ρ (fun n => ‖u n‖ₑ) + ρ (fun n => ‖v n‖ₑ) < ρ (fun n => ‖u n + v n‖ₑ) := by
  let u : ℕ → ℝ := fun n => if n ≤ 1 then 1 else 0
  let v : ℕ → ℝ := fun n => if n = 0 then 1 else if n = 1 then -1 else 0
  have hu_sum : ∑' n : ℕ, ‖u n‖ₑ = 2 := by
    have h_eq : (fun n : ℕ => ‖u n‖ₑ) = fun n => if n ∈ ({0, 1} : Finset ℕ) then 1 else 0 := by
      ext n; rcases n with _ | _ | n <;> simp [u]
    rw [h_eq, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => by simp [hn]),
      Finset.sum_pair (by decide)]
    norm_num
  have hv_sum : ∑' n : ℕ, ‖v n‖ₑ = 2 := by
    have h_eq : (fun n : ℕ => ‖v n‖ₑ) = fun n => if n ∈ ({0, 1} : Finset ℕ) then 1 else 0 := by
      ext n; rcases n with _ | _ | n <;> simp [v]
    rw [h_eq, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => by simp [hn]),
      Finset.sum_pair (by decide)]
    norm_num
  have hu_val : badPaperNorm (fun n => ‖u n‖ₑ) = 2 := by
    simp [badPaperNorm, badDiffTerm, u, hu_sum]
  have hv_val : badPaperNorm (fun n => ‖v n‖ₑ) = 2 := by
    simp [badPaperNorm, badDiffTerm, v, hv_sum]
  have huv_val : badPaperNorm (fun n => ‖u n + v n‖ₑ) = 6 := by
    have h_uv : (fun n : ℕ => ‖u n + v n‖ₑ) = fun n => if n = 0 then 2 else 0 := by
      ext n; rcases n with _ | _ | n
      · simp [u, v, Real.eNorm_eq_ofReal_abs]; norm_num
      · simp [u, v]
      · simp [u, v]
    have h0 : ‖u 0 + v 0‖ₑ = 2 := by simpa using congrFun h_uv 0
    have h1 : ‖u 1 + v 1‖ₑ = 0 := by simpa using congrFun h_uv 1
    rw [badPaperNorm, h0, h1, h_uv, tsum_ite_eq]
    simp [badDiffTerm]
    norm_num
  refine ⟨badPaperNorm, badPaperNorm_isPaperFunctionNorm, u, v, hu_val, hv_val, ?_⟩
  rw [hu_val, hv_val, huv_val]; norm_num

/-! ### Corrected Function Norms (`Definition 2.1`) -/

/-- A corrected function norm on a measure space `(Ω, μ)`: nonnegative measurable cone map
satisfying subadditivity, positive real homogeneity, a.e.-definiteness, and monotonicity
(supplying the monotonicity axiom omitted in `Definition 2.1`). -/
structure FunctionNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Evaluation on nonnegative functions `Ω → ℝ≥0∞`. -/
  toFun : (Ω → ℝ≥0∞) → ℝ≥0∞
  /-- Subadditivity on measurable nonnegative functions. -/
  add_le' : ∀ {f g : Ω → ℝ≥0∞}, Measurable f → Measurable g → toFun (f + g) ≤ toFun f + toFun g
  /-- Positive real homogeneity on measurable nonnegative functions. -/
  smul' : ∀ {a : ℝ}, 0 < a → ∀ {f : Ω → ℝ≥0∞}, Measurable f →
    toFun (fun x => ENNReal.ofReal a * f x) = ENNReal.ofReal a * toFun f
  /-- Vanishing iff zero almost everywhere. -/
  eq_zero_iff' : ∀ {f : Ω → ℝ≥0∞}, Measurable f → (toFun f = 0 ↔ f =ᵐ[μ] 0)
  /-- Monotonicity on measurable nonnegative functions. -/
  mono' : ∀ {f g : Ω → ℝ≥0∞}, Measurable f → Measurable g → f ≤ g → toFun f ≤ toFun g

namespace FunctionNorm

section Basic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ρ : FunctionNorm μ)

instance : FunLike (FunctionNorm μ) (Ω → ℝ≥0∞) ℝ≥0∞ where
  coe ρ := ρ.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : Ω → ℝ≥0∞) : ρ.toFun f = ρ f := rfl

theorem add_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ρ (f + g) ≤ ρ f + ρ g :=
  ρ.add_le' hf hg

theorem smul {a : ℝ} (ha : 0 < a) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ρ (fun x => ENNReal.ofReal a * f x) = ENNReal.ofReal a * ρ f :=
  ρ.smul' ha hf

theorem eq_zero_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) : ρ f = 0 ↔ f =ᵐ[μ] 0 :=
  ρ.eq_zero_iff' hf

theorem mono {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hfg : f ≤ g) :
    ρ f ≤ ρ g :=
  ρ.mono' hf hg hfg

@[simp] theorem zero_apply : ρ 0 = 0 :=
  (ρ.eq_zero_iff measurable_const).2 EventuallyEq.rfl

theorem smul_nnreal (c : ℝ≥0) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ρ (fun x => (c : ℝ≥0∞) * f x) = (c : ℝ≥0∞) * ρ f := by
  by_cases hc : c = 0
  · subst hc; simp [show (fun _ : Ω => (0 : ℝ≥0∞)) = (0 : Ω → ℝ≥0∞) from rfl]
  · have hc' : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    simpa [ENNReal.ofReal_coe_nnreal] using ρ.smul hc' hf

theorem le_of_ae_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : f ≤ᵐ[μ] g) : ρ f ≤ ρ g := by
  let N : Set Ω := {x | g x < f x}
  have hN_mble : MeasurableSet N := measurableSet_lt hg hf
  have hN_zero : μ N = 0 := by
    rw [show N = {x | ¬ f x ≤ g x} from by ext x; simp [N, not_le], ← ae_iff]
    exact hfg
  have h_ind_mble : Measurable (N.indicator f) := hf.indicator hN_mble
  have h_ind_ae : N.indicator f =ᵐ[μ] 0 := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 hN_zero] with x hx
    rw [Set.mem_compl_iff] at hx
    simp [Set.indicator_of_notMem hx]
  have h_ind_zero : ρ (N.indicator f) = 0 := (ρ.eq_zero_iff h_ind_mble).2 h_ind_ae
  have h_le : f ≤ g + N.indicator f := fun x => by
    by_cases hx : x ∈ N
    · simp [hx]
    · have hfx : f x ≤ g x := not_lt.1 hx
      simpa [Set.indicator_of_notMem hx] using hfx
  calc ρ f
    _ ≤ ρ (g + N.indicator f) := ρ.mono hf (hg.add h_ind_mble) h_le
    _ ≤ ρ g + ρ (N.indicator f) := ρ.add_le hg h_ind_mble
    _ = ρ g := by rw [h_ind_zero, add_zero]

theorem congr_ae {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᵐ[μ] g) : ρ f = ρ g :=
  le_antisymm (ρ.le_of_ae_le hf hg hfg.le) (ρ.le_of_ae_le hg hf hfg.symm.le)

/-- Any `EReal`-valued measurable function with finite `ρ(|f|)` is finite almost everywhere. -/
theorem ae_ne_top_of_apply_lt_top {f : Ω → EReal}
    (hf : Measurable (fun x => erealAbs (f x))) (hfin : ρ (fun x => erealAbs (f x)) < ⊤) :
    ∀ᵐ x ∂μ, f x ≠ ⊥ ∧ f x ≠ ⊤ := by
  let A : Set Ω := {x | erealAbs (f x) = ⊤}
  have hA_mble : MeasurableSet A := hf (measurableSet_singleton ⊤)
  have hA_zero : μ A = 0 := by
    by_contra hne
    have h_not_ae : ¬ (A.indicator (fun _ => (1 : ℝ≥0∞)) =ᵐ[μ] 0) := by
      intro h_ae
      apply hne
      rw [Filter.EventuallyEq, ae_iff] at h_ae
      rwa [show {x : Ω | ¬ A.indicator (fun _ => (1 : ℝ≥0∞)) x = (0 : Ω → ℝ≥0∞) x} = A from by
        ext x; by_cases hx : x ∈ A <;> simp [hx]] at h_ae
    have h1_pos : ρ (A.indicator (fun _ => (1 : ℝ≥0∞))) ≠ 0 := by
      intro hz
      exact h_not_ae ((ρ.eq_zero_iff (measurable_const.indicator hA_mble)).1 hz)
    have h_bound : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ≥0∞) * ρ (A.indicator (fun _ => (1 : ℝ≥0∞))) ≤ ρ (fun x => erealAbs (f x)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [← ENNReal.ofReal_natCast, ← ρ.smul hn_pos (measurable_const.indicator hA_mble)]
      refine ρ.mono (measurable_const.mul (measurable_const.indicator hA_mble)) hf fun x => ?_
      by_cases hxA : x ∈ A
      · have hfx : erealAbs (f x) = ⊤ := hxA
        rw [hfx]; exact le_top
      · simp [Set.indicator_of_notMem hxA]
    let C : ℝ≥0 := (ρ (fun x => erealAbs (f x))).toNNReal + 1
    have h_lt_C : ρ (fun x => erealAbs (f x)) < (C : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hfin.ne]
      exact ENNReal.coe_lt_coe.2 (lt_add_one _)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h1_pos (b := (C : ℝ≥0∞)) ENNReal.coe_ne_top
    have hn1 : 1 ≤ max n 1 := le_max_right _ _
    have h_ge : (C : ℝ≥0∞) ≤ (max n 1 : ℕ) * ρ (A.indicator (fun _ => (1 : ℝ≥0∞))) := by
      refine hn.le.trans ?_
      gcongr
      exact Nat.cast_le.2 (le_max_left n 1)
    exact (h_lt_C.trans_le (h_ge.trans (h_bound _ hn1))).false
  filter_upwards [MeasureTheory.compl_mem_ae_iff.2 hA_zero] with x hx
  rw [Set.mem_compl_iff] at hx
  exact ⟨fun h => hx (erealAbs_eq_top_iff.2 (Or.inl h)),
    fun h => hx (erealAbs_eq_top_iff.2 (Or.inr h))⟩

end Basic

/-! ### Canonical Evaluation on `L⁰(μ)` and Function Space Carrier -/

section AEEqFunEval
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ρ : FunctionNorm μ)

private lemma stronglyMeasurable_mk_measurable {f : Ω →ₘ[μ] ℝ} :
    Measurable (f.aestronglyMeasurable.mk f) :=
  f.aestronglyMeasurable.stronglyMeasurable_mk.measurable

/-- Canonical evaluation of `ρ : FunctionNorm μ` on `f : Ω →ₘ[μ] ℝ`. -/
noncomputable def evalAEEqFun (f : Ω →ₘ[μ] ℝ) : ℝ≥0∞ :=
  ρ (fun ω => ‖(f.aestronglyMeasurable.mk f) ω‖ₑ)

theorem evalAEEqFun_eq_of_ae_eq {f : Ω →ₘ[μ] ℝ} {g : Ω → ℝ≥0∞}
    (hg : Measurable g) (hfg : g =ᵐ[μ] fun ω => ‖f ω‖ₑ) :
    ρ.evalAEEqFun f = ρ g := by
  refine ρ.congr_ae stronglyMeasurable_mk_measurable.eNorm hg ?_
  filter_upwards [f.aestronglyMeasurable.ae_eq_mk, hfg] with ω hmk hω
  rw [← hmk, hω]

theorem evalAEEqFun_eq_of_measurable (g : Ω → ℝ) (hg : Measurable g) :
    ρ.evalAEEqFun (AEEqFun.mk g hg.aestronglyMeasurable) = ρ (fun ω => ‖g ω‖ₑ) :=
  ρ.evalAEEqFun_eq_of_ae_eq hg.eNorm (by
    filter_upwards [AEEqFun.coeFn_mk g hg.aestronglyMeasurable] with ω hω
    rw [hω])

@[simp] theorem evalAEEqFun_zero : ρ.evalAEEqFun 0 = 0 := by
  rw [ρ.evalAEEqFun_eq_of_ae_eq (g := 0) measurable_const (by
    filter_upwards [AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω hω
    simp [hω])]
  exact ρ.zero_apply

theorem evalAEEqFun_eq_zero_iff {f : Ω →ₘ[μ] ℝ} : ρ.evalAEEqFun f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [evalAEEqFun, ρ.eq_zero_iff stronglyMeasurable_mk_measurable.eNorm] at h
    refine AEEqFun.ext ?_
    filter_upwards [h, f.aestronglyMeasurable.ae_eq_mk,
      AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)] with ω h0 hmk hz
    rw [hz]
    have hnorm : ‖f ω‖ₑ = 0 := by simpa [← hmk] using h0
    simpa [eNorm_eq_zero] using hnorm
  · rintro rfl; exact ρ.evalAEEqFun_zero

theorem evalAEEqFun_add_le (f g : Ω →ₘ[μ] ℝ) :
    ρ.evalAEEqFun (f + g) ≤ ρ.evalAEEqFun f + ρ.evalAEEqFun g := by
  let f' := f.aestronglyMeasurable.mk f
  let g' := g.aestronglyMeasurable.mk g
  have hf' : Measurable fun ω => ‖f' ω‖ₑ := stronglyMeasurable_mk_measurable.eNorm
  have hg' : Measurable fun ω => ‖g' ω‖ₑ := stronglyMeasurable_mk_measurable.eNorm
  have hae : (fun ω => ‖(f + g).aestronglyMeasurable.mk (f + g) ω‖ₑ) ≤ᵐ[μ]
      (fun ω => ‖f' ω‖ₑ + ‖g' ω‖ₑ) := by
    filter_upwards [(f + g).aestronglyMeasurable.ae_eq_mk, AEEqFun.coeFn_add f g,
      f.aestronglyMeasurable.ae_eq_mk, g.aestronglyMeasurable.ae_eq_mk] with ω hfg hadd hfa hga
    rw [← hfg, hadd, Pi.add_apply, hfa, hga]
    exact eNorm_add_le _ _
  calc ρ.evalAEEqFun (f + g)
    _ ≤ ρ (fun ω => ‖f' ω‖ₑ + ‖g' ω‖ₑ) :=
        ρ.le_of_ae_le stronglyMeasurable_mk_measurable.eNorm (hf'.add hg') hae
    _ ≤ ρ (fun ω => ‖f' ω‖ₑ) + ρ (fun ω => ‖g' ω‖ₑ) := ρ.add_le hf' hg'
    _ = ρ.evalAEEqFun f + ρ.evalAEEqFun g := rfl

theorem evalAEEqFun_smul (c : ℝ) (f : Ω →ₘ[μ] ℝ) :
    ρ.evalAEEqFun (c • f) = ‖c‖ₑ * ρ.evalAEEqFun f := by
  let f' := f.aestronglyMeasurable.mk f
  have hf' : Measurable fun ω => ‖f' ω‖ₑ := stronglyMeasurable_mk_measurable.eNorm
  have hcf : (fun ω => ‖c‖ₑ * ‖f' ω‖ₑ) =ᵐ[μ] fun ω => ‖(c • f) ω‖ₑ := by
    filter_upwards [f.aestronglyMeasurable.ae_eq_mk, AEEqFun.coeFn_smul c f] with ω hmk hsm
    rw [hsm, Pi.smul_apply, hmk, eNorm_smul]
  rw [ρ.evalAEEqFun_eq_of_ae_eq (measurable_const.mul hf') hcf]
  rw [Real.eNorm_eq_ofReal_abs]
  by_cases hc : c = 0
  · subst hc
    simp only [abs_zero, ENNReal.ofReal_zero, zero_mul]
    rw [show (fun _ : Ω => (0 : ℝ≥0∞)) * (fun ω => ‖f' ω‖ₑ) = 0 from by ext ω; simp]
    exact ρ.zero_apply
  · have hc_pos : 0 < |c| := abs_pos.2 hc
    exact ρ.smul hc_pos hf'

theorem evalAEEqFun_mono_abs {f g : Ω →ₘ[μ] ℝ} (hfg : |f| ≤ |g|) :
    ρ.evalAEEqFun f ≤ ρ.evalAEEqFun g := by
  let f' := f.aestronglyMeasurable.mk f
  let g' := g.aestronglyMeasurable.mk g
  rw [← AEEqFun.coeFn_le] at hfg
  have hae : (fun ω => ‖f' ω‖ₑ) ≤ᵐ[μ] fun ω => ‖g' ω‖ₑ := by
    filter_upwards [hfg, AEEqFun.coeFn_abs f, AEEqFun.coeFn_abs g,
      f.aestronglyMeasurable.ae_eq_mk, g.aestronglyMeasurable.ae_eq_mk] with ω hle ha hb hfa hga
    rw [ha, hb] at hle
    dsimp only [f', g']
    rw [← hfa, ← hga, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hle
  exact ρ.le_of_ae_le stronglyMeasurable_mk_measurable.eNorm stronglyMeasurable_mk_measurable.eNorm
    hae

theorem evalAEEqFun_abs (f : Ω →ₘ[μ] ℝ) : ρ.evalAEEqFun |f| = ρ.evalAEEqFun f := by
  have h1 : ρ.evalAEEqFun |f| ≤ ρ.evalAEEqFun f := by
    refine ρ.evalAEEqFun_mono_abs ?_
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs |f|, AEEqFun.coeFn_abs f] with ω h1 h2
    rw [h1, h2, abs_abs]
  have h2 : ρ.evalAEEqFun f ≤ ρ.evalAEEqFun |f| := by
    refine ρ.evalAEEqFun_mono_abs ?_
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs |f|, AEEqFun.coeFn_abs f] with ω h1 h2
    rw [h1, h2, abs_abs]
  exact le_antisymm h1 h2

end AEEqFunEval

end FunctionNorm

/-! ### The Normed Vector Lattice `FunctionSpace ρ` -/

/-- The normed vector lattice `FunctionSpace ρ` of `μ`-a.e. equivalence classes of measurable
functions `f` with `ρ(|f|) < ∞` (`Definition 2.1`). -/
@[ext] structure FunctionSpace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : FunctionNorm μ) where
  /-- Underlying element of `L⁰(μ)` (`Ω →ₘ[μ] ℝ`). -/
  val : Ω →ₘ[μ] ℝ
  /-- Finiteness of the function norm `ρ(|val|) < ∞`. -/
  lt_top : ρ.evalAEEqFun val < ⊤

namespace FunctionSpace

section Instances
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ : FunctionNorm μ}

theorem val_injective : Function.Injective (FunctionSpace.val (ρ := ρ)) :=
  fun _ _ h => FunctionSpace.ext h

instance instZero : Zero (FunctionSpace ρ) :=
  ⟨⟨0, by rw [FunctionNorm.evalAEEqFun_zero]; exact ENNReal.zero_lt_top⟩⟩

instance instInhabited : Inhabited (FunctionSpace ρ) := ⟨0⟩

instance instAdd : Add (FunctionSpace ρ) :=
  ⟨fun f g => ⟨f.val + g.val,
    (ρ.evalAEEqFun_add_le f.val g.val).trans_lt (ENNReal.add_lt_top.2 ⟨f.lt_top, g.lt_top⟩)⟩⟩

instance instNeg : Neg (FunctionSpace ρ) :=
  ⟨fun f => ⟨-f.val, by
    rw [show -f.val = (-1 : ℝ) • f.val from (neg_one_smul ℝ f.val).symm,
      ρ.evalAEEqFun_smul, Real.eNorm_eq_ofReal_abs, abs_neg, abs_one, ENNReal.ofReal_one,
      one_mul]
    exact f.lt_top⟩⟩

instance instSub : Sub (FunctionSpace ρ) :=
  ⟨fun f g => ⟨f.val - g.val, by
    rw [sub_eq_add_neg]
    exact (ρ.evalAEEqFun_add_le f.val (-g.val)).trans_lt
      (ENNReal.add_lt_top.2 ⟨f.lt_top, (-g).lt_top⟩)⟩⟩

instance instSMul : SMul ℝ (FunctionSpace ρ) :=
  ⟨fun c f => ⟨c • f.val, by
    rw [ρ.evalAEEqFun_smul]
    exact ENNReal.mul_lt_top (by simp) f.lt_top⟩⟩

instance instNSmul : SMul ℕ (FunctionSpace ρ) :=
  ⟨fun n f => ⟨n • f.val, by
    rw [← Nat.cast_smul_eq_nsmul ℝ n f.val, ρ.evalAEEqFun_smul]
    exact ENNReal.mul_lt_top (by simp) f.lt_top⟩⟩

instance instZSmul : SMul ℤ (FunctionSpace ρ) :=
  ⟨fun n f => ⟨n • f.val, by
    rw [← Int.cast_smul_eq_zsmul ℝ n f.val, ρ.evalAEEqFun_smul]
    exact ENNReal.mul_lt_top (by simp) f.lt_top⟩⟩

instance instAddCommGroup : AddCommGroup (FunctionSpace ρ) :=
  val_injective.addCommGroup FunctionSpace.val rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule : Module ℝ (FunctionSpace ρ) :=
  val_injective.module ℝ
    { toFun := FunctionSpace.val
      map_add' := fun _ _ => rfl
      map_zero' := rfl }
    (fun _ _ => rfl)

instance instPartialOrder : PartialOrder (FunctionSpace ρ) :=
  PartialOrder.lift FunctionSpace.val val_injective

private lemma abs_sup_le_abs_add_abs_real (a b : ℝ) : |a ⊔ b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [sup_of_le_right h]; exact le_add_of_nonneg_left (abs_nonneg a)
  · rw [sup_of_le_left h]; exact le_add_of_nonneg_right (abs_nonneg b)

private lemma abs_inf_le_abs_add_abs_real (a b : ℝ) : |a ⊓ b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [inf_of_le_left h]; exact le_add_of_nonneg_right (abs_nonneg b)
  · rw [inf_of_le_right h]; exact le_add_of_nonneg_left (abs_nonneg a)

instance instSup : Max (FunctionSpace ρ) :=
  ⟨fun f g => ⟨f.val ⊔ g.val, by
    refine (ρ.evalAEEqFun_mono_abs ?_).trans_lt
      ((ρ.evalAEEqFun_add_le |f.val| |g.val|).trans_lt
        (ENNReal.add_lt_top.2 ⟨(ρ.evalAEEqFun_abs f.val).symm ▸ f.lt_top,
          (ρ.evalAEEqFun_abs g.val).symm ▸ g.lt_top⟩))
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs (f.val ⊔ g.val), AEEqFun.coeFn_sup f.val g.val,
      AEEqFun.coeFn_abs (|f.val| + |g.val|), AEEqFun.coeFn_add |f.val| |g.val|,
      AEEqFun.coeFn_abs f.val, AEEqFun.coeFn_abs g.val] with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, Pi.add_apply, h5, h6]
    exact (abs_sup_le_abs_add_abs_real _ _).trans (le_abs_self _)⟩⟩

instance instInf : Min (FunctionSpace ρ) :=
  ⟨fun f g => ⟨f.val ⊓ g.val, by
    refine (ρ.evalAEEqFun_mono_abs ?_).trans_lt
      ((ρ.evalAEEqFun_add_le |f.val| |g.val|).trans_lt
        (ENNReal.add_lt_top.2 ⟨(ρ.evalAEEqFun_abs f.val).symm ▸ f.lt_top,
          (ρ.evalAEEqFun_abs g.val).symm ▸ g.lt_top⟩))
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs (f.val ⊓ g.val), AEEqFun.coeFn_inf f.val g.val,
      AEEqFun.coeFn_abs (|f.val| + |g.val|), AEEqFun.coeFn_add |f.val| |g.val|,
      AEEqFun.coeFn_abs f.val, AEEqFun.coeFn_abs g.val] with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, Pi.add_apply, h5, h6]
    exact (abs_inf_le_abs_add_abs_real _ _).trans (le_abs_self _)⟩⟩

instance instLattice : Lattice (FunctionSpace ρ) :=
  val_injective.lattice FunctionSpace.val (by rintro _ _; rfl) (by rintro _ _; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (FunctionSpace ρ) where
  add_le_add_left a b h c := by
    change a.val + c.val ≤ b.val + c.val
    change a.val ≤ b.val at h
    rw [← AEEqFun.coeFn_le] at h ⊢
    filter_upwards [AEEqFun.coeFn_add a.val c.val, AEEqFun.coeFn_add b.val c.val, h]
      with ω h1 h2 hle
    rw [h1, h2]
    exact add_le_add_left hle _

instance instPosSMulMono : PosSMulMono ℝ (FunctionSpace ρ) where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    change c • f.val ≤ c • g.val
    change f.val ≤ g.val at hfg
    rw [← AEEqFun.coeFn_le] at hfg ⊢
    filter_upwards [AEEqFun.coeFn_smul c f.val, AEEqFun.coeFn_smul c g.val, hfg] with ω hf hg h
    rw [hf, hg]
    exact mul_le_mul_of_nonneg_left h hc

@[simp] theorem val_zero : (0 : FunctionSpace ρ).val = 0 := rfl
@[simp] theorem val_add (f g : FunctionSpace ρ) : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_neg (f : FunctionSpace ρ) : (-f).val = -f.val := rfl
@[simp] theorem val_sub (f g : FunctionSpace ρ) : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_smul (c : ℝ) (f : FunctionSpace ρ) : (c • f).val = c • f.val := rfl
@[simp] theorem val_sup (f g : FunctionSpace ρ) : (f ⊔ g).val = f.val ⊔ g.val := rfl
@[simp] theorem val_inf (f g : FunctionSpace ρ) : (f ⊓ g).val = f.val ⊓ g.val := rfl
@[simp] theorem val_abs (f : FunctionSpace ρ) : |f|.val = |f.val| := by
  change (f ⊔ -f).val = f.val ⊔ -f.val; rfl
@[simp] theorem val_le_val {f g : FunctionSpace ρ} : f.val ≤ g.val ↔ f ≤ g := Iff.rfl

noncomputable instance instNorm : Norm (FunctionSpace ρ) where
  norm f := (ρ.evalAEEqFun f.val).toReal

theorem norm_def (f : FunctionSpace ρ) : ‖f‖ = (ρ.evalAEEqFun f.val).toReal := rfl

theorem ennreal_ofReal_norm (f : FunctionSpace ρ) :
    ENNReal.ofReal ‖f‖ = ρ.evalAEEqFun f.val :=
  ENNReal.ofReal_toReal f.lt_top.ne

theorem normedSpaceCore (ρ : FunctionNorm μ) : NormedSpace.Core ℝ (FunctionSpace ρ) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_eq_zero_iff f := by
    change (ρ.evalAEEqFun f.val).toReal = 0 ↔ f = 0
    rw [ENNReal.toReal_eq_zero_iff, ρ.evalAEEqFun_eq_zero_iff]
    exact ⟨fun h => FunctionSpace.ext (h.resolve_right f.lt_top.ne),
      fun h => Or.inl (congrArg FunctionSpace.val h)⟩
  norm_smul c f := by
    simp only [norm_def, val_smul, ρ.evalAEEqFun_smul, Real.norm_eq_abs,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]
  norm_triangle f g := by
    simp only [norm_def, val_add]
    have h_add := ENNReal.toReal_add f.lt_top.ne g.lt_top.ne
    rw [← h_add]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨f.lt_top, g.lt_top⟩).ne
      (ρ.evalAEEqFun_add_le f.val g.val)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FunctionSpace ρ) :=
  NormedAddCommGroup.ofCore (normedSpaceCore ρ)

noncomputable instance instNormedSpace : NormedSpace ℝ (FunctionSpace ρ) :=
  NormedSpace.ofCore (normedSpaceCore ρ)

instance instHasSolidNorm : HasSolidNorm (FunctionSpace ρ) where
  solid {x y} hxy := by
    change (ρ.evalAEEqFun x.val).toReal ≤ (ρ.evalAEEqFun y.val).toReal
    exact ENNReal.toReal_mono y.lt_top.ne (ρ.evalAEEqFun_mono_abs hxy)

/-- Coercion of `FunctionSpace ρ` to `Ω →ₘ[μ] ℝ` as a linear map. -/
@[expose] def toAEEqFunLM : FunctionSpace ρ →ₗ[ℝ] (Ω →ₘ[μ] ℝ) where
  toFun := FunctionSpace.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instKoetheFunctionSpace [CompleteSpace (FunctionSpace ρ)] :
    KoetheFunctionSpace μ (FunctionSpace ρ) where
  toAEEqFun := toAEEqFunLM
  toAEEqFun_injective := val_injective
  le_iff_toAEEqFun_le _ _ := Iff.rfl
  exists_of_abs_le h g hle :=
    ⟨⟨h, (ρ.evalAEEqFun_mono_abs hle).trans_lt g.lt_top⟩, rfl⟩

/-- Construct an element of `FunctionSpace ρ` from a measurable function `f : Ω → ℝ` with finite
function norm. -/
noncomputable def ofMeasurable {g : Ω → ℝ} (hg : Measurable g)
    (hfin : ρ (fun ω => ‖g ω‖ₑ) < ⊤) : FunctionSpace ρ :=
  ⟨AEEqFun.mk g hg.aestronglyMeasurable,
    (ρ.evalAEEqFun_eq_of_measurable g hg).symm ▸ hfin⟩

@[simp] theorem val_ofMeasurable {g : Ω → ℝ} (hg : Measurable g)
    (hfin : ρ (fun ω => ‖g ω‖ₑ) < ⊤) :
    (ofMeasurable hg hfin).val = AEEqFun.mk g hg.aestronglyMeasurable := by
  unfold ofMeasurable; rfl

theorem norm_ofMeasurable {g : Ω → ℝ} (hg : Measurable g)
    (hfin : ρ (fun ω => ‖g ω‖ₑ) < ⊤) :
    ‖ofMeasurable hg hfin‖ = (ρ (fun ω => ‖g ω‖ₑ)).toReal := by
  rw [norm_def, val_ofMeasurable, ρ.evalAEEqFun_eq_of_measurable g hg]

theorem norm_eq_toReal_of_ae_eq (f : FunctionSpace ρ) {g : Ω → ℝ≥0∞}
    (hg : Measurable g) (hfg : g =ᵐ[μ] fun ω => ‖f.val ω‖ₑ) :
    ‖f‖ = (ρ g).toReal := by
  rw [norm_def, ρ.evalAEEqFun_eq_of_ae_eq hg hfg]

theorem ennreal_norm_eq_of_ae_eq (f : FunctionSpace ρ) {g : Ω → ℝ≥0∞}
    (hg : Measurable g) (hfg : g =ᵐ[μ] fun ω => ‖f.val ω‖ₑ) :
    ENNReal.ofReal ‖f‖ = ρ g := by
  rw [ennreal_ofReal_norm, ρ.evalAEEqFun_eq_of_ae_eq hg hfg]

/-- Indicator truncation `f · 1_F` inside `FunctionSpace ρ`. -/
noncomputable def indicator (f : FunctionSpace ρ) {F : Set Ω} (hF : MeasurableSet F) :
    FunctionSpace ρ :=
  ⟨AEEqFun.mk (F.indicator f.val) (f.val.aestronglyMeasurable.indicator hF), by
    refine (ρ.evalAEEqFun_mono_abs ?_).trans_lt f.lt_top
    rw [← AEEqFun.coeFn_le]
    filter_upwards [AEEqFun.coeFn_abs (AEEqFun.mk (F.indicator f.val) _),
      AEEqFun.coeFn_mk (F.indicator f.val) (f.val.aestronglyMeasurable.indicator hF),
      AEEqFun.coeFn_abs f.val] with ω h1 h2 h3
    rw [h1, h2, h3]
    by_cases hx : ω ∈ F <;> simp [Set.indicator, hx]⟩

@[simp] theorem val_indicator (f : FunctionSpace ρ) {F : Set Ω} (hF : MeasurableSet F) :
    (f.indicator hF).val = AEEqFun.mk (F.indicator f.val)
      (f.val.aestronglyMeasurable.indicator hF) := by
  unfold indicator; rfl

end Instances

/-! ### Riesz–Fischer Completeness Criterion for Countably Subadditive Function Norms -/

section Completeness
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ : FunctionNorm μ}

private lemma measurable_tsum_ennreal {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) :
    Measurable (fun ω => ∑' k, g k ω) := by
  have h_eq : (fun ω => ∑' k, g k ω) = fun ω => ⨆ n : ℕ, ∑ k ∈ Finset.range n, g k ω := by
    ext ω; exact ENNReal.tsum_eq_iSup_nat
  rw [h_eq]
  exact Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => hg k

/-- Generic Riesz–Fischer completeness theorem: if `ρ` is countably subadditive on sequences of
nonnegative measurable functions, then `FunctionSpace ρ` is a Banach space (`CompleteSpace`). -/
theorem completeSpace_of_tsum_le
    (h_tsum : ∀ (g : ℕ → Ω → ℝ≥0∞), (∀ k, Measurable (g k)) →
      ρ (fun ω => ∑' k, g k ω) ≤ ∑' k, ρ (g k)) :
    CompleteSpace (FunctionSpace ρ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose N hN using fun k : ℕ =>
    Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let n : ℕ → ℕ := Nat.rec (N 0) fun k prev => max (prev + 1) (N (k + 1))
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hn_ge : ∀ k : ℕ, N k ≤ n k := fun k => by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let d : ℕ → FunctionSpace ρ := fun k => u (n (k + 1)) - u (n k)
  let d_rep : ℕ → Ω → ℝ := fun k =>
    (d k).val.aestronglyMeasurable.mk (d k).val
  have hd_mble : ∀ k, Measurable (d_rep k) := fun k =>
    (d k).val.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hd_bound : ∀ k : ℕ, ENNReal.ofReal ‖d k‖ ≤ ((1 : ℝ≥0∞) / 2) ^ (k + 1) := fun k => by
    have hk := hN k (n (k + 1)) ((hn_ge k).trans (hn_mono (Nat.lt_succ_self k)).le)
      (n k) (hn_ge k)
    rw [dist_eq_norm] at hk
    calc ENNReal.ofReal ‖d k‖
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := ENNReal.ofReal_le_ofReal hk.le
      _ = ((1 : ℝ≥0∞) / 2) ^ (k + 1) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hnorm_sum_tail : ∀ m : ℕ,
      ∑' k : ℕ, ENNReal.ofReal ‖d (k + m)‖ ≤ ((1 : ℝ≥0∞) / 2) ^ m := fun m => by
    have h_geo : ∑' k : ℕ, ((1 : ℝ≥0∞) / 2) ^ k = 2 := by
      rw [ENNReal.tsum_geometric]; norm_num
    have h_le : ∀ k : ℕ, ENNReal.ofReal ‖d (k + m)‖ ≤
        ((1 : ℝ≥0∞) / 2) ^ (m + 1) * ((1 : ℝ≥0∞) / 2) ^ k := fun k => by
      refine (hd_bound (k + m)).trans_eq ?_
      rw [← pow_add, show (k + m) + 1 = m + 1 + k by ring]
    calc ∑' k : ℕ, ENNReal.ofReal ‖d (k + m)‖
      _ ≤ ∑' k : ℕ, ((1 : ℝ≥0∞) / 2) ^ (m + 1) * ((1 : ℝ≥0∞) / 2) ^ k :=
          tsum_le_tsum h_le
      _ = ((1 : ℝ≥0∞) / 2) ^ (m + 1) * 2 := by rw [ENNReal.tsum_mul_left, h_geo]
      _ = ((1 : ℝ≥0∞) / 2) ^ m := by
          rw [pow_succ, mul_assoc, ENNReal.div_mul_cancel two_ne_zero (by simp), mul_one]
  let M : Ω → ℝ≥0∞ := fun ω => ∑' k, ‖d_rep k ω‖ₑ
  have hM_mble : Measurable M := measurable_tsum_ennreal fun k => (hd_mble k).eNorm
  have hM_lt : ρ M < ⊤ := by
    have h_step : ρ M ≤ ∑' k, ρ (fun ω => ‖d_rep k ω‖ₑ) :=
      h_tsum (fun k ω => ‖d_rep k ω‖ₑ) fun k => (hd_mble k).eNorm
    have h_eq : (fun k => ρ (fun ω => ‖d_rep k ω‖ₑ)) = fun k => ENNReal.ofReal ‖d k‖ := by
      ext k
      exact (FunctionSpace.ennreal_norm_eq_of_ae_eq (d k) (hd_mble k).eNorm
        (by filter_upwards [(d k).val.aestronglyMeasurable.ae_eq_mk] with ω hω
            rw [hω])).symm
    rw [h_eq] at h_step
    have h0 := hnorm_sum_tail 0
    simp only [Nat.add_zero, pow_zero] at h0
    exact (h_step.trans h0).trans_lt (by simp)
  have h_summable_ae : ∀ᵐ ω ∂μ, Summable fun k => ‖d_rep k ω‖ := by
    let M_eral : Ω → EReal := fun ω => (M ω : EReal)
    have hM_eral : (fun ω => erealAbs (M_eral ω)) = M := by
      ext ω
      by_cases htop : M ω = ⊤
      · simp [M_eral, htop, erealAbs]
      · have hm : (M ω : EReal) ≠ ⊥ ∧ (M ω : EReal) ≠ ⊤ := ⟨by simp, by simpa using htop⟩
        simp [M_eral, erealAbs, hm.1, hm.2, EReal.toReal_coe_ennreal,
          abs_of_nonneg ENNReal.toReal_nonneg, htop]
    have hae_fin := ρ.ae_ne_top_of_apply_lt_top (hM_eral.symm ▸ hM_mble) (hM_eral.symm ▸ hM_lt)
    filter_upwards [hae_fin] with ω hω
    have hM_ne : M ω ≠ ⊤ := fun htop => hω.2 (by simp [M_eral, htop])
    have hM_coe : (∑' k, (‖d_rep k ω‖₊ : ℝ≥0∞)) ≠ ⊤ := hM_ne
    exact ENNReal.tsum_coe_ne_top_iff_summable_coe.1 hM_coe
  let u0_rep : Ω → ℝ := (u (n 0)).val.aestronglyMeasurable.mk (u (n 0)).val
  have hu0_mble : Measurable u0_rep :=
    (u (n 0)).val.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let f_lim : Ω → ℝ := fun ω => u0_rep ω + ∑' k, d_rep k ω
  have hs_tendsto : ∀ᵐ ω ∂μ,
      Tendsto (fun m => u0_rep ω + ∑ k ∈ Finset.range m, d_rep k ω) atTop (𝓝 (f_lim ω)) := by
    filter_upwards [h_summable_ae] with ω hω
    exact tendsto_const_nhds.add hω.of_norm.hasSum.tendsto_sum_nat
  have hf_aemeas : AEStronglyMeasurable f_lim μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (hu0_mble.add (Finset.measurable_sum _ fun k _ => hd_mble k)).aestronglyMeasurable)
      hs_tendsto
  let f0 : Ω →ₘ[μ] ℝ := AEEqFun.mk f_lim hf_aemeas
  have hf0_lt : ρ.evalAEEqFun f0 < ⊤ := by
    have hdiff_ae : (fun ω => ‖(f0 - (u (n 0)).val) ω‖ₑ) ≤ᵐ[μ] M := by
      filter_upwards [AEEqFun.coeFn_sub f0 (u (n 0)).val, AEEqFun.coeFn_mk f_lim hf_aemeas,
        (u (n 0)).val.aestronglyMeasurable.ae_eq_mk, h_summable_ae] with ω hsub hmk hu0 _
      rw [hsub, Pi.sub_apply, hmk, hu0]
      dsimp only [f_lim, M]
      rw [add_sub_cancel_left]
      exact eNorm_tsum_le_tsum_eNorm
    have hdiff_lt : ρ.evalAEEqFun (f0 - (u (n 0)).val) < ⊤ := by
      have hr : Measurable fun ω => ‖((f0 - (u (n 0)).val).aestronglyMeasurable.mk
          (f0 - (u (n 0)).val)) ω‖ₑ := FunctionNorm.stronglyMeasurable_mk_measurable.eNorm
      have h_le := ρ.le_of_ae_le hr hM_mble (by
        filter_upwards [(f0 - (u (n 0)).val).aestronglyMeasurable.ae_eq_mk, hdiff_ae]
          with ω hmk hle
        rw [← hmk]; exact hle)
      exact h_le.trans_lt hM_lt
    have hf0_eq : f0 = (f0 - (u (n 0)).val) + (u (n 0)).val := by simp
    rw [hf0_eq]
    exact (ρ.evalAEEqFun_add_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨hdiff_lt, (u (n 0)).lt_top⟩)
  let f : FunctionSpace ρ := ⟨f0, hf0_lt⟩
  refine ⟨f, tendsto_nhds_of_cauchySeq_of_subseq hu hn_mono.tendsto_atTop ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m₀, fun m hm => ?_⟩
  change dist (u (n m)) f < ε
  rw [dist_eq_norm, norm_sub_rev]
  have h_eq_tele : ∀ k : ℕ, (u (n k)).val =
      (u (n 0)).val + ∑ j ∈ Finset.range k, (d j).val := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      change (u (n (k + 1))).val = (u (n k)).val + ((u (n (k + 1))).val - (u (n k)).val)
      rw [add_sub_cancel]
  have h_ae_tail : ∀ᵐ ω ∂μ, (f - u (n m)).val ω = ∑' k, d_rep (k + m) ω := by
    have hd_all : ∀ k : ℕ, ∀ᵐ ω ∂μ, (d k).val ω = d_rep k ω := fun k =>
      (d k).val.aestronglyMeasurable.ae_eq_mk
    filter_upwards [AEEqFun.coeFn_sub f0 (u (n m)).val, AEEqFun.coeFn_mk f_lim hf_aemeas,
      (u (n 0)).val.aestronglyMeasurable.ae_eq_mk,
      AEEqFun.coeFn_add (u (n 0)).val (∑ j ∈ Finset.range m, (d j).val),
      AEEqFun.coeFn_fun_finsetSum (Finset.range m) (fun j => (d j).val),
      ae_all_iff.2 hd_all, h_summable_ae] with ω hsub hmk hu0 hadd hfin hd_ae hsum
    rw [val_sub]
    change (f0 - (u (n m)).val) ω = ∑' k, d_rep (k + m) ω
    rw [hsub, Pi.sub_apply, hmk, h_eq_tele m, hadd, Pi.add_apply, hfin, hu0]
    have hsum_fin : ∑ j ∈ Finset.range m, (d j).val ω = ∑ j ∈ Finset.range m, d_rep j ω :=
      Finset.sum_congr rfl fun j _ => hd_ae j
    rw [hsum_fin]
    have h_split := hsum.of_norm.sum_add_tsum_nat_add m
    dsimp only [f_lim]
    linarith [h_split]
  let tail_rep : Ω → ℝ≥0∞ := fun ω => ∑' k, ‖d_rep (k + m) ω‖ₑ
  have h_tail_mble : Measurable tail_rep :=
    measurable_tsum_ennreal fun k => (hd_mble (k + m)).eNorm
  have h_norm_le : ρ.evalAEEqFun (f - u (n m)).val ≤ ρ tail_rep := by
    refine ρ.le_of_ae_le FunctionNorm.stronglyMeasurable_mk_measurable.eNorm h_tail_mble ?_
    filter_upwards [(f - u (n m)).val.aestronglyMeasurable.ae_eq_mk, h_ae_tail] with ω hmk htail
    rw [← hmk, htail]
    exact eNorm_tsum_le_tsum_eNorm
  have h_tail_bound : ρ tail_rep ≤ ((1 : ℝ≥0∞) / 2) ^ m := by
    have h1 := h_tsum (fun k ω => ‖d_rep (k + m) ω‖ₑ) fun k => (hd_mble (k + m)).eNorm
    have h2 : (fun k => ρ (fun ω => ‖d_rep (k + m) ω‖ₑ)) =
        fun k => ENNReal.ofReal ‖d (k + m)‖ := by
      ext k
      exact (FunctionSpace.ennreal_norm_eq_of_ae_eq (d (k + m)) (hd_mble (k + m)).eNorm
        (by filter_upwards [(d (k + m)).val.aestronglyMeasurable.ae_eq_mk] with ω hω
            rw [hω])).symm
    rw [h2] at h1
    exact h1.trans (hnorm_sum_tail m)
  have h_enn : ENNReal.ofReal ‖f - u (n m)‖ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    rw [FunctionSpace.ennreal_ofReal_norm]
    refine (h_norm_le.trans h_tail_bound).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h_real : ‖f - u (n m)‖ ≤ (1 / 2 : ℝ) ^ m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_enn
  exact h_real.trans_lt (lt_of_le_of_lt
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hm) hm₀)

end Completeness

end FunctionSpace

/-! ### Rearrangement-Invariance and Subrearrangement-Invariance (`Definitions 2.2, 2.5`) -/

/-- `Subtype.val ∘ m` is `MeasurePreserving` from `μ` to `μ.restrict F` and
`QuasiMeasurePreserving` from `μ` to `μ` when `m : MOIso μ (μ.comap Subtype.val : Measure F)`. -/
theorem moIso_coe_measurePreserving_restrict {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} {F : Set Ω} (hF : MeasurableSet F)
    (m : MOIso μ (μ.comap Subtype.val : Measure F)) :
    MeasurePreserving (Subtype.val ∘ m) μ (μ.restrict F) := by
  have hm : Measurable (Subtype.val ∘ m) := by
    rw [← MOIso.coe_toMeasureIso m]
    exact measurable_subtype_coe.comp m.toMeasureIso.measurable
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, Set.preimage_comp]
  have h_mp := m.toMeasureIso.measure_preimage ((measurable_subtype_coe hA).nullMeasurableSet)
  change μ (m ⁻¹' (Subtype.val ⁻¹' A)) = _ at h_mp
  rw [h_mp, Measure.comap_apply₀ Subtype.val μ Subtype.val_injective
      (fun s hs => ((MeasurableEmbedding.subtype_coe hF).measurableSet_image.2
        hs).nullMeasurableSet)
      ((measurable_subtype_coe hA).nullMeasurableSet),
    Measure.restrict_apply hA]
  congr 1
  ext ω; simp [and_comm]

theorem moIso_coe_quasiMeasurePreserving {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} {F : Set Ω} (hF : MeasurableSet F)
    (m : MOIso μ (μ.comap Subtype.val : Measure F)) :
    QuasiMeasurePreserving (Subtype.val ∘ m) μ μ :=
  (moIso_coe_measurePreserving_restrict hF m).quasiMeasurePreserving.mono_right
    Measure.restrict_le_self.absolutelyContinuous

/-- Precomposition `f ∘ m` of `f : Ω →ₘ[μ] ℝ` with an $\mathbb{MO}$-isomorphism
`m : MOIso μ (μ.comap Subtype.val : Measure F)`. -/
noncomputable def moPrecomp {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} {F : Set Ω} (hF : MeasurableSet F)
    (m : MOIso μ (μ.comap Subtype.val : Measure F)) (f : Ω →ₘ[μ] ℝ) : Ω →ₘ[μ] ℝ :=
  f.compQuasiMeasurePreserving (Subtype.val ∘ m) (moIso_coe_quasiMeasurePreserving hF m)

theorem moPrecomp_eq_mk {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} {F : Set Ω} (hF : MeasurableSet F)
    (m : MOIso μ (μ.comap Subtype.val : Measure F)) (f : Ω →ₘ[μ] ℝ) :
    (moPrecomp hF m f : Ω → ℝ) =ᵐ[μ] fun ω => f (m ω).1 := by
  rw [moPrecomp, AEEqFun.compQuasiMeasurePreserving_eq_mk]
  exact AEEqFun.coeFn_mk _ _

namespace FunctionNorm

/-- A function norm `ρ` on `(Ω, μ)` is **rearrangement-invariant** (`Definition 2.3`, `[BS88]`)
if `ρ f = ρ g` for all equimeasurable nonnegative measurable functions `f, g : Ω → ℝ≥0∞`. -/
def IsRearrangementInvariant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : FunctionNorm μ) : Prop :=
  ∀ ⦃f g : Ω → ℝ≥0∞⦄, Measurable f → Measurable g → Equimeasurable f μ g μ → ρ f = ρ g

@[simp] theorem isRearrangementInvariant_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : FunctionNorm μ) :
    ρ.IsRearrangementInvariant ↔
      ∀ ⦃f g : Ω → ℝ≥0∞⦄, Measurable f → Measurable g → Equimeasurable f μ g μ → ρ f = ρ g :=
  Iff.rfl

theorem IsRearrangementInvariant.norm_eq_of_equimeasurableENorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ρ : FunctionNorm μ} (hρ : ρ.IsRearrangementInvariant)
    {f g : FunctionSpace ρ} (heq : EquimeasurableENorm (f.val : Ω → ℝ) μ (g.val : Ω → ℝ) μ) :
    ‖f‖ = ‖g‖ := by
  let f' := f.val.aestronglyMeasurable.mk f.val
  let g' := g.val.aestronglyMeasurable.mk g.val
  have heq' : Equimeasurable (fun ω => ‖f' ω‖ₑ) μ (fun ω => ‖g' ω‖ₑ) μ := by
    refine Equimeasurable.congr_ae (f₁ := fun ω => ‖f.val ω‖ₑ) (g₁ := fun ω => ‖g.val ω‖ₑ) ?_ ?_
      heq.equimeasurable_enorm
    · filter_upwards [f.val.aestronglyMeasurable.ae_eq_mk] with ω hω; rw [hω]
    · filter_upwards [g.val.aestronglyMeasurable.ae_eq_mk] with ω hω; rw [hω]
  simp only [FunctionSpace.norm_def, FunctionNorm.evalAEEqFun]
  rw [hρ f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
    g.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm heq']

/-- A function norm `ρ` on a totally ordered `σ`-finite measure space `(Ω, μ)` with `μ(Ω) = ∞`
is **subrearrangement-invariant** (`Definition 2.6`) if `‖f ∘ m‖_X = ‖f 1_F‖_X` (with `f ∘ m ∈ X`)
for all `f ∈ X`, measurable `F ⊆ Ω`, and `m ∈ MO(Ω, F)`. -/
def IsSubrearrangementInvariant {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} (ρ : FunctionNorm μ) : Prop :=
  ∀ (f : FunctionSpace ρ) (F : Set Ω) (hF : MeasurableSet F)
    (m : MOIso μ (μ.comap Subtype.val : Measure F)),
    ρ.evalAEEqFun (moPrecomp hF m f.val) = ρ.evalAEEqFun (f.indicator hF).val

@[simp] theorem isSubrearrangementInvariant_iff {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} (ρ : FunctionNorm μ) :
    ρ.IsSubrearrangementInvariant ↔
      ∀ (f : FunctionSpace ρ) (F : Set Ω) (hF : MeasurableSet F)
        (m : MOIso μ (μ.comap Subtype.val : Measure F)),
        ρ.evalAEEqFun (moPrecomp hF m f.val) = ρ.evalAEEqFun (f.indicator hF).val :=
  Iff.rfl

end FunctionNorm

/-- A Banach-equivalent norm `N : FunctionSpace ρ → ℝ` on `FunctionSpace ρ`. -/
def IsEquivBanachNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ρ : FunctionNorm μ)
    (N : FunctionSpace ρ → ℝ) : Prop :=
  (∀ f, 0 ≤ N f) ∧
    (∀ f g, N (f + g) ≤ N f + N g) ∧
    (∀ (c : ℝ) (f : FunctionSpace ρ), N (c • f) = |c| * N f) ∧
    ∃ c > 0, ∃ C > 0, ∀ f, c * ‖f‖ ≤ N f ∧ N f ≤ C * ‖f‖

@[simp] theorem isEquivBanachNorm_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : FunctionNorm μ) (N : FunctionSpace ρ → ℝ) :
    IsEquivBanachNorm ρ N ↔
      (∀ f, 0 ≤ N f) ∧
        (∀ f g, N (f + g) ≤ N f + N g) ∧
        (∀ (c : ℝ) (f : FunctionSpace ρ), N (c • f) = |c| * N f) ∧
        ∃ c > 0, ∃ C > 0, ∀ f, c * ‖f‖ ≤ N f ∧ N f ≤ C * ‖f‖ :=
  Iff.rfl

/-- A norm `N` on `FunctionSpace ρ` is rearrangement-invariant if `N f = N g` for all
equimeasurable `f, g ∈ FunctionSpace ρ`. -/
def IsRearrangementInvariantNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ : FunctionNorm μ} (N : FunctionSpace ρ → ℝ) : Prop :=
  ∀ f g : FunctionSpace ρ, EquimeasurableENorm (f.val : Ω → ℝ) μ (g.val : Ω → ℝ) μ → N f = N g

@[simp] theorem isRearrangementInvariantNorm_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ : FunctionNorm μ} (N : FunctionSpace ρ → ℝ) :
    IsRearrangementInvariantNorm N ↔
      ∀ f g : FunctionSpace ρ,
        EquimeasurableENorm (f.val : Ω → ℝ) μ (g.val : Ω → ℝ) μ → N f = N g :=
  Iff.rfl

/-- `FunctionSpace ρ` is **essentially rearrangement-invariant** (`Definition 2.3`) if it admits an
equivalent rearrangement-invariant norm. -/
def IsEssentiallyRearrangementInvariantNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : FunctionNorm μ) : Prop :=
  ∃ N : FunctionSpace ρ → ℝ, IsEquivBanachNorm ρ N ∧ IsRearrangementInvariantNorm N

@[simp] theorem isEssentiallyRearrangementInvariantNorm_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (ρ : FunctionNorm μ) :
    IsEssentiallyRearrangementInvariantNorm ρ ↔
      ∃ N : FunctionSpace ρ → ℝ, IsEquivBanachNorm ρ N ∧ IsRearrangementInvariantNorm N :=
  Iff.rfl

/-- A norm `N` on `FunctionSpace ρ` is subrearrangement-invariant if `N (f ∘ m) = N (f 1_F)`
whenever `f ∘ m ∈ FunctionSpace ρ`. -/
def IsSubrearrangementInvariantNorm {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} {ρ : FunctionNorm μ} (N : FunctionSpace ρ → ℝ) : Prop :=
  ∀ (f f_comp : FunctionSpace ρ) (F : Set Ω) (hF : MeasurableSet F)
    (m : MOIso μ (μ.comap Subtype.val : Measure F)),
    f_comp.val = moPrecomp hF m f.val → N f_comp = N (f.indicator hF)

@[simp] theorem isSubrearrangementInvariantNorm_iff {Ω : Type*} [MeasurableSpace Ω]
    [LinearOrder Ω] {μ : Measure Ω} {ρ : FunctionNorm μ} (N : FunctionSpace ρ → ℝ) :
    IsSubrearrangementInvariantNorm N ↔
      ∀ (f f_comp : FunctionSpace ρ) (F : Set Ω) (hF : MeasurableSet F)
        (m : MOIso μ (μ.comap Subtype.val : Measure F)),
        f_comp.val = moPrecomp hF m f.val → N f_comp = N (f.indicator hF) :=
  Iff.rfl

/-- `FunctionSpace ρ` is **essentially subrearrangement-invariant** (`Definition 2.6`) if it admits
an equivalent subrearrangement-invariant norm. -/
def IsEssentiallySubrearrangementInvariantNorm {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω]
    {μ : Measure Ω} (ρ : FunctionNorm μ) : Prop :=
  ∃ N : FunctionSpace ρ → ℝ, IsEquivBanachNorm ρ N ∧ IsSubrearrangementInvariantNorm N

@[simp] theorem isEssentiallySubrearrangementInvariantNorm_iff {Ω : Type*} [MeasurableSpace Ω]
    [LinearOrder Ω] {μ : Measure Ω} (ρ : FunctionNorm μ) :
    IsEssentiallySubrearrangementInvariantNorm ρ ↔
      ∃ N : FunctionSpace ρ → ℝ, IsEquivBanachNorm ρ N ∧ IsSubrearrangementInvariantNorm N :=
  Iff.rfl

theorem isEquivBanachNorm_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ρ : FunctionNorm μ) : IsEquivBanachNorm ρ (fun f : FunctionSpace ρ => ‖f‖) :=
  ⟨fun f => norm_nonneg f, fun x y => norm_add_le x y, fun c f => norm_smul c f,
    ⟨1, zero_lt_one, 1, zero_lt_one, fun x => ⟨by simp, by simp⟩⟩⟩

/-- Every measure-preserving pullback of a measurable nonnegative function is measurable and
equimeasurable with the original function (`Proposition 2.9`). -/
theorem mpt_equimeasurable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μE : Measure E} {μF : Measure F} {m : E → F} (hm : MeasurePreserving m μE μF)
    {f : F → ℝ≥0∞} (hf : Measurable f) :
    Measurable (f ∘ m) ∧ Equimeasurable (f ∘ m) μE f μF :=
  ⟨hf.comp hm.measurable, hm.equimeasurable_comp hf.aemeasurable⟩

/-- Every rearrangement-invariant function space is subrearrangement-invariant
(`Proposition 2.10`). -/
theorem FunctionNorm.IsRearrangementInvariant.isSubrearrangementInvariant
    {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω] {μ : Measure Ω} {ρ : FunctionNorm μ}
    (hρ : ρ.IsRearrangementInvariant) : ρ.IsSubrearrangementInvariant := by
  intro f F hF m
  let g_rep : Ω → ℝ := f.val.aestronglyMeasurable.mk f.val
  have hg_mble : Measurable g_rep :=
    f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g_comp : Ω → ℝ≥0∞ := fun ω => ‖g_rep (m ω).1‖ₑ
  let g_ind : Ω → ℝ≥0∞ := fun ω => ‖F.indicator g_rep ω‖ₑ
  have hg_comp_mble : Measurable g_comp :=
    hg_mble.eNorm.comp (measurable_subtype_coe.comp m.toMeasureIso.measurable)
  have hg_ind_mble : Measurable g_ind := (hg_mble.indicator hF).eNorm
  have h_comp_ae : g_comp =ᵐ[μ] fun ω => ‖moPrecomp hF m f.val ω‖ₑ := by
    have hae_m : (fun ω => g_rep (m ω).1) =ᵐ[μ] fun ω => f.val (m ω).1 := by
      have h_qmp := moIso_coe_quasiMeasurePreserving hF m
      exact h_qmp.ae f.val.aestronglyMeasurable.ae_eq_mk.symm
    filter_upwards [hae_m, moPrecomp_eq_mk hF m f.val] with ω h1 h2
    simp only [g_comp, h1, ← h2]
  have h_ind_ae : g_ind =ᵐ[μ] fun ω => ‖(f.indicator hF).val ω‖ₑ := by
    filter_upwards [f.val.aestronglyMeasurable.ae_eq_mk,
      AEEqFun.coeFn_mk (F.indicator f.val) (f.val.aestronglyMeasurable.indicator hF)]
      with ω h1 h2
    rw [FunctionSpace.val_indicator, h2]
    dsimp only [g_ind]
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h1]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have heq_sub : Equimeasurable g_comp μ (fun x : F => ‖g_rep x.1‖ₑ) (μ.comap Subtype.val) :=
    (mpt_equimeasurable m.measurePreserving_toFun (hg_mble.eNorm.comp measurable_subtype_coe)).2
  have heq_ind : Equimeasurable g_ind μ (fun x : F => ‖g_rep x.1‖ₑ) (μ.comap Subtype.val) := by
    rw [equimeasurable_iff]
    intro c
    have h_lhs : {ω : Ω | c < g_ind ω} = F ∩ {ω : Ω | c < ‖g_rep ω‖ₑ} := by
      ext ω
      by_cases hω : ω ∈ F
      · simp [g_ind, hω]
      · simp [g_ind, hω]
    have h_rhs : Subtype.val '' {x : F | c < ‖g_rep x.1‖ₑ} = F ∩ {ω : Ω | c < ‖g_rep ω‖ₑ} := by
      ext ω
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun ⟨hxF, hx⟩ => ⟨⟨ω, hxF⟩, hx, rfl⟩⟩
    have h_comap : (μ.comap Subtype.val) {x : F | c < ‖g_rep x.1‖ₑ} =
        μ (Subtype.val '' {x : F | c < ‖g_rep x.1‖ₑ}) :=
      Measure.comap_apply₀ Subtype.val μ Subtype.val_injective
        (fun s hs =>
          ((MeasurableEmbedding.subtype_coe hF).measurableSet_image.2 hs).nullMeasurableSet)
        ((measurableSet_lt measurable_const
          (hg_mble.eNorm.comp measurable_subtype_coe)).nullMeasurableSet)
    rw [h_lhs, ← h_rhs, h_comap]
  rw [ρ.evalAEEqFun_eq_of_ae_eq hg_comp_mble h_comp_ae,
    ρ.evalAEEqFun_eq_of_ae_eq hg_ind_mble h_ind_ae]
  exact hρ hg_comp_mble hg_ind_mble (heq_sub.trans heq_ind.symm)

theorem FunctionNorm.IsRearrangementInvariant.isSubrearrangementInvariantNorm
    {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω] {μ : Measure Ω} {ρ : FunctionNorm μ}
    (hρ : ρ.IsRearrangementInvariant) :
    IsSubrearrangementInvariantNorm (fun f : FunctionSpace ρ => ‖f‖) := by
  intro f f_comp F hF m hf_comp
  have hsri := hρ.isSubrearrangementInvariant f F hF m
  rw [← hf_comp] at hsri
  simp only [FunctionSpace.norm_def, hsri]

end Papers.arxiv_1903_04009
