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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1911_12976.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 6.4: Wind Flow Estimation Pilot-Balloon TVMDP

Formalization of the Section 6.4 (`\label{wfe}`, `main.tex:625-657`) pilot-balloon wind flow
estimation model from *Learning and Planning for Time-Varying MDPs Using Maximum Likelihood
Estimation* (`arXiv:1911.12976v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.WindDir`, `Papers.arxiv_1911_12976.windAngle`,
  `Papers.arxiv_1911_12976.windSector`, `Papers.arxiv_1911_12976.windDirProb`: four cardinal
  motion directions (`0`, `π/2`, `π`, `3π/2`) obtained by rounding `O ~ 𝒩(d, 1/2)` to the
  nearest `π / 2` modulo `2π`, using the normalized density `(√π)⁻¹ exp(-ω²)`.
- `Papers.arxiv_1911_12976.sum_windDirProb_eq_one`: exact probability normalization across all
  four wind-induced grid steps.
- `Papers.arxiv_1911_12976.paperWindDirProb`,
  `Papers.arxiv_1911_12976.sum_paperWindDirProb_eq_two`: literal formula of `main.tex:637`
  with factor `2 / √π`, summing to `2 ≠ 1` (see `README.md`, `## Formalization Notes`).
- `Papers.arxiv_1911_12976.windFlowStep`, `Papers.arxiv_1911_12976.windFlowKernel`,
  `Papers.arxiv_1911_12976.isTVMDPKernel_windFlowKernel`: arbitrarily large `(n + 3) × (n + 3)`
  toroidal-grid single-action TVMDP with spatially uniform wind transition dynamics.
- `Papers.arxiv_1911_12976.windDirProb_sub_abs_le`,
  `Papers.arxiv_1911_12976.satisfiesDriftBound_windFlowKernel`: rigorous step-change upper
  bound `≤ 0.04` (hence valid bound `ε = 0.05`) whenever `|d' - d| ≤ 4π / 180`.
- `Papers.arxiv_1911_12976.exists_windFlow_drift_gt_003`,
  `Papers.arxiv_1911_12976.not_satisfiesDriftBound_windFlowKernel_003`: explicit witness showing
  that the intentionally under-estimated bound `ε = 0.03` fails for `d(t) = π/4 - t · 4π/180`.
- `Papers.arxiv_1911_12976.exists_windDir_sub_ge_001`: lower bound proving `max_o |ΔP| ≥ 0.01`
  for every step `2π / 180 ≤ |d' - d| ≤ 4π / 180`.

## Source correspondence

- Section 6.4 (`\label{wfe}`, `main.tex:625-657`).
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_1911_12976

section WindDirModel

/-- Four cardinal pilot-balloon movement directions of Section 6.4 (`main.tex:635`). -/
inductive WindDir : Type
  | east
  | north
  | west
  | south
  deriving DecidableEq

instance instInhabitedWindDir : Inhabited WindDir := ⟨.east⟩

instance instFintypeWindDir : Fintype WindDir where
  elems := {.east, .north, .west, .south}
  complete o := by cases o <;> simp

/-- Angle with the positive `x`-axis (`0`, `π / 2`, `π`, `3π / 2`) for each `WindDir`. -/
def windAngle : WindDir → ℝ
  | .east => 0
  | .north => Real.pi / 2
  | .west => Real.pi
  | .south => 3 * Real.pi / 2

private def windDirToFin : WindDir ≃ Fin 4 where
  toFun | .east => 0 | .north => 1 | .west => 2 | .south => 3
  invFun | 0 => .east | 1 => .north | 2 => .west | 3 => .south
  left_inv o := by cases o <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def windProdEquivInt : WindDir × ℤ ≃ ℤ where
  toFun p := 4 * p.2 + (windDirToFin p.1).1
  invFun k := (windDirToFin.symm ⟨(k % 4).toNat, by omega⟩, k / 4)
  left_inv p := by
    rcases p with ⟨o, n⟩
    have h0 : (windDirToFin o).1 < 4 := (windDirToFin o).isLt
    have hmod : (4 * n + (windDirToFin o).1 : ℤ) % 4 = (windDirToFin o).1 := by omega
    have hdiv : (4 * n + (windDirToFin o).1 : ℤ) / 4 = n := by omega
    ext
    · simp only [hmod, Int.toNat_natCast, Fin.eta, Equiv.symm_apply_apply]
    · exact hdiv
  right_inv k := by
    dsimp only
    have hlt : (k % 4).toNat < 4 := by omega
    simp only [Equiv.apply_symm_apply]
    omega

private lemma windAngle_eq (o : WindDir) :
    windAngle o = ((windDirToFin o).1 : ℝ) * (Real.pi / 2) := by
  cases o <;> simp [windAngle, windDirToFin] <;> ring

private abbrev windDensity (ω : ℝ) : ℝ :=
  gaussianPDFReal 0 (1 / 2 : ℝ≥0) ω

private lemma windDensity_eq (ω : ℝ) :
    windDensity ω = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(ω ^ 2)) := by
  rw [windDensity, gaussianPDFReal_def]
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hv]; ring_nf

private lemma windDensity_nonneg (ω : ℝ) : 0 ≤ windDensity ω :=
  gaussianPDFReal_nonneg 0 (1 / 2 : ℝ≥0) ω

private lemma integrable_windDensity : Integrable windDensity :=
  integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)

/-- Half-open `2nπ`-wrapped quadrant interval `[2nπ + o - π/4 - d, 2nπ + o + π/4 - d)` on which
the normal angle offset `O - d ~ 𝒩(0, 1/2)` rounds to direction `o`. -/
def windSector (o : WindDir) (d : ℝ) (n : ℤ) : Set ℝ :=
  Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d)
    (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d)

private def quadIco (d : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (Real.pi / 2) - Real.pi / 4 - d)
    ((k : ℝ) * (Real.pi / 2) + Real.pi / 4 - d)

private lemma windSector_eq_quadIco (o : WindDir) (d : ℝ) (n : ℤ) :
    windSector o d n = quadIco d (windProdEquivInt (o, n)) := by
  simp only [windSector, quadIco, windProdEquivInt, Equiv.coe_fn_mk]
  rw [windAngle_eq o]
  congr 1 <;> push_cast <;> ring

private lemma quadIco_disjoint {d : ℝ} : Pairwise (Disjoint on quadIco d) := by
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hle : (k₁ : ℝ) * (Real.pi / 2) + Real.pi / 4 - d ≤
        (k₂ : ℝ) * (Real.pi / 2) - Real.pi / 4 - d := by nlinarith [Real.pi_pos]
    linarith [h₁.2, h₂.1]
  · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hle : (k₂ : ℝ) * (Real.pi / 2) + Real.pi / 4 - d ≤
        (k₁ : ℝ) * (Real.pi / 2) - Real.pi / 4 - d := by nlinarith [Real.pi_pos]
    linarith [h₁.1, h₂.2]

private lemma iUnion_quadIco_eq_univ (d : ℝ) : (⋃ k : ℤ, quadIco d k) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iUnion.mpr ?_
  let k : ℤ := ⌊(ω + d + Real.pi / 4) / (Real.pi / 2)⌋
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have h1 : (k : ℝ) ≤ (ω + d + Real.pi / 4) / (Real.pi / 2) := Int.floor_le _
  have h2 : (ω + d + Real.pi / 4) / (Real.pi / 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, ?_, ?_⟩
  · have := (le_div_iff₀ hpi2).mp h1; linarith
  · have := (div_lt_iff₀ hpi2).mp h2; linarith

private lemma windSector_dir_disjoint (o : WindDir) (d : ℝ) :
    Pairwise (Disjoint on windSector o d) := by
  intro n₁ n₂ hne
  dsimp only [Function.onFun]
  rw [windSector_eq_quadIco, windSector_eq_quadIco]
  exact quadIco_disjoint (windProdEquivInt.injective.ne (by simp [hne]))

private lemma hasSum_quadIco (d : ℝ) :
    HasSum (fun k : ℤ ↦ ∫ ω in quadIco d k, windDensity ω) 1 := by
  have h := hasSum_integral_iUnion (s := quadIco d) (fun _ ↦ measurableSet_Ico) quadIco_disjoint
    integrable_windDensity.integrableOn
  rwa [iUnion_quadIco_eq_univ, setIntegral_univ,
    integral_gaussianPDFReal_eq_one 0 (by norm_num)] at h

/-- Normalized Section 6.4 wind transition probability `P(o | d)`: probability that `O ~ 𝒩(d, 1/2)`
rounds to cardinal angle `windAngle o` modulo `2π`, using the normalized density `(√π)⁻¹ exp(-ω²)`.
-/
def windDirProb (o : WindDir) (d : ℝ) : ℝ :=
  ∑' n : ℤ, ∫ ω in windSector o d n, windDensity ω

private lemma hasSum_windSector (o : WindDir) (d : ℝ) :
    HasSum (fun n : ℤ ↦ ∫ ω in windSector o d n, windDensity ω) (windDirProb o d) :=
  (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) (windSector_dir_disjoint o d)
    integrable_windDensity.integrableOn).summable.hasSum

/-- Nonnegativity of `windDirProb o d` for all directions `o` and angles `d`. -/
theorem windDirProb_nonneg (o : WindDir) (d : ℝ) : 0 ≤ windDirProb o d :=
  tsum_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ico fun _ _ ↦ windDensity_nonneg _

/-- The four wind-induced step probabilities `windDirProb o d` sum to `1` for every wind direction
`d`. -/
theorem sum_windDirProb_eq_one (d : ℝ) : ∑ o : WindDir, windDirProb o d = 1 := by
  have hprod : HasSum (fun p : WindDir × ℤ ↦ ∫ ω in windSector p.1 d p.2, windDensity ω) 1 := by
    have hq := (windProdEquivInt.hasSum_iff).mpr (hasSum_quadIco d)
    refine hq.congr_fun fun p ↦ ?_
    simp [windSector_eq_quadIco]
  have hsum : HasSum (fun o : WindDir ↦ windDirProb o d) 1 :=
    hprod.prod_fiberwise fun o ↦ hasSum_windSector o d
  rw [← hsum.tsum_eq, tsum_fintype]

/-- Literal displayed formula at `main.tex:637` with prefactor `2 / √π` instead of `1 / √π`. -/
def paperWindDirProb (o : WindDir) (d : ℝ) : ℝ :=
  ∑' n : ℤ, ∫ ω in (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d)..
      (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d),
    (2 / Real.sqrt Real.pi) * Real.exp (-(ω ^ 2))

private lemma intervalIntegral_windSector (o : WindDir) (d : ℝ) (n : ℤ) :
    (∫ ω in (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d)..
        (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d), windDensity ω) =
      ∫ ω in windSector o d n, windDensity ω := by
  have hle : 2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d ≤
      2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc, windSector]

/-- The literal formula of `main.tex:637` equals `2 * windDirProb o d` and therefore sums to `2 ≠ 1`
over the four movement directions (see `README.md`, `## Formalization Notes`). -/
theorem sum_paperWindDirProb_eq_two (d : ℝ) :
    (∀ o, paperWindDirProb o d = 2 * windDirProb o d) ∧
      (∑ o : WindDir, paperWindDirProb o d = 2) ∧
      (∑ o : WindDir, paperWindDirProb o d ≠ 1) := by
  have htwo : ∀ o, paperWindDirProb o d = 2 * windDirProb o d := fun o ↦ by
    rw [paperWindDirProb, windDirProb, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpt : (∫ ω in (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d)..
          (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d),
          (2 / Real.sqrt Real.pi) * Real.exp (-(ω ^ 2))) =
        ∫ ω in (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d)..
          (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d), 2 * windDensity ω :=
      intervalIntegral.integral_congr fun ω _ ↦ by rw [windDensity_eq]; ring
    rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral_windSector]
  refine ⟨htwo, ?_, ?_⟩
  · simp_rw [htwo, ← Finset.mul_sum, sum_windDirProb_eq_one, mul_one]
  · simp_rw [htwo, ← Finset.mul_sum, sum_windDirProb_eq_one, mul_one]
    norm_num

end WindDirModel

/-! ### Toroidal Grid TVMDP for Pilot-Balloon Wind Flow -/

section WindFlowKernel

/-- Neighbor state on an `(n + 3) × (n + 3)` wrap-around grid after moving one tile in direction
`o`. Taking size `n + 3 ≥ 3` ensures all four cardinal neighbors are distinct for every `n : ℕ`. -/
def windFlowStep (n : ℕ) (s : Fin (n + 3) × Fin (n + 3)) :
    WindDir → Fin (n + 3) × Fin (n + 3)
  | .east => (s.1 + 1, s.2)
  | .north => (s.1, s.2 + 1)
  | .west => (s.1 - 1, s.2)
  | .south => (s.1, s.2 - 1)

private lemma windFlowStep_injective (n : ℕ) (s : Fin (n + 3) × Fin (n + 3)) :
    Function.Injective (windFlowStep n s) := by
  have hadd1 : ∀ x : Fin (n + 3), x + 1 ≠ x := fun x h ↦ by
    have h10 : (1 : Fin (n + 3)) = 0 := add_left_cancel (a := x) (by rw [add_zero]; exact h)
    have hv := congrArg Fin.val h10
    rw [Fin.val_one, Fin.val_zero] at hv
    omega
  have hsub1 : ∀ x : Fin (n + 3), x - 1 ≠ x := fun x h ↦
    hadd1 (x - 1) (by rw [sub_add_cancel]; exact h.symm)
  have h11 : (1 : Fin (n + 3)) + 1 ≠ 0 := fun h0 ↦ by
    have hv := congrArg Fin.val h0
    rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hpm : ∀ x : Fin (n + 3), x + 1 ≠ x - 1 := fun x h ↦
    h11 (add_left_cancel (a := x) (by rw [← add_assoc, h, sub_add_cancel, add_zero]))
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> dsimp only [windFlowStep] at h
  all_goals first
    | rfl
    | exact False.elim (by
        rw [Prod.mk.injEq] at h
        first
        | exact hadd1 s.1 h.1
        | exact hadd1 s.1 h.1.symm
        | exact hsub1 s.1 h.1
        | exact hsub1 s.1 h.1.symm
        | exact hpm s.1 h.1
        | exact hpm s.1 h.1.symm
        | exact hpm s.2 h.2
        | exact hpm s.2 h.2.symm)

/-- Section 6.4 single-action pilot-balloon TVMDP transition kernel on an `(n + 3) × (n + 3)`
toroidal grid with spatially uniform wind dynamics driven by wind direction `d : ℕ → ℝ`. -/
def windFlowKernel (n : ℕ) (d : ℕ → ℝ) :
    Fin (n + 3) × Fin (n + 3) → Unit → Fin (n + 3) × Fin (n + 3) → ℕ → ℝ :=
  fun s _ s' t ↦
    if s' = windFlowStep n s .east then windDirProb .east (d t)
    else if s' = windFlowStep n s .north then windDirProb .north (d t)
    else if s' = windFlowStep n s .west then windDirProb .west (d t)
    else if s' = windFlowStep n s .south then windDirProb .south (d t)
    else 0

private lemma sum_windFlow_branches {S : Type*} [Fintype S] [DecidableEq S]
    {a b c e : S} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (va vb vc ve : ℝ) :
    (∑ x : S, if x = a then va else if x = b then vb else if x = c then vc
      else if x = e then ve else 0) = va + vb + vc + ve := by
  have h := fun (P : S → ℝ) (y : S) ↦ (Finset.add_sum_erase Finset.univ P (Finset.mem_univ y)).symm
  rw [h _ a]; simp only [↓reduceIte]
  have h1 : (∑ x ∈ Finset.univ.erase a, if x = a then va else if x = b then vb
      else if x = c then vc else if x = e then ve else 0) =
      ∑ x ∈ Finset.univ.erase a, if x = b then vb else if x = c then vc
        else if x = e then ve else 0 :=
    Finset.sum_congr rfl fun x hx ↦
      ite_eq_right_iff.mpr fun hxa ↦ False.elim ((Finset.mem_erase.mp hx).1 hxa)
  have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, mem_univ b⟩
  rw [h1, ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]; simp only [↓reduceIte]
  have h2 : (∑ x ∈ (Finset.univ.erase a).erase b, if x = b then vb else if x = c then vc
      else if x = e then ve else 0) =
      ∑ x ∈ (Finset.univ.erase a).erase b, if x = c then vc else if x = e then ve else 0 :=
    Finset.sum_congr rfl fun x hx ↦
      ite_eq_right_iff.mpr fun hxb ↦ False.elim ((Finset.mem_erase.mp hx).1 hxb)
  have hc_mem : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, mem_univ c⟩⟩
  rw [h2, ← Finset.add_sum_erase ((Finset.univ.erase a).erase b) _ hc_mem]; simp only [↓reduceIte]
  have h3 : (∑ x ∈ ((Finset.univ.erase a).erase b).erase c, if x = c then vc
      else if x = e then ve else 0) =
      ∑ x ∈ ((Finset.univ.erase a).erase b).erase c, if x = e then ve else 0 :=
    Finset.sum_congr rfl fun x hx ↦
      ite_eq_right_iff.mpr fun hxc ↦ False.elim ((Finset.mem_erase.mp hx).1 hxc)
  have he_mem : e ∈ ((Finset.univ.erase a).erase b).erase c := Finset.mem_erase.mpr ⟨hce.symm,
    Finset.mem_erase.mpr ⟨hbe.symm, Finset.mem_erase.mpr ⟨hae.symm, mem_univ e⟩⟩⟩
  rw [h3, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun he ↦ False.elim (he he_mem)]
  ring

/-- `windFlowKernel n d` is a valid TVMDP transition kernel on `Fin (n + 3) × Fin (n + 3)` for
every grid parameter `n : ℕ` and every wind-direction sequence `d : ℕ → ℝ`. -/
theorem isTVMDPKernel_windFlowKernel (n : ℕ) (d : ℕ → ℝ) :
    IsTVMDPKernel (windFlowKernel n d) := by
  refine isTVMDPKernel_iff.mpr ⟨fun s _ s' t ↦ ?_, fun s _ t ↦ ?_⟩
  · dsimp only [windFlowKernel]
    split_ifs
    · exact windDirProb_nonneg .east (d t)
    · exact windDirProb_nonneg .north (d t)
    · exact windDirProb_nonneg .west (d t)
    · exact windDirProb_nonneg .south (d t)
    · exact le_rfl
  · have hinj := windFlowStep_injective n s
    dsimp only [windFlowKernel]
    rw [sum_windFlow_branches
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
    have hsum := sum_windDirProb_eq_one (d t)
    have h4 : ∑ o : WindDir, windDirProb o (d t) =
        windDirProb .east (d t) + windDirProb .north (d t) +
          windDirProb .west (d t) + windDirProb .south (d t) := by
      have he : (Finset.univ : Finset WindDir) = {.east, .north, .west, .south} := rfl
      rw [he]; simp [Finset.sum_insert, add_assoc]
    linarith

end WindFlowKernel

/-! ### Analytical Drift Bounds (`[0.01, 0.04]`, `0.05` Valid, `0.03` Counterexample) -/

section DriftBounds

private lemma hasSum_periodic_strip (x₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ < 2 * Real.pi) :
    HasSum (fun n : ℤ ↦ ∫ ω in Set.Ico (x₀ + 2 * (n : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n : ℝ) * Real.pi), windDensity ω)
      (∫ ω in (⋃ n : ℤ, Set.Ico (x₀ + 2 * (n : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n : ℝ) * Real.pi)), windDensity ω) := by
  refine hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) ?_
    integrable_windDensity.integrableOn
  intro n₁ n₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hn : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith [h₁.2, h₂.1]
  · have hn : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith [h₁.1, h₂.2]

private lemma integral_Ioi_mul_exp_neg_sq :
    ∫ ω in Set.Ioi (3 : ℝ), ω * Real.exp (-(ω ^ 2)) = (1 / 2 : ℝ) * Real.exp (-9) := by
  let F : ℝ → ℝ := fun ω ↦ -(1 / 2 : ℝ) * Real.exp (-(ω ^ 2))
  have hderiv : ∀ ω ∈ Set.Ici (3 : ℝ), HasDerivAt F (ω * Real.exp (-(ω ^ 2))) ω := fun ω _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * ω)) ω := by
      simpa using (hasDerivAt_pow 2 ω).fun_neg
    convert hd1.exp.const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hf_nonneg : ∀ ω ∈ Set.Ioi (3 : ℝ), 0 ≤ ω * Real.exp (-(ω ^ 2)) := fun ω hω ↦
    mul_nonneg (le_trans (by norm_num) (le_of_lt hω)) (Real.exp_pos _).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun ω : ℝ ↦ -(ω ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa [F] using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / 2 : ℝ))
  have hint : IntegrableOn (fun ω : ℝ ↦ ω * Real.exp (-(ω ^ 2))) (Set.Ioi 3) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nonneg hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  norm_num [F]

private lemma integral_Ici_three_windDensity_le :
    ∫ ω in Set.Ici (3 : ℝ), windDensity ω ≤ (0.00005 : ℝ) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hint2 : IntegrableOn (fun ω : ℝ ↦ (1 / (3 * Real.sqrt Real.pi)) * (ω * Real.exp (-(ω ^ 2))))
      (Set.Ioi 3) := by
    let F : ℝ → ℝ := fun ω ↦ -(1 / 2 : ℝ) * Real.exp (-(ω ^ 2))
    have hderiv : ∀ ω ∈ Set.Ici (3 : ℝ), HasDerivAt F (ω * Real.exp (-(ω ^ 2))) ω := fun ω _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-(2 * ω)) ω := by
        simpa using (hasDerivAt_pow 2 ω).fun_neg
      convert hd1.exp.const_mul (-(1 / 2 : ℝ)) using 1; ring
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hsq : Tendsto (fun ω : ℝ ↦ -(ω ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
      simpa [F] using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / 2 : ℝ))
    exact (integrableOn_Ioi_deriv_of_nonneg' hderiv (fun ω hω ↦
      mul_nonneg (le_trans (by norm_num) (le_of_lt hω)) (Real.exp_pos _).le) hlim).const_mul _
  have hmono : ∫ ω in Set.Ioi (3 : ℝ), windDensity ω ≤
      ∫ ω in Set.Ioi (3 : ℝ), (1 / (3 * Real.sqrt Real.pi)) * (ω * Real.exp (-(ω ^ 2))) := by
    refine setIntegral_mono_on integrable_windDensity.integrableOn hint2 measurableSet_Ioi
      fun ω hω ↦ ?_
    rw [windDensity_eq]
    have h3 : (1 : ℝ) ≤ ω / 3 := by have : (3 : ℝ) < ω := hω; linarith
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    calc (Real.sqrt Real.pi)⁻¹ * Real.exp (-(ω ^ 2))
        ≤ (Real.sqrt Real.pi)⁻¹ * ((ω / 3) * Real.exp (-(ω ^ 2))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le h3)
            (inv_nonneg.mpr hsqrt_pos.le)
      _ = (1 / (3 * Real.sqrt Real.pi)) * (ω * Real.exp (-(ω ^ 2))) := by ring
  rw [integral_const_mul, integral_Ioi_mul_exp_neg_sq] at hmono
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have he9 : Real.exp (-9) ≤ (1 / 7000 : ℝ) := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ (9 : ℕ) < (Real.exp 1) ^ (9 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by decide)
    have h9 : (Real.exp 1) ^ (9 : ℕ) = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have he9' : (7000 : ℝ) ≤ Real.exp 9 := by
      linarith [show (7000 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) by norm_num]
    rw [Real.exp_neg]
    exact le_trans ((inv_le_inv₀ (Real.exp_pos 9) (by norm_num)).mpr he9') (by norm_num)
  have ha : 1 / (3 * Real.sqrt Real.pi) ≤ 1 / (3 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hb : (1 / 2 : ℝ) * Real.exp (-9) ≤ (1 / 2 : ℝ) * (1 / 7000 : ℝ) :=
    mul_le_mul_of_nonneg_left he9 (by norm_num)
  have hm := mul_le_mul ha hb (by positivity) (by norm_num)
  linarith

private lemma integral_abs_ge_three_windDensity_le :
    ∫ ω in {ω : ℝ | (3 : ℝ) ≤ |ω|}, windDensity ω ≤ (0.0001 : ℝ) := by
  have hset : {ω : ℝ | (3 : ℝ) ≤ |ω|} = Set.Iic (-3 : ℝ) ∪ Set.Ici (3 : ℝ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun h ↦ (le_abs.mp h).elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ le_abs.mpr (h.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl)⟩
  rw [hset]
  have hdisj : Disjoint (Set.Iic (-3 : ℝ)) (Set.Ici (3 : ℝ)) := by
    rw [Set.disjoint_left]; intro ω h1 h2; linarith [show ω ≤ -3 from h1, show (3 : ℝ) ≤ ω from h2]
  rw [setIntegral_union hdisj measurableSet_Ici integrable_windDensity.integrableOn
    integrable_windDensity.integrableOn]
  have heven : ∫ ω in Set.Iic (-3 : ℝ), windDensity ω =
      ∫ ω in Set.Ici (3 : ℝ), windDensity ω := by
    have hmp : MeasurePreserving (fun ω : ℝ ↦ -ω) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun ω : ℝ ↦ -ω) ⁻¹' Set.Ici (3 : ℝ) = Set.Iic (-3 : ℝ) := by ext ω; simp
    have hcongr : ∫ ω in Set.Iic (-3 : ℝ), windDensity ω =
        ∫ ω in Set.Iic (-3 : ℝ), windDensity (-ω) :=
      setIntegral_congr_fun measurableSet_Iic fun ω _ ↦ by
        rw [windDensity_eq, windDensity_eq]; ring_nf
    rw [hcongr, ← hpre]
    exact hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      windDensity (Set.Ici (3 : ℝ))
  rw [heven]
  linarith [integral_Ici_three_windDensity_le]

/-- Shared tail bound for periodic strips missing one central index `n₀`, whenever every other
strip lies in `{|ω| ≥ 3}`. -/
private lemma tsum_Ico_ite_tail_le (lo hi : ℤ → ℝ) (n₀ : ℤ)
    (hdisj_step : ∀ n₁ n₂ : ℤ, n₁ < n₂ → hi n₁ ≤ lo n₂)
    (hsub_lo : ∀ n : ℤ, n < n₀ → hi n ≤ -3)
    (hsub_hi : ∀ n : ℤ, n₀ < n → 3 ≤ lo n) :
    (∑' n : ℤ, if n = n₀ then (0 : ℝ) else ∫ ω in Set.Ico (lo n) (hi n), windDensity ω) ≤
      (0.0001 : ℝ) := by
  let S : ℤ → Set ℝ := fun n ↦ if n = n₀ then ∅ else Set.Ico (lo n) (hi n)
  have hm : ∀ n, MeasurableSet (S n) := fun n ↦ by
    dsimp only [S]
    split_ifs
    · exact MeasurableSet.empty
    · exact measurableSet_Ico
  have hdisj : Pairwise (Disjoint on S) := by
    intro n₁ n₂ hne; dsimp only [Function.onFun, S]
    split_ifs with h1 h2
    · simp
    · simp
    · simp
    · rw [Set.disjoint_left]; intro ω ha hb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [ha.2, hb.1, hdisj_step n₁ n₂ hlt]
      · linarith [ha.1, hb.2, hdisj_step n₂ n₁ hgt]
  have hsS := hasSum_integral_iUnion hm hdisj integrable_windDensity.integrableOn
  have hcongr : (fun n : ℤ ↦ ∫ ω in S n, windDensity ω) =
      (fun n : ℤ ↦ if n = n₀ then (0 : ℝ) else ∫ ω in Set.Ico (lo n) (hi n), windDensity ω) := by
    ext n; dsimp only [S]; split_ifs <;> simp
  rw [← hcongr, hsS.tsum_eq]
  have hsub : (⋃ n : ℤ, S n) ⊆ {ω : ℝ | (3 : ℝ) ≤ |ω|} := by
    intro ω hω; rw [Set.mem_iUnion] at hω; rcases hω with ⟨n, hn⟩; dsimp only [S] at hn
    rw [Set.mem_ofPred_eq]
    split_ifs at hn with hne
    · exact False.elim hn
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact le_abs.mpr (Or.inr (by linarith [hn.2, hsub_lo n hlt]))
      · exact le_abs.mpr (Or.inl (le_trans (hsub_hi n hgt) hn.1))
  exact (setIntegral_mono_set integrable_windDensity.integrableOn
    (Eventually.of_forall windDensity_nonneg) (Eventually.of_forall hsub)).trans
    integral_abs_ge_three_windDensity_le

private lemma tsum_periodic_strip_le (x₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδmax : δ ≤ 4 * Real.pi / 180) :
    (∑' n : ℤ, ∫ ω in Set.Ico (x₀ + 2 * (n : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n : ℝ) * Real.pi), windDensity ω) ≤ (0.04 : ℝ) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hδ2pi : δ < 2 * Real.pi := lt_of_le_of_lt hδmax (by nlinarith [Real.pi_pos])
  have hs := (hasSum_periodic_strip x₀ hδ0 hδ2pi).summable
  let m : ℤ := ⌊(x₀ + Real.pi) / (2 * Real.pi)⌋
  let n₀ : ℤ := -m
  have hm1 : (m : ℝ) ≤ (x₀ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hm2 : (x₀ + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hy_lo : -Real.pi ≤ x₀ + 2 * (n₀ : ℝ) * Real.pi := by
    have h1 := (le_div_iff₀ h2pi_pos).mp hm1
    have hn : (n₀ : ℝ) = -(m : ℝ) := by simp [n₀]
    rw [hn]; linarith
  have hy_hi : x₀ + 2 * (n₀ : ℝ) * Real.pi < Real.pi := by
    have h2 := (div_lt_iff₀ h2pi_pos).mp hm2
    have hn : (n₀ : ℝ) = -(m : ℝ) := by simp [n₀]
    rw [hn]; linarith
  have hsplit : (∑' n : ℤ, ∫ ω in Set.Ico (x₀ + 2 * (n : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n : ℝ) * Real.pi), windDensity ω) =
      (∫ ω in Set.Ico (x₀ + 2 * (n₀ : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n₀ : ℝ) * Real.pi), windDensity ω) +
      ∑' n : ℤ, if n = n₀ then (0 : ℝ) else
        ∫ ω in Set.Ico (x₀ + 2 * (n : ℝ) * Real.pi - δ)
          (x₀ + 2 * (n : ℝ) * Real.pi), windDensity ω := by
    simpa [eq_comm] using hs.tsum_eq_add_tsum_ite n₀
  have hmain_term :
      (∫ ω in Set.Ico (x₀ + 2 * (n₀ : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n₀ : ℝ) * Real.pi), windDensity ω) ≤ (0.0396 : ℝ) := by
    have hle : x₀ + 2 * (n₀ : ℝ) * Real.pi - δ ≤ x₀ + 2 * (n₀ : ℝ) * Real.pi := by linarith
    have hconst : ∫ ω in Set.Ico (x₀ + 2 * (n₀ : ℝ) * Real.pi - δ)
        (x₀ + 2 * (n₀ : ℝ) * Real.pi), windDensity ω ≤
        ∫ ω in Set.Ico (x₀ + 2 * (n₀ : ℝ) * Real.pi - δ)
          (x₀ + 2 * (n₀ : ℝ) * Real.pi), (Real.sqrt Real.pi)⁻¹ := by
      refine setIntegral_mono_on integrable_windDensity.integrableOn
        (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun ω _ ↦ ?_
      rw [windDensity_eq]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ω)))
    rw [setIntegral_const, Real.volume_real_Ico_of_le hle, smul_eq_mul] at hconst
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrt_lt : Real.sqrt Real.pi < (1.78 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    have hbound : δ * (Real.sqrt Real.pi)⁻¹ ≤ (4 * Real.pi / 180) * (Real.sqrt Real.pi)⁻¹ :=
      mul_le_mul_of_nonneg_right hδmax (inv_nonneg.mpr hsqrt_pos.le)
    have hid : (4 * Real.pi / 180) * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi / 45 := by
      calc (4 * Real.pi / 180) * (Real.sqrt Real.pi)⁻¹
          = (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 180) * (Real.sqrt Real.pi)⁻¹ := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
        _ = Real.sqrt Real.pi / 45 := by field_simp [hsqrt_pos.ne']; ring
    linarith
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hδ_hi : δ ≤ (0.07 : ℝ) := by linarith
  have htail := tsum_Ico_ite_tail_le
    (fun n ↦ x₀ + 2 * (n : ℝ) * Real.pi - δ) (fun n ↦ x₀ + 2 * (n : ℝ) * Real.pi) n₀
    (fun n₁ n₂ hlt ↦ by
      have hn : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      nlinarith)
    (fun n hlt ↦ by
      have hn : (n : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      nlinarith)
    (fun n hgt ↦ by
      have hn : (n₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      nlinarith)
  linarith

private lemma windDirProb_sub_eq (o : WindDir) (d δ : ℝ) (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2) :
    windDirProb o (d - δ) - windDirProb o d =
      (∑' n : ℤ, ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d)
          (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d + δ), windDensity ω) -
        (∑' n : ℤ, ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d)
          (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d + δ), windDensity ω) := by
  let a : ℤ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d
  let b : ℤ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d
  have h2pi_pos : δ < 2 * Real.pi := lt_of_le_of_lt hδpi (by linarith [Real.pi_pos])
  have hs1 := (hasSum_windSector o (d - δ)).summable
  have hs2 := (hasSum_windSector o d).summable
  have hsa : Summable (fun n : ℤ ↦ ∫ ω in Set.Ico (a n) (a n + δ), windDensity ω) := by
    refine ((hasSum_periodic_strip (windAngle o - Real.pi / 4 - d + δ) hδ0 h2pi_pos).congr_fun
      fun n ↦ ?_).summable
    dsimp only [a]; congr 2; congr 1 <;> ring
  have hsb : Summable (fun n : ℤ ↦ ∫ ω in Set.Ico (b n) (b n + δ), windDensity ω) := by
    refine ((hasSum_periodic_strip (windAngle o + Real.pi / 4 - d + δ) hδ0 h2pi_pos).congr_fun
      fun n ↦ ?_).summable
    dsimp only [b]; congr 2; congr 1 <;> ring
  rw [windDirProb, windDirProb, ← hs1.tsum_sub hs2, ← hsb.tsum_sub hsa]
  refine tsum_congr fun n ↦ ?_
  have hab : a n ≤ b n := by dsimp only [a, b]; linarith [Real.pi_pos]
  have hab_eq : b n = a n + Real.pi / 2 := by dsimp only [a, b]; ring
  have hi_Ico : ∀ u v : ℝ, u ≤ v →
      (∫ ω in Set.Ico u v, windDensity ω) = ∫ ω in u..v, windDensity ω := fun u v huv ↦ by
    rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le huv]
  have hsect1 : windSector o (d - δ) n = Set.Ico (a n + δ) (b n + δ) := by
    dsimp only [windSector, a, b]; congr 1 <;> ring
  have hsect2 : windSector o d n = Set.Ico (a n) (b n) := rfl
  rw [hsect1, hsect2, hi_Ico (a n + δ) (b n + δ) (by linarith), hi_Ico (a n) (b n) hab,
    hi_Ico (b n) (b n + δ) (by linarith), hi_Ico (a n) (a n + δ) (by linarith)]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (integrable_windDensity.intervalIntegrable (a := a n) (b := a n + δ))
    (integrable_windDensity.intervalIntegrable (a := a n + δ) (b := b n + δ))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (integrable_windDensity.intervalIntegrable (a := a n) (b := b n))
    (integrable_windDensity.intervalIntegrable (a := b n) (b := b n + δ))
  linarith

/-- Analytical single-step probability shift bound for Section 6.4 (`main.tex:647`):
whenever `|d' - d| ≤ 4π / 180`, every movement direction probability changes by at most `0.04`. -/
theorem windDirProb_sub_abs_le (o : WindDir) {d d' : ℝ}
    (hd : |d' - d| ≤ 4 * Real.pi / 180) :
    |windDirProb o d' - windDirProb o d| ≤ (0.04 : ℝ) := by
  have hmain : ∀ d₀ δ : ℝ, 0 ≤ δ → δ ≤ 4 * Real.pi / 180 →
      |windDirProb o (d₀ - δ) - windDirProb o d₀| ≤ (0.04 : ℝ) := by
    intro d₀ δ hδ0 hδmax
    have hδpi : δ ≤ Real.pi / 2 := le_trans hδmax (by linarith [Real.pi_pos])
    rw [windDirProb_sub_eq o d₀ δ hδ0 hδpi]
    have hpos_b : 0 ≤ ∑' n : ℤ,
        ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀)
          (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀ + δ), windDensity ω :=
      tsum_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ico fun _ _ ↦ windDensity_nonneg _
    have hpos_a : 0 ≤ ∑' n : ℤ,
        ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀)
          (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀ + δ), windDensity ω :=
      tsum_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Ico fun _ _ ↦ windDensity_nonneg _
    have hle_b : (∑' n : ℤ,
        ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀)
          (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀ + δ), windDensity ω) ≤
        (0.04 : ℝ) := by
      have h := tsum_periodic_strip_le (windAngle o + Real.pi / 4 - d₀ + δ) hδ0 hδmax
      refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) h
      congr 2; congr 1 <;> ring
    have hle_a : (∑' n : ℤ,
        ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀)
          (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀ + δ), windDensity ω) ≤
        (0.04 : ℝ) := by
      have h := tsum_periodic_strip_le (windAngle o - Real.pi / 4 - d₀ + δ) hδ0 hδmax
      refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) h
      congr 2; congr 1 <;> ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total d' d with hle | hle
  · have hδ0 : 0 ≤ d - d' := sub_nonneg.mpr hle
    have hδm : d - d' ≤ 4 * Real.pi / 180 := by
      rw [abs_sub_comm] at hd; rwa [abs_of_nonneg hδ0] at hd
    simpa [sub_sub_cancel] using hmain d (d - d') hδ0 hδm
  · have hδ0 : 0 ≤ d' - d := sub_nonneg.mpr hle
    have hδm : d' - d ≤ 4 * Real.pi / 180 := by rwa [abs_of_nonneg hδ0] at hd
    simpa [sub_sub_cancel, abs_sub_comm] using hmain d' (d' - d) hδ0 hδm

/-- Section 6.4 drift bounds: whenever `|d(t + 1) - d(t)| ≤ 4π / 180` for all `t` (in particular
for `d(t + 1) = d(t) - 3π / 180 + X(t)` with `|X(t)| ≤ π / 180`), `windFlowKernel n d` satisfies
both the tight drift bound `ε = 0.04` and the paper's safe bound `ε = 0.05`. -/
theorem satisfiesDriftBound_windFlowKernel (n : ℕ) {d : ℕ → ℝ}
    (hd : ∀ t, |d (t + 1) - d t| ≤ 4 * Real.pi / 180) :
    SatisfiesDriftBound (windFlowKernel n d) (fun _ ↦ (0.04 : ℝ)) ∧
      SatisfiesDriftBound (windFlowKernel n d) (fun _ ↦ (0.05 : ℝ)) := by
  have h004 : SatisfiesDriftBound (windFlowKernel n d) (fun _ ↦ (0.04 : ℝ)) := by
    refine satisfiesDriftBound_iff.mpr fun s _ s' t ↦ ?_
    dsimp only [windFlowKernel]
    split_ifs
    · exact windDirProb_sub_abs_le .east (hd t)
    · exact windDirProb_sub_abs_le .north (hd t)
    · exact windDirProb_sub_abs_le .west (hd t)
    · exact windDirProb_sub_abs_le .south (hd t)
    · norm_num
  exact ⟨h004, satisfiesDriftBound_iff.mpr fun s a s' t ↦
    (satisfiesDriftBound_iff.mp h004 s a s' t).trans (by norm_num)⟩

private lemma exp_neg_lt_of_gt {x c : ℝ} (hc0 : 0 < c) (h : c⁻¹ < Real.exp x) :
    Real.exp (-x) < c := by
  rw [Real.exp_neg]
  simpa using inv_lt_inv₀ (Real.exp_pos x) (inv_pos.mpr hc0) |>.mpr h

private lemma exp_neg_ge_of_pow_lt {x B : ℝ} (k : ℕ) (_hk : k ≠ 0) (hB : 0 < B)
    (h : Real.exp ((k : ℝ) * x) < B ^ k) : B⁻¹ ≤ Real.exp (-x) := by
  have hx : Real.exp x < B := by
    by_contra hle; push Not at hle
    have h1 : B ^ k ≤ (Real.exp x) ^ k := pow_le_pow_left₀ hB.le hle k
    have h2 : (Real.exp x) ^ k = Real.exp ((k : ℝ) * x) := by rw [← Real.exp_nat_mul]
    linarith
  rw [Real.exp_neg]
  exact (inv_le_inv₀ hB (Real.exp_pos x)).mpr hx.le

/-- Explicit Section 6.4 counterexample showing `ε = 0.03` is strictly smaller than the true
single-step transition drift: at `d₀ = π / 4`, a `4°` shift `d₁ = π / 4 - 4π / 180` changes the
eastward probability by more than `0.03`. -/
theorem exists_windFlow_drift_gt_003 :
    (0.03 : ℝ) < |windDirProb .east (Real.pi / 4 - 4 * Real.pi / 180) -
      windDirProb .east (Real.pi / 4)| := by
  let δ : ℝ := 4 * Real.pi / 180
  have hδ0 : 0 ≤ δ := by positivity
  have hδpi : δ ≤ Real.pi / 2 := by dsimp only [δ]; linarith [Real.pi_pos]
  have hδ_hi : δ ≤ (0.07 : ℝ) := by dsimp only [δ]; linarith [Real.pi_lt_d2]
  have hdiff := windDirProb_sub_eq .east (Real.pi / 4) δ hδ0 hδpi
  have h2pi_pos : δ < 2 * Real.pi := lt_of_le_of_lt hδpi (by linarith [Real.pi_pos])
  have hsb : Summable (fun n : ℤ ↦
      ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi) (2 * (n : ℝ) * Real.pi + δ), windDensity ω) := by
    refine ((hasSum_periodic_strip δ hδ0 h2pi_pos).congr_fun fun n ↦ ?_).summable
    congr 2; congr 1 <;> ring
  have hsa : Summable (fun n : ℤ ↦
      ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi - Real.pi / 2)
        (2 * (n : ℝ) * Real.pi - Real.pi / 2 + δ), windDensity ω) := by
    refine ((hasSum_periodic_strip (-Real.pi / 2 + δ) hδ0 h2pi_pos).congr_fun fun n ↦ ?_).summable
    congr 2; congr 1 <;> ring
  have hb_simp : (∑' n : ℤ,
      ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle .east + Real.pi / 4 - Real.pi / 4)
        (2 * (n : ℝ) * Real.pi + windAngle .east + Real.pi / 4 - Real.pi / 4 + δ),
        windDensity ω) =
      ∑' n : ℤ,
        ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi) (2 * (n : ℝ) * Real.pi + δ), windDensity ω :=
    tsum_congr fun n ↦ by simp [windAngle]
  have ha_simp : (∑' n : ℤ,
      ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle .east - Real.pi / 4 - Real.pi / 4)
        (2 * (n : ℝ) * Real.pi + windAngle .east - Real.pi / 4 - Real.pi / 4 + δ),
        windDensity ω) =
      ∑' n : ℤ,
        ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi - Real.pi / 2)
          (2 * (n : ℝ) * Real.pi - Real.pi / 2 + δ), windDensity ω :=
    tsum_congr fun n ↦ by simp only [windAngle]; congr 2; congr 1 <;> ring
  rw [hb_simp, ha_simp] at hdiff
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hdel_sqrt : δ * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi / 45 := by
    calc δ * (Real.sqrt Real.pi)⁻¹
        = (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 180) * (Real.sqrt Real.pi)⁻¹ := by
          dsimp only [δ]; rw [Real.mul_self_sqrt Real.pi_pos.le]
      _ = Real.sqrt Real.pi / 45 := by field_simp [hsqrt_pos.ne']; ring
  have hb_lb : (0.039 : ℝ) ≤ ∑' n : ℤ,
      ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi) (2 * (n : ℝ) * Real.pi + δ), windDensity ω := by
    have hge0 := hsb.le_tsum 0 fun _ _ ↦ setIntegral_nonneg measurableSet_Ico fun _ _ ↦
      windDensity_nonneg _
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add] at hge0
    have hlb : ∫ ω in Set.Ico 0 δ, ((Real.sqrt Real.pi)⁻¹ * (1 - δ ^ 2)) ≤
        ∫ ω in Set.Ico 0 δ, windDensity ω := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
        integrable_windDensity.integrableOn measurableSet_Ico fun ω hω ↦ ?_
      rw [windDensity_eq]
      have hsq : -(δ ^ 2) ≤ -(ω ^ 2) := by
        have h0 : 0 ≤ ω := hω.1; have h1 : ω ≤ δ := le_of_lt hω.2; nlinarith
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-(δ ^ 2)), Real.exp_le_exp.mpr hsq])
        (inv_nonneg.mpr hsqrt_pos.le)
    rw [setIntegral_const, Real.volume_real_Ico_of_le hδ0, smul_eq_mul] at hlb
    have hsqrt_gt : (1.772 : ℝ) < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d2]
    have h1 : (0.9951 : ℝ) ≤ 1 - δ ^ 2 := by nlinarith
    have hval : (0.039 : ℝ) ≤ (δ * (Real.sqrt Real.pi)⁻¹) * (1 - δ ^ 2) := by
      rw [hdel_sqrt]
      calc (0.039 : ℝ) ≤ ((1.772 : ℝ) / 45) * (0.9951 : ℝ) := by norm_num
        _ ≤ (Real.sqrt Real.pi / 45) * (1 - δ ^ 2) :=
          mul_le_mul (by linarith) h1 (by norm_num) (by positivity)
    linarith [show (δ * (Real.sqrt Real.pi)⁻¹) * (1 - δ ^ 2) =
        δ * ((Real.sqrt Real.pi)⁻¹ * (1 - δ ^ 2)) by ring]
  have ha_ub : (∑' n : ℤ,
      ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi - Real.pi / 2)
        (2 * (n : ℝ) * Real.pi - Real.pi / 2 + δ), windDensity ω) ≤ (0.0056 : ℝ) := by
    have hsplit : (∑' n : ℤ, ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi - Real.pi / 2)
          (2 * (n : ℝ) * Real.pi - Real.pi / 2 + δ), windDensity ω) =
        (∫ ω in Set.Ico (-Real.pi / 2) (-Real.pi / 2 + δ), windDensity ω) +
        ∑' n : ℤ, if n = 0 then (0 : ℝ) else
          ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi - Real.pi / 2)
            (2 * (n : ℝ) * Real.pi - Real.pi / 2 + δ), windDensity ω := by
      have h := hsa.tsum_eq_add_tsum_ite 0
      simp only [Int.cast_zero, mul_zero, zero_mul, zero_sub] at h
      rwa [show -(Real.pi / 2) = -Real.pi / 2 by ring] at h
    have hexp2 : Real.exp (-2) < (0.136 : ℝ) := exp_neg_lt_of_gt (by norm_num) (by
      have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.718 : ℝ) ^ (2 : ℕ) < (Real.exp 1) ^ (2 : ℕ) :=
        pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢; linarith)
    have h0 : ∫ ω in Set.Ico (-Real.pi / 2) (-Real.pi / 2 + δ), windDensity ω ≤ (0.0055 : ℝ) := by
      have hconst : ∫ ω in Set.Ico (-Real.pi / 2) (-Real.pi / 2 + δ), windDensity ω ≤
          ∫ ω in Set.Ico (-Real.pi / 2) (-Real.pi / 2 + δ),
            ((Real.sqrt Real.pi)⁻¹ * (0.136 : ℝ)) := by
        refine setIntegral_mono_on integrable_windDensity.integrableOn
          (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun ω hω ↦ ?_
        rw [windDensity_eq]
        have hω_hi : ω ≤ -(1.5 : ℝ) := by have := Real.pi_gt_d2; linarith [hω.2]
        have hsq : -(ω ^ 2) ≤ -(2 : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hsq).trans hexp2.le)
          (inv_nonneg.mpr hsqrt_pos.le)
      rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul] at hconst
      have hsqrt_lt : Real.sqrt Real.pi < (1.78 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
      have hbound : δ * ((Real.sqrt Real.pi)⁻¹ * (0.136 : ℝ)) ≤ (0.0055 : ℝ) := by
        rw [show (-Real.pi / 2 + δ - -Real.pi / 2) = δ by ring] at hconst
        rw [← mul_assoc, hdel_sqrt]
        have h178 : Real.sqrt Real.pi / 45 ≤ (1.78 : ℝ) / 45 := by linarith
        linarith [mul_le_mul_of_nonneg_right h178 (by norm_num : (0 : ℝ) ≤ 0.136)]
      linarith [show (-Real.pi / 2 + δ - -Real.pi / 2) = δ by ring]
    have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have htail := tsum_Ico_ite_tail_le
      (fun n ↦ 2 * (n : ℝ) * Real.pi - Real.pi / 2)
      (fun n ↦ 2 * (n : ℝ) * Real.pi - Real.pi / 2 + δ) 0
      (fun n₁ n₂ hlt ↦ by
        have hn : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        nlinarith)
      (fun n hlt ↦ by
        have hn : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith)
      (fun n hgt ↦ by
        have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        nlinarith)
    linarith
  exact lt_of_lt_of_le (by linarith : (0.03 : ℝ) <
    windDirProb .east (Real.pi / 4 - δ) - windDirProb .east (Real.pi / 4)) (le_abs_self _)

/-- Consequently, `windFlowKernel n (fun t ↦ π / 4 - t · 4π / 180)` violates the under-estimated
drift bound `ε = 0.03` for every grid size `n : ℕ`. -/
theorem not_satisfiesDriftBound_windFlowKernel_003 (n : ℕ) :
    ¬ SatisfiesDriftBound (windFlowKernel n (fun t ↦ Real.pi / 4 - (t : ℝ) * (4 * Real.pi / 180)))
      (fun _ ↦ (0.03 : ℝ)) := by
  intro h
  have h0 := satisfiesDriftBound_iff.mp h (0, 0) () (windFlowStep n (0, 0) .east) 0
  simp only [windFlowKernel, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, zero_add,
    Nat.cast_one, one_mul] at h0
  linarith [exists_windFlow_drift_gt_003]

private lemma exp_neg_2_lt : Real.exp (-2) < (0.136 : ℝ) := by
  refine exp_neg_lt_of_gt (by norm_num) ?_
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he1 (by norm_num) (by decide : 2 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma exp_neg_35_lt : Real.exp (-3.5) < (0.031 : ℝ) := by
  refine exp_neg_lt_of_gt (by norm_num) ?_
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 := pow_le_pow_left₀ (by norm_num) he1.le 3
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  have h05 := Real.sum_le_exp_of_nonneg (x := (0.5 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h05
  norm_num at h05
  have hadd : Real.exp (3.5 : ℝ) = Real.exp 3 * Real.exp (0.5 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hadd]
  have hm := mul_le_mul h3 h05 (by norm_num) (Real.exp_pos 3).le
  linarith [show (0.031 : ℝ)⁻¹ < (2.718 : ℝ) ^ (3 : ℕ) * (1.625 : ℝ) by norm_num]

private lemma exp_neg_4_lt : Real.exp (-4) < (0.0184 : ℝ) := by
  refine exp_neg_lt_of_gt (by norm_num) ?_
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he1 (by norm_num) (by decide : 4 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma exp_neg_49_lt : Real.exp (-4.9) < (0.0076 : ℝ) := by
  refine exp_neg_lt_of_gt (by norm_num) ?_
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h5 := pow_le_pow_left₀ (by norm_num) he1.le 5
  rw [← Real.exp_nat_mul] at h5
  norm_num at h5
  have h01 := Real.exp_bound_div_one_sub_of_interval (x := (0.1 : ℝ))
    (by norm_num) (by norm_num)
  have hdiv : Real.exp (4.9 : ℝ) = Real.exp 5 / Real.exp (0.1 : ℝ) := by
    rw [← Real.exp_sub]; norm_num
  rw [hdiv, lt_div_iff₀ (Real.exp_pos _)]
  have hm := mul_le_mul_of_nonneg_left h01 (by norm_num : (0 : ℝ) ≤ (0.0076 : ℝ)⁻¹)
  linarith [show (0.0076 : ℝ)⁻¹ * (1 / (1 - (0.1 : ℝ))) < (2.718 : ℝ) ^ (5 : ℕ) by norm_num]

private lemma exp_neg_053_ge : (0.587 : ℝ) ≤ Real.exp (-0.53) := by
  rw [← inv_inv (0.587 : ℝ)]
  refine exp_neg_ge_of_pow_lt 2 (by decide) (by norm_num) ?_
  have he1 : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h06 : Real.exp (0.06 : ℝ) ≤ 1 / (1 - (0.06 : ℝ)) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have hadd : Real.exp ((2 : ℝ) * 0.53) = Real.exp 1 * Real.exp (0.06 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  push_cast
  rw [hadd]
  have hm := mul_le_mul he1.le h06 (Real.exp_pos _).le (by norm_num)
  linarith [show (2.7183 : ℝ) * (1 / (1 - (0.06 : ℝ))) < (0.587 : ℝ)⁻¹ ^ 2 by norm_num]

private lemma exp_neg_062_ge : (0.537 : ℝ) ≤ Real.exp (-0.62) := by
  rw [← inv_inv (0.537 : ℝ)]
  refine exp_neg_ge_of_pow_lt 3 (by decide) (by norm_num) ?_
  have he1 : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  have h014 := Real.sum_le_exp_of_nonneg (x := (0.14 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h014
  norm_num at h014
  have hdiv : Real.exp ((3 : ℝ) * 0.62) = Real.exp 2 / Real.exp (0.14 : ℝ) := by
    rw [← Real.exp_sub]; norm_num
  push_cast
  rw [hdiv, div_lt_iff₀ (Real.exp_pos _)]
  have hm := mul_le_mul_of_nonneg_left h014 (by norm_num : (0 : ℝ) ≤ (0.537 : ℝ)⁻¹ ^ 3)
  linarith [show (2.7183 : ℝ) ^ (2 : ℕ) < (0.537 : ℝ)⁻¹ ^ 3 * (1.1498 : ℝ) by norm_num]

private lemma exp_neg_068_ge : (0.506 : ℝ) ≤ Real.exp (-0.68) := by
  rw [← inv_inv (0.506 : ℝ)]
  refine exp_neg_ge_of_pow_lt 3 (by decide) (by norm_num) ?_
  have he1 : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  have h04 := Real.exp_bound_div_one_sub_of_interval (x := (0.04 : ℝ))
    (by norm_num) (by norm_num)
  have hadd : Real.exp ((3 : ℝ) * 0.68) = Real.exp 2 * Real.exp (0.04 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  push_cast
  rw [hadd]
  have hm := mul_le_mul h2 h04 (Real.exp_pos _).le (by norm_num)
  linarith [show (2.7183 : ℝ) ^ (2 : ℕ) * (1 / (1 - (0.04 : ℝ))) <
    (0.506 : ℝ)⁻¹ ^ 3 by norm_num]

private lemma single_pair_margin_ge {u δ : ℝ} (hu0 : 0 ≤ u) (hu_hi : u ≤ Real.pi / 4)
    (hδlo : 2 * Real.pi / 180 ≤ δ) (hδhi : δ ≤ 4 * Real.pi / 180) :
    (0.0101 : ℝ) ≤
      (∫ ω in Set.Ico (u - δ / 2) (u + δ / 2), windDensity ω) -
        (∫ ω in Set.Ico (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2), windDensity ω) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_gt : (1.772 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hδ_hi_num : δ ≤ (0.07 : ℝ) := by linarith
  have hdel_sqrt : (0.01968 : ℝ) ≤ δ * (Real.sqrt Real.pi)⁻¹ := by
    have h1 : (2 * Real.pi / 180) * (Real.sqrt Real.pi)⁻¹ ≤ δ * (Real.sqrt Real.pi)⁻¹ :=
      mul_le_mul_of_nonneg_right hδlo (inv_nonneg.mpr hsqrt_pos.le)
    have h2 : (2 * Real.pi / 180) * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi / 90 := by
      calc (2 * Real.pi / 180) * (Real.sqrt Real.pi)⁻¹
          = (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 180) * (Real.sqrt Real.pi)⁻¹ := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
        _ = Real.sqrt Real.pi / 90 := by field_simp [hsqrt_pos.ne']; ring
    linarith
  have hgain_mono : ∀ (a b c : ℝ), a ≤ b → (∀ ω ∈ Set.Ico a b, c ≤ Real.exp (-(ω ^ 2))) →
      (b - a) * ((Real.sqrt Real.pi)⁻¹ * c) ≤ ∫ ω in Set.Ico a b, windDensity ω := by
    intro a b c hab hc
    have h := setIntegral_mono_on
      (integrableOn_const (C := (Real.sqrt Real.pi)⁻¹ * c) (hs := measure_Ico_lt_top.ne))
      integrable_windDensity.integrableOn measurableSet_Ico fun ω hω ↦ by
        rw [windDensity_eq]; exact mul_le_mul_of_nonneg_left (hc ω hω) (inv_nonneg.mpr hsqrt_pos.le)
    rw [setIntegral_const, Real.volume_real_Ico_of_le hab, smul_eq_mul] at h
    exact h
  have hloss_mono : ∀ (a b c : ℝ), a ≤ b → (∀ ω ∈ Set.Ico a b, Real.exp (-(ω ^ 2)) ≤ c) →
      ∫ ω in Set.Ico a b, windDensity ω ≤ (b - a) * ((Real.sqrt Real.pi)⁻¹ * c) := by
    intro a b c hab hc
    have h := setIntegral_mono_on integrable_windDensity.integrableOn
      (integrableOn_const (C := (Real.sqrt Real.pi)⁻¹ * c) (hs := measure_Ico_lt_top.ne))
      measurableSet_Ico fun ω hω ↦ by
        rw [windDensity_eq]; exact mul_le_mul_of_nonneg_left (hc ω hω) (inv_nonneg.mpr hsqrt_pos.le)
    rw [setIntegral_const, Real.volume_real_Ico_of_le hab, smul_eq_mul] at h
    exact h
  have hgain_split :
      (∫ ω in Set.Ico (u - δ / 2) u, windDensity ω) +
        (∫ ω in Set.Ico u (u + δ / 2), windDensity ω) =
        ∫ ω in Set.Ico (u - δ / 2) (u + δ / 2), windDensity ω := by
    have hi : ∀ x y : ℝ, x ≤ y →
        (∫ ω in Set.Ico x y, windDensity ω) = ∫ ω in x..y, windDensity ω := fun x y hxy ↦ by
      rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hxy]
    rw [hi _ _ (by linarith), hi _ _ (by linarith), hi _ _ (by linarith)]
    exact intervalIntegral.integral_add_adjacent_intervals
      integrable_windDensity.intervalIntegrable integrable_windDensity.intervalIntegrable
  rcases le_total u (Real.pi / 8) with hu1 | hu1
  · have hg : (0.81 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) ≤
        ∫ ω in Set.Ico (u - δ / 2) (u + δ / 2), windDensity ω := by
      have h := hgain_mono (u - δ / 2) (u + δ / 2) (0.81 : ℝ) (by linarith) fun ω hω ↦ ?_
      · exact (by ring : (0.81 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) =
          (u + δ / 2 - (u - δ / 2)) * ((Real.sqrt Real.pi)⁻¹ * 0.81)).trans_le h
      · have hsq0 : ω ^ 2 ≤ (0.43 : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [hω.1]) (by linarith [hω.2])
        linarith [Real.add_one_le_exp (-(0.19 : ℝ)),
          Real.exp_le_exp.mpr (by linarith : -(0.19 : ℝ) ≤ -(ω ^ 2))]
    have hl : ∫ ω in Set.Ico (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2), windDensity ω ≤
        (0.136 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) := by
      have h := hloss_mono (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2) (0.136 : ℝ)
        (by linarith) fun ω hω ↦ (Real.exp_le_exp.mpr (by
          have hω_lo : (1.53 : ℝ) ≤ ω := by linarith [hω.1]
          nlinarith)).trans exp_neg_2_lt.le
      exact h.trans_eq (by ring)
    nlinarith only [hg, hl, hdel_sqrt]
  · rcases le_total u (3 * Real.pi / 16) with hu2 | hu2
    · have hg : (0.587 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) ≤
          ∫ ω in Set.Ico (u - δ / 2) (u + δ / 2), windDensity ω := by
        have h := hgain_mono (u - δ / 2) (u + δ / 2) (0.587 : ℝ) (by linarith) fun ω hω ↦
          exp_neg_053_ge.trans (Real.exp_le_exp.mpr (by
            have h0 : (0 : ℝ) ≤ ω := by linarith [hω.1]
            have h1 : ω ≤ (0.63 : ℝ) := by linarith [hω.2]
            nlinarith))
        exact (by ring : (0.587 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) =
          (u + δ / 2 - (u - δ / 2)) * ((Real.sqrt Real.pi)⁻¹ * 0.587)).trans_le h
      have hl : ∫ ω in Set.Ico (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2),
          windDensity ω ≤ (0.031 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) := by
        have h := hloss_mono (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2) (0.031 : ℝ)
          (by linarith) fun ω hω ↦ (Real.exp_le_exp.mpr (by
            have hlo : (1.92 : ℝ) ≤ ω := by linarith [hω.1]
            have hsq : (1.92 : ℝ) ^ 2 ≤ ω ^ 2 := by nlinarith
            linarith)).trans exp_neg_35_lt.le
        exact h.trans_eq (by ring)
      nlinarith only [hg, hl, hdel_sqrt]
    · rcases le_total u (7 * Real.pi / 32) with hu3 | hu3
      · have hg : (0.587 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) ≤
            ∫ ω in Set.Ico (u - δ / 2) (u + δ / 2), windDensity ω := by
          have h := hgain_mono (u - δ / 2) (u + δ / 2) (0.587 : ℝ) (by linarith) fun ω hω ↦
            exp_neg_053_ge.trans (Real.exp_le_exp.mpr (by
              have h0 : (0 : ℝ) ≤ ω := by linarith [hω.1]
              have h1 : ω ≤ (0.725 : ℝ) := by linarith [hω.2]
              nlinarith))
          exact (by ring : (0.587 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) =
            (u + δ / 2 - (u - δ / 2)) * ((Real.sqrt Real.pi)⁻¹ * 0.587)).trans_le h
        have hl : ∫ ω in Set.Ico (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2),
            windDensity ω ≤ (0.0184 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) := by
          have h := hloss_mono (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2) (0.0184 : ℝ)
            (by linarith) fun ω hω ↦ (Real.exp_le_exp.mpr (by
              have hlo : (2.12 : ℝ) ≤ ω := by linarith [hω.1]
              have hsq : (2.12 : ℝ) ^ 2 ≤ ω ^ 2 := by nlinarith
              linarith)).trans exp_neg_4_lt.le
          exact h.trans_eq (by ring)
        nlinarith only [hg, hl, hdel_sqrt]
      · have hg1 : (0.537 : ℝ) * ((δ / 2) * (Real.sqrt Real.pi)⁻¹) ≤
            ∫ ω in Set.Ico (u - δ / 2) u, windDensity ω := by
          have h := hgain_mono (u - δ / 2) u (0.537 : ℝ) (by linarith) fun ω hω ↦
            exp_neg_062_ge.trans (Real.exp_le_exp.mpr (by
              have h0 : (0 : ℝ) ≤ ω := by linarith [hω.1]
              have h1 : ω ≤ (0.7854 : ℝ) := by linarith [hω.2]
              nlinarith))
          exact (by ring : (0.537 : ℝ) * ((δ / 2) * (Real.sqrt Real.pi)⁻¹) =
            (u - (u - δ / 2)) * ((Real.sqrt Real.pi)⁻¹ * 0.537)).trans_le h
        have hg2 : (0.506 : ℝ) * ((δ / 2) * (Real.sqrt Real.pi)⁻¹) ≤
            ∫ ω in Set.Ico u (u + δ / 2), windDensity ω := by
          have h := hgain_mono u (u + δ / 2) (0.506 : ℝ) (by linarith) fun ω hω ↦
            exp_neg_068_ge.trans (Real.exp_le_exp.mpr (by
              have h0 : (0 : ℝ) ≤ ω := le_trans hu0 hω.1
              have h1 : ω ≤ (0.821 : ℝ) := by linarith [hω.2]
              nlinarith))
          exact (by ring : (0.506 : ℝ) * ((δ / 2) * (Real.sqrt Real.pi)⁻¹) =
            (u + δ / 2 - u) * ((Real.sqrt Real.pi)⁻¹ * 0.506)).trans_le h
        have hl : ∫ ω in Set.Ico (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2),
            windDensity ω ≤ (0.0076 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) := by
          have h := hloss_mono (u + Real.pi / 2 - δ / 2) (u + Real.pi / 2 + δ / 2) (0.0076 : ℝ)
            (by linarith) fun ω hω ↦ (Real.exp_le_exp.mpr (by
              have hlo : (2.22 : ℝ) ≤ ω := by linarith [hω.1]
              have hsq : (2.22 : ℝ) ^ 2 ≤ ω ^ 2 := by nlinarith
              linarith)).trans exp_neg_49_lt.le
          exact h.trans_eq (by ring)
        have hsum_g : (0.5215 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) ≤
            ∫ ω in Set.Ico (u - δ / 2) (u + δ / 2), windDensity ω := by
          have hring : (0.5215 : ℝ) * (δ * (Real.sqrt Real.pi)⁻¹) =
              0.537 * ((δ / 2) * (Real.sqrt Real.pi)⁻¹) +
                0.506 * ((δ / 2) * (Real.sqrt Real.pi)⁻¹) := by ring
          rw [hring, ← hgain_split]
          exact add_le_add hg1 hg2
        nlinarith only [hsum_g, hl, hdel_sqrt]

private lemma setIntegral_Ico_neg_eq (a b : ℝ) :
    ∫ ω in Set.Ico a b, windDensity ω = ∫ ω in Set.Ico (-b) (-a), windDensity ω := by
  have hmp : MeasurePreserving (fun ω : ℝ ↦ -ω) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun ω : ℝ ↦ -ω) ⁻¹' Set.Ioc (-b) (-a) = Set.Ico a b := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hcongr : ∫ ω in Set.Ico a b, windDensity ω =
      ∫ ω in Set.Ico a b, windDensity (-ω) :=
    setIntegral_congr_fun measurableSet_Ico fun ω _ ↦ by
      rw [windDensity_eq, windDensity_eq]; ring_nf
  rw [hcongr, ← hpre, hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    windDensity (Set.Ioc (-b) (-a)), ← integral_Ico_eq_integral_Ioc]

private lemma shifted_strip_summable (x₀ : ℝ) (n₀ : ℤ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (h2pi : δ < 2 * Real.pi) :
    Summable fun n : ℤ ↦
      ∫ ω in Set.Ico (x₀ + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
        (x₀ + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2), windDensity ω := by
  refine ((hasSum_periodic_strip (x₀ - 2 * (n₀ : ℝ) * Real.pi + δ / 2) hδ0 h2pi).congr_fun
    fun n ↦ ?_).summable
  congr 2; congr 1 <;> push_cast <;> ring

private lemma shifted_tail_bound (x₀ : ℝ) (hx : |x₀| ≤ 3 * Real.pi / 4) (n₀ : ℤ) {δ : ℝ}
    (hδmax : δ ≤ 4 * Real.pi / 180) :
    (∑' n : ℤ, if n = n₀ then (0 : ℝ) else
      ∫ ω in Set.Ico (x₀ + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
        (x₀ + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2), windDensity ω) ≤ (0.0001 : ℝ) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hδ_hi : δ ≤ (0.07 : ℝ) := by linarith
  have hx_abs := abs_le.mp hx
  exact tsum_Ico_ite_tail_le
    (fun n ↦ x₀ + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
    (fun n ↦ x₀ + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2) n₀
    (fun n₁ n₂ hlt ↦ by
      have hn : ((n₁ - n₀ : ℤ) : ℝ) + 1 ≤ ((n₂ - n₀ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : n₁ - n₀ + 1 ≤ n₂ - n₀)
      nlinarith)
    (fun n hlt ↦ by
      have hn : ((n - n₀ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : n - n₀ ≤ -1)
      nlinarith)
    (fun n hgt ↦ by
      have hn : (1 : ℝ) ≤ ((n - n₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - n₀)
      nlinarith)

/-- Lower drift bound (`main.tex:647`): for any step with `2π / 180 ≤ |d' - d| ≤ 4π / 180`
(i.e. `d(t + 1) = d(t) - 3π / 180 + X(t)` with `|X(t)| ≤ π / 180`), at least one movement
direction probability changes by at least `0.01`. -/
theorem exists_windDir_sub_ge_001 {d d' : ℝ}
    (hlo : 2 * Real.pi / 180 ≤ |d' - d|) (hhi : |d' - d| ≤ 4 * Real.pi / 180) :
    ∃ o : WindDir, (0.01 : ℝ) ≤ |windDirProb o d' - windDirProb o d| := by
  have hmain : ∀ d₀ δ : ℝ, 2 * Real.pi / 180 ≤ δ → δ ≤ 4 * Real.pi / 180 →
      ∃ o : WindDir, (0.01 : ℝ) ≤ |windDirProb o (d₀ - δ) - windDirProb o d₀| := by
    intro d₀ δ hδlo hδhi
    have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
    have hδpi : δ ≤ Real.pi / 2 := le_trans hδhi (by linarith [Real.pi_pos])
    have h2pi_pos : δ < 2 * Real.pi := lt_of_le_of_lt hδpi (by linarith [Real.pi_pos])
    have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
    let k : ℤ := ⌊(d₀ - δ / 2) / (Real.pi / 2)⌋
    have hk1' : (k : ℝ) * (Real.pi / 2) ≤ d₀ - δ / 2 := (le_div_iff₀ hpi2).mp (Int.floor_le _)
    have hk2' : d₀ - δ / 2 < ((k : ℝ) + 1) * (Real.pi / 2) :=
      (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one _)
    let c : ℝ := (k : ℝ) * (Real.pi / 2) + Real.pi / 4 - (d₀ - δ / 2)
    have hc_lo : -Real.pi / 4 < c := by dsimp only [c]; linarith
    have hc_hi : c ≤ Real.pi / 4 := by dsimp only [c]; linarith
    have hang_of : ∀ m : ℤ,
        2 * ((windProdEquivInt.symm m).2 : ℝ) * Real.pi +
          windAngle (windProdEquivInt.symm m).1 = (m : ℝ) * (Real.pi / 2) := fun m ↦ by
      have h : (windProdEquivInt (windProdEquivInt.symm m) : ℝ) * (Real.pi / 2) =
          2 * ((windProdEquivInt.symm m).2 : ℝ) * Real.pi +
            windAngle (windProdEquivInt.symm m).1 := by
        simp only [windProdEquivInt, Equiv.coe_fn_mk, windAngle_eq]
        push_cast; ring
      rw [← h, windProdEquivInt.apply_symm_apply m]
    rcases le_or_gt 0 c with hc0 | hc0
    · let p := windProdEquivInt.symm (k + 1)
      let o := p.1; let n₀ := p.2
      have hang : 2 * (n₀ : ℝ) * Real.pi + windAngle o = ((k : ℝ) + 1) * (Real.pi / 2) := by
        simpa [o, n₀] using hang_of (k + 1)
      refine ⟨o, ?_⟩
      have hdiff := windDirProb_sub_eq o d₀ δ hδ_pos.le hδpi
      have hgA_summ := shifted_strip_summable c n₀ hδ_pos.le h2pi_pos
      have hgB_summ := shifted_strip_summable (c + Real.pi / 2) n₀ hδ_pos.le h2pi_pos
      have hA_eq : (∑' n : ℤ,
          ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀)
            (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀ + δ), windDensity ω) =
          ∑' n : ℤ, ∫ ω in Set.Ico (c + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
            (c + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2), windDensity ω :=
        tsum_congr fun n ↦ by
          have h2 : 2 * (n : ℝ) * Real.pi + windAngle o =
              (2 * (n₀ : ℝ) * Real.pi + windAngle o) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          have hpt : 2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀ =
              c + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2 := by
            rw [h2, hang]; dsimp only [c]; push_cast; ring
          rw [hpt]; congr 2; (congr 1; ring)
      have hB_eq : (∑' n : ℤ,
          ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀)
            (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀ + δ), windDensity ω) =
          ∑' n : ℤ, ∫ ω in Set.Ico ((c + Real.pi / 2) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
            ((c + Real.pi / 2) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2), windDensity ω :=
        tsum_congr fun n ↦ by
          have h2 : 2 * (n : ℝ) * Real.pi + windAngle o =
              (2 * (n₀ : ℝ) * Real.pi + windAngle o) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          have hpt : 2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀ =
              (c + Real.pi / 2) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2 := by
            rw [h2, hang]; dsimp only [c]; push_cast; ring
          rw [hpt]; congr 2; (congr 1; ring)
      rw [hA_eq, hB_eq] at hdiff
      have hA_lb := hgA_summ.le_tsum n₀ fun _ _ ↦
        setIntegral_nonneg measurableSet_Ico fun _ _ ↦ windDensity_nonneg _
      have hB_split := hgB_summ.tsum_eq_add_tsum_ite n₀
      have hB_tail := shifted_tail_bound (c + Real.pi / 2)
        (abs_le.mpr ⟨by linarith, by linarith⟩) n₀ hδhi
      have hmargin := single_pair_margin_ge hc0 hc_hi hδlo hδhi
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, add_zero] at hA_lb hB_split
      rw [abs_sub_comm]
      exact le_trans (by linarith : (0.01 : ℝ) ≤ windDirProb o d₀ - windDirProb o (d₀ - δ))
        (le_abs_self _)
    · let p := windProdEquivInt.symm k
      let o := p.1; let n₀ := p.2
      have hang : 2 * (n₀ : ℝ) * Real.pi + windAngle o = (k : ℝ) * (Real.pi / 2) := by
        simpa [o, n₀] using hang_of k
      refine ⟨o, ?_⟩
      have hdiff := windDirProb_sub_eq o d₀ δ hδ_pos.le hδpi
      have hgB_summ := shifted_strip_summable c n₀ hδ_pos.le h2pi_pos
      have hgA_summ := shifted_strip_summable (c - Real.pi / 2) n₀ hδ_pos.le h2pi_pos
      have hB_eq : (∑' n : ℤ,
          ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀)
            (2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀ + δ), windDensity ω) =
          ∑' n : ℤ, ∫ ω in Set.Ico (c + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
            (c + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2), windDensity ω :=
        tsum_congr fun n ↦ by
          have h2 : 2 * (n : ℝ) * Real.pi + windAngle o =
              (2 * (n₀ : ℝ) * Real.pi + windAngle o) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          have hpt : 2 * (n : ℝ) * Real.pi + windAngle o + Real.pi / 4 - d₀ =
              c + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2 := by
            rw [h2, hang]; dsimp only [c]; ring
          rw [hpt]; congr 2; (congr 1; ring)
      have hA_eq : (∑' n : ℤ,
          ∫ ω in Set.Ico (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀)
            (2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀ + δ), windDensity ω) =
          ∑' n : ℤ, ∫ ω in Set.Ico ((c - Real.pi / 2) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2)
            ((c - Real.pi / 2) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi + δ / 2), windDensity ω :=
        tsum_congr fun n ↦ by
          have h2 : 2 * (n : ℝ) * Real.pi + windAngle o =
              (2 * (n₀ : ℝ) * Real.pi + windAngle o) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          have hpt : 2 * (n : ℝ) * Real.pi + windAngle o - Real.pi / 4 - d₀ =
              (c - Real.pi / 2) + 2 * ((n - n₀ : ℤ) : ℝ) * Real.pi - δ / 2 := by
            rw [h2, hang]; dsimp only [c]; ring
          rw [hpt]; congr 2; (congr 1; ring)
      rw [hA_eq, hB_eq] at hdiff
      have hB_lb := hgB_summ.le_tsum n₀ fun _ _ ↦
        setIntegral_nonneg measurableSet_Ico fun _ _ ↦ windDensity_nonneg _
      have hA_split := hgA_summ.tsum_eq_add_tsum_ite n₀
      have hA_tail := shifted_tail_bound (c - Real.pi / 2)
        (abs_le.mpr ⟨by linarith, by linarith⟩) n₀ hδhi
      have hmargin : (0.0101 : ℝ) ≤
          (∫ ω in Set.Ico (c - δ / 2) (c + δ / 2), windDensity ω) -
            (∫ ω in Set.Ico (c - Real.pi / 2 - δ / 2) (c - Real.pi / 2 + δ / 2),
              windDensity ω) := by
        rw [setIntegral_Ico_neg_eq (c - δ / 2) (c + δ / 2),
          setIntegral_Ico_neg_eq (c - Real.pi / 2 - δ / 2) (c - Real.pi / 2 + δ / 2)]
        have h1 : Set.Ico (-(c + δ / 2)) (-(c - δ / 2)) =
            Set.Ico ((-c) - δ / 2) ((-c) + δ / 2) := by
          congr 1 <;> ring
        have h2 : Set.Ico (-(c - Real.pi / 2 + δ / 2)) (-(c - Real.pi / 2 - δ / 2)) =
            Set.Ico ((-c) + Real.pi / 2 - δ / 2) ((-c) + Real.pi / 2 + δ / 2) := by
          congr 1 <;> ring
        rw [h1, h2]
        exact single_pair_margin_ge (by linarith) (by linarith) hδlo hδhi
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, add_zero] at hB_lb hA_split
      exact le_trans (by linarith : (0.01 : ℝ) ≤ windDirProb o (d₀ - δ) - windDirProb o d₀)
        (le_abs_self _)
  rcases le_total d' d with hle | hle
  · have hδ0 : 0 ≤ d - d' := sub_nonneg.mpr hle
    rw [abs_sub_comm, abs_of_nonneg hδ0] at hlo hhi
    simpa [sub_sub_cancel] using hmain d (d - d') hlo hhi
  · have hδ0 : 0 ≤ d' - d := sub_nonneg.mpr hle
    rw [abs_of_nonneg hδ0] at hlo hhi
    obtain ⟨o, ho⟩ := hmain d' (d' - d) hlo hhi
    exact ⟨o, by simpa [sub_sub_cancel, abs_sub_comm] using ho⟩

end DriftBounds

end Papers.arxiv_1911_12976

end
