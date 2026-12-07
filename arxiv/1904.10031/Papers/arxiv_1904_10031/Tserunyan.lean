module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Boretsky, Jenna Zomback, "A tiling
   property for actions of amenable groups along Tempelman Følner sequences",
   arXiv:1904.10031 (v4), https://arxiv.org/abs/1904.10031. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_1904_10031.Defs

import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Tserunyan's Reduction: From the Tiling Property to the Pointwise Ergodic Theorem

Formalization of the analytic reduction from `HasTilingProperty` to almost-everywhere pointwise
ergodic convergence for Boretsky and Zomback, *A tiling property for actions of amenable groups
along Tempelman Følner sequences* (`arXiv:1904.10031v4`), formalized under standard Lean axioms.

## Main declarations

- **Pointwise multiset tiling lower bound**:
  `Papers.arxiv_1904_10031.le_orbitAvg_indicator_sub_of_isTiledUpTo` and
  `Papers.arxiv_1904_10031.le_orbitAvg_indicator_sub_of_isTiledUpTo'`.
- **Core Tserunyan integral bounds**:
  `Papers.arxiv_1904_10031.not_ae_lt_limsup_orbitAvg_of_integral_eq_zero`,
  `Papers.arxiv_1904_10031.le_integral_of_ae_lt_limsup_orbitAvg`, and
  `Papers.arxiv_1904_10031.integral_le_of_ae_liminf_orbitAvg_lt`, valid on any probability space
  without ergodicity or asymptotic shift-invariance hypotheses.
- **Repaired $L^1$ and $L^\infty$ ergodic characterizations**:
  `Papers.arxiv_1904_10031.limsup_orbitAvg_le_integral_ae`,
  `Papers.arxiv_1904_10031.integral_le_liminf_orbitAvg_ae`,
  `Papers.arxiv_1904_10031.ergodicSMul_of_tendsto_orbitAvg_memLp_top`,
  `Papers.arxiv_1904_10031.ergodicSMul_of_tendsto_orbitAvg`,
  `Papers.arxiv_1904_10031.tendsto_orbitAvg_sub_smul_of_memLp_top`,
  `Papers.arxiv_1904_10031.limsup_orbitAvg_smul_ae_eq_of_memLp_top`,
  `Papers.arxiv_1904_10031.ergodicSMul_iff_tendsto_orbitAvg_of_hasTilingProperty`, and
  `Papers.arxiv_1904_10031.ergodicSMul_iff_tendsto_orbitAvg_memLp_top_of_hasTilingProperty`.
- **Singleton tiling and standard Borel counterexample without asymptotic invariance**:
  `Papers.arxiv_1904_10031.hasTilingProperty_const_singleton_one` and
  `Papers.arxiv_1904_10031.exists_counterexample_tserunyan_without_folner`.

## Source correspondence

- `main.tex`, Section 3 (Theorem 4, lines 259–314), including the internal `Claim` (lines 277–283)
  and integral contradiction (lines 285–314).

## Formalization notes

In Section 3 (Theorem 4, lines 262–271) of `arXiv:1904.10031v4`, Tserunyan's reduction is stated
for an arbitrary sequence $(F_n)$ of finite subsets of $\Gamma$ possessing the tiling property, and
line 271 of the proof asserts that the upper orbit average
$f^*(x) := \limsup_{n \to \infty} A_f[F_n \cdot x]$ is $\Gamma$-invariant. Without an asymptotic
invariance hypothesis on $(F_n)$, `HasTilingProperty` alone does not ensure almost-everywhere
$\Gamma$-invariance of $f^*$: for the constant sequence $F_n = \{1\}$, every action on a
probability space has `HasTilingProperty` (`hasTilingProperty_const_singleton_one`), yet under an
ergodic irrational rotation of $\mathbb{Z}$ on the standard Borel probability space
$\mathbb{R}/\mathbb{Z}$ (`IrrationalCircleRot`), $A_f[\{1\} \cdot x] = f(x)$ fails to converge to
$\int f\,d\mu$ everywhere for the indicator of an open arc of measure $1/2$
(`exists_counterexample_tserunyan_without_folner`). Once almost-everywhere $\Gamma$-invariance of
the upper orbit averages is supplied (`ergodicSMul_iff_tendsto_orbitAvg_of_hasTilingProperty`), or
right-Følner shift decay $|(F_n g) \triangle F_n| / |F_n| \to 0$ is assumed on $L^\infty(X, \mu)$
(`ergodicSMul_iff_tendsto_orbitAvg_memLp_top_of_hasTilingProperty`), the tiling-to-integral proof
of lines 271–314 holds in full generality.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_1904_10031

/-! ### 1. Pointwise Multiset Tiling Lower Bound (`main.tex`, lines 277–283) -/

section PointwiseClaim

/-- Negation linearity of `orbitAvg`. -/
@[simp, grind =]
theorem orbitAvg_neg {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (S : Finset Γ) (x : X) :
    orbitAvg (-f) S x = -orbitAvg f S x := by
  simpa [Pi.neg_def] using orbitAvg_const_mul (-1 : ℝ) f S x

/-- Along a nonempty finite set `S`, subtracting a constant `c` from `f` subtracts `c` from
`orbitAvg f S x`. -/
theorem orbitAvg_sub_const {Γ X : Type*} [SMul Γ X] (f : X → ℝ) {S : Finset Γ}
    (hS : S.Nonempty) (c : ℝ) (x : X) :
    orbitAvg (fun y ↦ f y - c) S x = orbitAvg f S x - c := by
  rw [orbitAvg_sub, orbitAvg_const hS]

/-- When `0 < c`, positivity of the shifted orbit average `orbitAvg (fun y ↦ f y - c) S x` is
equivalent to `c < orbitAvg f S x` (both sides automatically forcing `S.Nonempty`). -/
theorem pos_orbitAvg_sub_iff {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (S : Finset Γ)
    {c : ℝ} (hc : 0 < c) (x : X) :
    0 < orbitAvg (fun y ↦ f y - c) S x ↔ c < orbitAvg f S x := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hc.not_gt]
  · rw [orbitAvg_sub_const f hS c x, sub_pos]

private lemma multiset_map_sum_list {α : Type*} (g : α → ℝ) (L : List (Multiset α)) :
    (L.sum.map g).sum = (L.map fun M ↦ (M.map g).sum).sum := by
  induction L with
  | nil => simp
  | cons M tl ih => simp [ih]

private lemma nonneg_sum_map_of_pos_multisetAvg {X : Type*} {h : X → ℝ} {M : Multiset X}
    (hpos : 0 < multisetAvg h M) :
    0 ≤ (M.map h).sum := by
  rw [multisetAvg_def] at hpos
  by_contra! hneg
  have hle : (M.card : ℝ)⁻¹ * (M.map h).sum ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg _)) hneg.le
  linarith

/-- **Pointwise tiling lower bound**: if `T.Nonempty` and `x` satisfies `IsTiledUpTo F ℓ ε T x`
along tiles on which `f - c` has strictly positive orbit average, then for
$Y = \{z \mid -M < f(z)\}$ with $0 \le M$ and $0 < c$, the orbit average of $\mathbf{1}_Y (f - c)$
over $T \cdot x$ is at least $-(M + c)\varepsilon$. -/
theorem le_orbitAvg_indicator_sub_of_isTiledUpTo
    {Γ X : Type*} [SMul Γ X] (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (f : X → ℝ)
    {M c ε : ℝ} (hM : 0 ≤ M) (hc : 0 < c) {T : Finset Γ} (hT : T.Nonempty) {x : X}
    (htiled : IsTiledUpTo F ℓ ε T x)
    (hpos : ∀ i (y : X), 0 < orbitAvg (fun z ↦ f z - c) (F (ℓ i y)) y) :
    -(M + c) * ε ≤ orbitAvg ({z | -M < f z}.indicator fun z ↦ f z - c) T x := by
  classical
  let Y : Set X := {z | -M < f z}
  let g : X → ℝ := Y.indicator fun z ↦ f z - c
  have hsub_le_g : ∀ z : X, f z - c ≤ g z := fun z ↦ by
    by_cases hz : z ∈ Y
    · simp [g, hz]
    · have hfz : f z ≤ -M := le_of_not_gt hz
      rw [show g z = 0 from Set.indicator_of_notMem hz _]
      linarith
  have hlow_g : ∀ z : X, -(M + c) ≤ g z := fun z ↦ by
    by_cases hz : z ∈ Y
    · rw [show g z = f z - c from Set.indicator_of_mem hz _]
      have hfz : -M < f z := hz
      linarith
    · rw [show g z = 0 from Set.indicator_of_notMem hz _]
      linarith
  obtain ⟨tiles, hB_le, hB_card⟩ := (isTiledUpTo_iff F ℓ ε T x).mp htiled
  let B : Multiset X := (tiles.map fun p ↦ orbitMultiset (F (ℓ p.2 p.1)) p.1).sum
  obtain ⟨R, hTR⟩ := Multiset.le_iff_exists_add.mp hB_le
  have hB_sum_nonneg : 0 ≤ (B.map g).sum := by
    rw [multiset_map_sum_list, List.map_map]
    refine List.sum_nonneg ?_
    intro r hr
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
    have hp_avg : 0 < multisetAvg (fun z ↦ f z - c) (orbitMultiset (F (ℓ p.2 p.1)) p.1) := by
      rw [← orbitAvg_eq_multisetAvg]
      exact hpos p.2 p.1
    have hp_sum : 0 ≤ ((orbitMultiset (F (ℓ p.2 p.1)) p.1).map (fun z ↦ f z - c)).sum :=
      nonneg_sum_map_of_pos_multisetAvg hp_avg
    exact hp_sum.trans (Multiset.sum_map_le_sum_map _ _ fun z _ ↦ hsub_le_g z)
  have hR_card_eq : (B.card : ℝ) + (R.card : ℝ) = (T.card : ℝ) := by
    have hnat : B.card + R.card = T.card := by
      rw [← Multiset.card_add, ← hTR, card_orbitMultiset]
    exact_mod_cast hnat
  have hR_card_le : (R.card : ℝ) ≤ ε * (T.card : ℝ) := by linarith
  have hR_sum_ge : -(M + c) * (R.card : ℝ) ≤ (R.map g).sum := by
    have hconst : (R.map (fun _ : X ↦ -(M + c))).sum ≤ (R.map g).sum :=
      Multiset.sum_map_le_sum_map _ _ fun z _ ↦ hlow_g z
    have hsum_const : (R.map (fun _ : X ↦ -(M + c))).sum = -(M + c) * (R.card : ℝ) := by
      simp [Multiset.sum_replicate, nsmul_eq_mul]
      ring
    exact hsum_const ▸ hconst
  have hR_eps_le : -(M + c) * (ε * (T.card : ℝ)) ≤ -(M + c) * (R.card : ℝ) := by
    have hMc : 0 ≤ M + c := by linarith
    nlinarith
  have htot_sum : -(M + c) * ε * (T.card : ℝ) ≤ ((orbitMultiset T x).map g).sum := by
    rw [hTR, Multiset.map_add, Multiset.sum_add]
    linarith
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  rw [orbitAvg_eq_multisetAvg, multisetAvg_def, card_orbitMultiset]
  calc
    -(M + c) * ε = (T.card : ℝ)⁻¹ * (-(M + c) * ε * (T.card : ℝ)) := by
      field_simp [hTpos.ne']
    _ ≤ (T.card : ℝ)⁻¹ * ((orbitMultiset T x).map g).sum :=
      mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hTpos.le)

/-- Variant of `le_orbitAvg_indicator_sub_of_isTiledUpTo` phrased directly in terms of
`c < orbitAvg f (F (ℓ i y)) y`. -/
theorem le_orbitAvg_indicator_sub_of_isTiledUpTo'
    {Γ X : Type*} [SMul Γ X] (F : ℕ → Finset Γ) (ℓ : ℕ → X → ℕ) (f : X → ℝ)
    {M c ε : ℝ} (hM : 0 ≤ M) (hc : 0 < c) {T : Finset Γ} (hT : T.Nonempty) {x : X}
    (htiled : IsTiledUpTo F ℓ ε T x)
    (hgt : ∀ i (y : X), c < orbitAvg f (F (ℓ i y)) y) :
    -(M + c) * ε ≤ orbitAvg ({z | -M < f z}.indicator fun z ↦ f z - c) T x :=
  le_orbitAvg_indicator_sub_of_isTiledUpTo F ℓ f hM hc hT htiled fun i y ↦
    (pos_orbitAvg_sub_iff f (F (ℓ i y)) hc y).mpr (hgt i y)

end PointwiseClaim

/-! ### 2. Core Tserunyan Integral Bounds (`main.tex`, lines 269–314) -/

section CoreIntegralBounds

private lemma measurable_nextExceedScale
    {Γ X : Type*} [MeasurableSpace X] [SMul Γ X] [MeasurableConstSMul Γ X]
    {F : ℕ → Finset Γ} {f : X → ℝ} (hf : Measurable f) {c : ℝ}
    (hex : ∀ (k : ℕ) (x : X), ∃ n, k ≤ n ∧ c < orbitAvg f (F n) x)
    {m : X → ℕ} (hm : Measurable m) :
    Measurable fun x ↦ Nat.find (hex (m x) x) := by
  classical
  refine measurable_find (fun x ↦ hex (m x) x) fun n ↦ ?_
  have h1 : MeasurableSet {x : X | m x ≤ n} := hm (MeasurableSet.of_discrete (s := Set.Iic n))
  have h2 : MeasurableSet {x : X | c < orbitAvg f (F n) x} :=
    measurable_orbitAvg hf (F n) measurableSet_Ioi
  exact h1.inter h2

/-- **Zero-mean Tserunyan contradiction**: for any probability-measure-preserving action of a
countable group $\Gamma$ on $(X, \mu)$ satisfying `HasTilingProperty μ F`, if $f \in L^1(\mu)$ has
$\int_X f\,d\mu = 0$ and $0 < c$, it is impossible that
$\limsup_{n \to \infty} A_f[F_n \cdot x] > c$ almost everywhere. -/
theorem not_ae_lt_limsup_orbitAvg_of_integral_eq_zero
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    {f : X → ℝ} (hf : Integrable f μ) (hint : ∫ x, f x ∂μ = 0)
    {c : ℝ} (hc : 0 < c) :
    ¬ (∀ᵐ x ∂μ, (c : EReal) <
      Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop) := by
  classical
  intro hlim
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  let f₁ : X → ℝ := hfm.mk f
  have hf₁_meas : Measurable f₁ := hfm.measurable_mk
  have hf₁_ae : f =ᵐ[μ] f₁ := hfm.ae_eq_mk
  let M₀ : Set X := toMeasurable μ {z : X | f z ≠ f₁ z}
  let B₁ : Set X := {x : X | ¬ ((c : EReal) <
    Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop)}
  let M₁ : Set X := toMeasurable μ B₁
  have hM₀_null : μ M₀ = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hf₁_ae
  have hM₁_null : μ M₁ = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hlim
  let U : Set X := M₀ ∪ M₁
  have hU_meas : MeasurableSet U :=
    (measurableSet_toMeasurable μ _).union (measurableSet_toMeasurable μ _)
  have hU_null : μ U = 0 := measure_union_null hM₀_null hM₁_null
  let N : Set X := ⋃ g : Γ, (g • ·) ⁻¹' U
  have hN_meas : MeasurableSet N :=
    MeasurableSet.iUnion fun g ↦ hU_meas.preimage (measurable_const_smul g)
  have hN_null : μ N = 0 :=
    measure_iUnion_null fun g ↦ by
      rw [(measurePreserving_smul g μ).measure_preimage hU_meas.nullMeasurableSet]
      exact hU_null
  have hN_inv : ∀ (g : Γ) (x : X), g • x ∈ N ↔ x ∈ N := by
    have hfwd : ∀ (g : Γ) (x : X), g • x ∈ N → x ∈ N := fun g x hx ↦ by
      obtain ⟨h, hh⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨h * g, by simpa [mul_smul] using hh⟩
    exact fun g x ↦ ⟨hfwd g x, fun hx ↦ hfwd g⁻¹ (g • x) (by simpa using hx)⟩
  have hoff_N : ∀ x ∉ N, (c : EReal) <
      Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) x : EReal)) atTop := fun x hxN ↦ by
    have hnotU : ∀ g : Γ, g • x ∉ U := fun g hgU ↦ hxN (Set.mem_iUnion.mpr ⟨g, hgU⟩)
    have hfeq : ∀ g : Γ, f₁ (g • x) = f (g • x) := fun g ↦ by
      by_contra hne
      exact hnotU g (Or.inl (subset_toMeasurable μ _ (Ne.symm hne)))
    have horb_eq : ∀ n : ℕ, orbitAvg f₁ (F n) x = orbitAvg f (F n) x := fun n ↦ by
      simp only [orbitAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun γ _ ↦ hfeq γ
    have hxB₁ : x ∉ B₁ := fun hb ↦
      hnotU 1 (Or.inr (subset_toMeasurable μ _ (by simpa using hb)))
    have hx_lim : (c : EReal) <
        Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := not_not.mp hxB₁
    simpa [horb_eq] using hx_lim
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ N := by
    by_contra! hall
    have hN_univ : N = Set.univ := Set.eq_univ_of_forall hall
    have h1 : (1 : ℝ≥0∞) = 0 := by
      rw [← measure_univ (μ := μ), ← hN_univ, hN_null]
    exact one_ne_zero h1
  have hF_freq : ∃ᶠ n in atTop, (F n).Nonempty := by
    refine (frequently_lt_of_lt_limsup (h := hoff_N x₀ hx₀)).mono fun n hn ↦ ?_
    have hcn : c < orbitAvg f₁ (F n) x₀ := EReal.coe_lt_coe_iff.mp hn
    rcases (F n).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, orbitAvg_empty] at hcn
      linarith
    · exact hne
  let f₂ : X → ℝ := N.piecewise (fun _ ↦ c + 1) f₁
  have hf₂_meas : Measurable f₂ := Measurable.piecewise hN_meas measurable_const hf₁_meas
  have hf₂_ae : f₂ =ᵐ[μ] f := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null, hf₁_ae] with x hxN hxf
    simp [f₂, Set.piecewise_eq_of_notMem _ _ _ hxN, hxf]
  have hf₂_int : Integrable f₂ μ := hf.congr hf₂_ae.symm
  have hf₂_integral : ∫ x, f₂ x ∂μ = 0 := by rw [integral_congr_ae hf₂_ae, hint]
  have hf₂_freq : ∀ x : X, ∃ᶠ n in atTop, c < orbitAvg f₂ (F n) x := fun x ↦ by
    by_cases hxN : x ∈ N
    · refine hF_freq.mono fun n hFn ↦ ?_
      have horb_c1 : orbitAvg f₂ (F n) x = c + 1 := by
        have hpt : ∀ γ ∈ F n, f₂ (γ • x) = c + 1 := fun γ _ ↦
          Set.piecewise_eq_of_mem _ _ _ ((hN_inv γ x).mpr hxN)
        calc
          orbitAvg f₂ (F n) x = orbitAvg (fun _ ↦ c + 1) (F n) x := by
            simp only [orbitAvg_def]
            congr 1
            exact Finset.sum_congr rfl hpt
          _ = c + 1 := orbitAvg_const hFn (c + 1) x
      linarith
    · have horb_f₁ : ∀ n : ℕ, orbitAvg f₂ (F n) x = orbitAvg f₁ (F n) x := fun n ↦ by
        simp only [orbitAvg_def]
        congr 1
        exact Finset.sum_congr rfl fun γ _ ↦
          Set.piecewise_eq_of_notMem _ _ _ (mt (hN_inv γ x).mp hxN)
      refine (frequently_lt_of_lt_limsup (h := hoff_N x hxN)).mono fun n hn ↦ ?_
      rw [horb_f₁ n]
      exact EReal.coe_lt_coe_iff.mp hn
  have hex : ∀ (k : ℕ) (x : X), ∃ n, k ≤ n ∧ c < orbitAvg f₂ (F n) x :=
    fun k x ↦ Filter.frequently_atTop.mp (hf₂_freq x) k
  let ℓ : ℕ → X → ℕ := fun i ↦
    Nat.rec (fun x ↦ Nat.find (hex 0 x))
      (fun _ prev x ↦ Nat.find (hex (prev x + 1) x)) i
  have hℓ_meas : ∀ i : ℕ, Measurable (ℓ i) := fun i ↦ by
    induction i with
    | zero => exact measurable_nextExceedScale hf₂_meas hex measurable_const
    | succ i ih =>
      exact measurable_nextExceedScale hf₂_meas hex (ih.add measurable_const)
  have hℓ_mono : ∀ x : X, StrictMono (fun i ↦ ℓ i x) := fun x ↦
    strictMono_nat_of_lt_succ fun i ↦ (Nat.find_spec (hex (ℓ i x + 1) x)).1
  have hℓ_gt : ∀ (i : ℕ) (x : X), c < orbitAvg f₂ (F (ℓ i x)) x := fun i x ↦ by
    cases i with
    | zero => exact (Nat.find_spec (hex 0 x)).2
    | succ i => exact (Nat.find_spec (hex (ℓ i x + 1) x)).2
  let hsub : X → ℝ := fun z ↦ f₂ z - c
  have hhsub_int : Integrable hsub μ := hf₂_int.sub (integrable_const c)
  let Y : ℕ → Set X := fun m ↦ {z : X | -(m : ℝ) < f₂ z}
  have hY_meas : ∀ m : ℕ, MeasurableSet (Y m) := fun m ↦ hf₂_meas measurableSet_Ioi
  have htail_tendsto :
      Tendsto (fun m : ℕ ↦ ∫ z, (Y m)ᶜ.indicator hsub z ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun m ↦ (Y m)ᶜ.indicator hsub) (f := fun _ : X ↦ (0 : ℝ)) (fun z ↦ ‖hsub z‖)
      (fun m ↦ hhsub_int.aestronglyMeasurable.indicator (hY_meas m).compl)
      hhsub_int.norm
      (fun m ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self hsub z)
      (Eventually.of_forall fun z ↦ by
        obtain ⟨K, hK⟩ := exists_nat_gt (-f₂ z)
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [eventually_ge_atTop K] with m hm
        have hzY : z ∈ Y m := by
          have hmR : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          change -(m : ℝ) < f₂ z
          linarith
        exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hzY) hsub).symm)
    simpa using hdom
  have htail_ev : ∀ᶠ m : ℕ in atTop, -(c / 3) < ∫ z, (Y m)ᶜ.indicator hsub z ∂μ :=
    htail_tendsto.eventually (lt_mem_nhds (by linarith : -(c / 3) < 0))
  obtain ⟨M, hM_tail⟩ := htail_ev.exists
  let Mc : ℝ := (M : ℝ) + c
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMc_pos : 0 < Mc := by dsimp [Mc]; linarith
  let ε : ℝ := c / (6 * Mc)
  have hε_pos : 0 < ε := div_pos hc (by positivity)
  obtain ⟨T, Z, hTne, -, hZmeas, hZμ, hZtiled⟩ :=
    htiling ℓ hℓ_meas hℓ_mono ε hε_pos ∅
  let g : X → ℝ := (Y M).indicator hsub
  have hg_int : Integrable g μ := hhsub_int.indicator (hY_meas M)
  have hg_low : ∀ z : X, -Mc ≤ g z := fun z ↦ by
    by_cases hz : z ∈ Y M
    · rw [show g z = f₂ z - c from Set.indicator_of_mem hz _]
      have hfz : -(M : ℝ) < f₂ z := hz
      dsimp [Mc]
      linarith
    · rw [show g z = 0 from Set.indicator_of_notMem hz _]
      linarith
  let φ : X → ℝ :=
    fun x ↦ Z.indicator (fun _ ↦ -Mc * ε) x + Zᶜ.indicator (fun _ ↦ -Mc) x
  have hφ_int : Integrable φ μ :=
    ((integrable_const (-Mc * ε)).indicator hZmeas).add
      ((integrable_const (-Mc)).indicator hZmeas.compl)
  have hφ_le : ∀ x : X, φ x ≤ orbitAvg g T x := fun x ↦ by
    by_cases hxZ : x ∈ Z
    · have hxZc : x ∉ Zᶜ := fun h ↦ h hxZ
      have hφx : φ x = -((M : ℝ) + c) * ε := by
        simp [φ, Mc, Set.indicator_of_mem hxZ, Set.indicator_of_notMem hxZc]
      rw [hφx]
      exact le_orbitAvg_indicator_sub_of_isTiledUpTo' F ℓ f₂ hM_nonneg hc hTne
        (hZtiled x hxZ) hℓ_gt
    · have hxZc : x ∈ Zᶜ := hxZ
      have hφx : φ x = -Mc := by
        simp [φ, Set.indicator_of_notMem hxZ, Set.indicator_of_mem hxZc]
      rw [hφx]
      exact le_orbitAvg hTne fun γ _ ↦ hg_low (γ • x)
  have hφ_integral : ∫ x, φ x ∂μ = μ.real Z * (-Mc * ε) + μ.real Zᶜ * (-Mc) := by
    rw [integral_add ((integrable_const _).indicator hZmeas)
      ((integrable_const _).indicator hZmeas.compl),
      integral_indicator_const _ hZmeas, integral_indicator_const _ hZmeas.compl,
      smul_eq_mul, smul_eq_mul]
  have hZ_sum : μ.real Z + μ.real Zᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hZmeas.compl, Set.union_compl_self,
      probReal_univ]
  have hZ_le_one : μ.real Z ≤ 1 := by linarith [measureReal_nonneg (μ := μ) (s := Zᶜ)]
  have hZc_le_eps : μ.real Zᶜ ≤ ε := by linarith
  have hφ_ge : -(c / 3) ≤ ∫ x, φ x ∂μ := by
    have hMcε : 0 ≤ Mc * ε := mul_nonneg hMc_pos.le hε_pos.le
    have h1 : -Mc * ε ≤ μ.real Z * (-Mc * ε) := by nlinarith [hZ_le_one, hMcε]
    have h2 : -Mc * ε ≤ μ.real Zᶜ * (-Mc) := by nlinarith [hZc_le_eps, hMc_pos]
    have h2Mc : 2 * Mc * ε = c / 3 := by
      dsimp [ε]
      field_simp [hMc_pos.ne']
      ring
    linarith [hφ_integral]
  have hg_integral_ge : -(c / 3) ≤ ∫ x, g x ∂μ := by
    rw [← integral_orbitAvg hTne hg_int]
    exact hφ_ge.trans (integral_mono hφ_int (integrable_orbitAvg hg_int T) hφ_le)
  have hsplit : ∫ z, g z ∂μ + ∫ z, (Y M)ᶜ.indicator hsub z ∂μ = ∫ z, hsub z ∂μ := by
    rw [← integral_add hg_int (hhsub_int.indicator (hY_meas M).compl)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact congr_fun (Set.indicator_self_add_compl (Y M) hsub) z
  have hhsub_integral : ∫ z, hsub z ∂μ = -c := by
    change ∫ z, (f₂ z - c) ∂μ = -c
    rw [integral_sub hf₂_int (integrable_const c), hf₂_integral, integral_const,
      probReal_univ, one_smul, zero_sub]
  linarith

private lemma lt_limsup_sub_const_of_lt_limsup {u v : ℕ → ℝ} {c I : ℝ}
    (hev : ∀ᶠ n in atTop, v n = u n - I)
    (h : (c : EReal) < Filter.limsup (fun n ↦ (u n : EReal)) atTop) :
    ((c - I : ℝ) : EReal) < Filter.limsup (fun n ↦ (v n : EReal)) atTop := by
  obtain ⟨d, hcd, hd⟩ : ∃ d : ℝ, c < d ∧
      (d : EReal) < Filter.limsup (fun n ↦ (u n : EReal)) atTop := by
    rcases eq_or_ne (Filter.limsup (fun n ↦ (u n : EReal)) atTop) ⊤ with htop | hntop
    · exact ⟨c + 1, by linarith, htop ▸ EReal.coe_lt_top (c + 1)⟩
    · have hnbot : Filter.limsup (fun n ↦ (u n : EReal)) atTop ≠ ⊥ :=
        ((EReal.bot_lt_coe c).trans h).ne'
      lift Filter.limsup (fun n ↦ (u n : EReal)) atTop to ℝ using ⟨hntop, hnbot⟩ with r hr
      have hcr : c < r := EReal.coe_lt_coe_iff.mp h
      exact ⟨(c + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hfreq : ∃ᶠ n in atTop, ((d - I : ℝ) : EReal) ≤ (v n : EReal) :=
    ((frequently_lt_of_lt_limsup (h := hd)).and_eventually hev).mono fun n ⟨hn, hvn⟩ ↦ by
      rw [hvn, EReal.coe_le_coe_iff]
      linarith [EReal.coe_lt_coe_iff.mp hn]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith [hcd]))
    (le_limsup_of_frequently_le hfreq)

private lemma limsup_orbitAvg_neg_eq {Γ X : Type*} [SMul Γ X] (f : X → ℝ)
    (F : ℕ → Finset Γ) (x : X) :
    Filter.limsup (fun n ↦ (orbitAvg (-f) (F n) x : EReal)) atTop =
      -Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
  have hfun : (fun n ↦ (orbitAvg (-f) (F n) x : EReal)) =
      -(fun n ↦ (orbitAvg f (F n) x : EReal)) := by
    ext n
    simp [orbitAvg_neg]
  rw [hfun, EReal.limsup_neg]

/-- **General Tserunyan upper average bound**: for any probability-measure-preserving action of a
countable group $\Gamma$ with `HasTilingProperty μ F` and eventually nonempty $F_n$, if
$f \in L^1(\mu)$ satisfies $\limsup_{n \to \infty} A_f[F_n \cdot x] > c$ almost everywhere, then
$c \le \int_X f\,d\mu$. -/
theorem le_integral_of_ae_lt_limsup_orbitAvg
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    {f : X → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hlim : ∀ᵐ x ∂μ, (c : EReal) <
      Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop) :
    c ≤ ∫ x, f x ∂μ := by
  by_contra! hgt
  let I : ℝ := ∫ y, f y ∂μ
  let f₀ : X → ℝ := fun x ↦ f x - I
  have hf₀_int : Integrable f₀ μ := hf.sub (integrable_const I)
  have hf₀_zero : ∫ x, f₀ x ∂μ = 0 := by
    change ∫ x, (f x - I) ∂μ = 0
    rw [integral_sub hf (integrable_const I), integral_const, probReal_univ, one_smul,
      sub_self]
  have hc₀ : 0 < c - I := sub_pos.mpr hgt
  have hlim₀ : ∀ᵐ x ∂μ, ((c - I : ℝ) : EReal) <
      Filter.limsup (fun n ↦ (orbitAvg f₀ (F n) x : EReal)) atTop := by
    filter_upwards [hlim] with x hx
    exact lt_limsup_sub_const_of_lt_limsup
      (hne.mono fun n hFn ↦ orbitAvg_sub_const f hFn I x) hx
  exact not_ae_lt_limsup_orbitAvg_of_integral_eq_zero htiling hf₀_int hf₀_zero hc₀ hlim₀

/-- **General Tserunyan lower average bound**: for any probability-measure-preserving action of a
countable group $\Gamma$ with `HasTilingProperty μ F` and eventually nonempty $F_n$, if
$f \in L^1(\mu)$ satisfies $\liminf_{n \to \infty} A_f[F_n \cdot x] < c$ almost everywhere, then
$\int_X f\,d\mu \le c$. -/
theorem integral_le_of_ae_liminf_orbitAvg_lt
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    {f : X → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hlim : ∀ᵐ x ∂μ,
      Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop < (c : EReal)) :
    ∫ x, f x ∂μ ≤ c := by
  have hneg : ∀ᵐ x ∂μ, ((-c : ℝ) : EReal) <
      Filter.limsup (fun n ↦ (orbitAvg (-f) (F n) x : EReal)) atTop := by
    filter_upwards [hlim] with x hx
    rw [limsup_orbitAvg_neg_eq, EReal.coe_neg]
    exact EReal.neg_lt_neg_iff.mpr hx
  have hle := le_integral_of_ae_lt_limsup_orbitAvg htiling hne hf.neg hneg
  have hint_neg : ∫ x, (-f) x ∂μ = -∫ x, f x ∂μ := integral_neg f
  linarith

end CoreIntegralBounds

/-! ### 3. Repaired $L^1$ and $L^\infty$ Ergodic Characterizations -/

section RepairedErgodicEquivalences

/-- Under ergodicity, `HasTilingProperty μ F`, eventually nonempty $F_n$, and almost-everywhere
$\Gamma$-invariance of $\limsup_{n \to \infty} A_f[F_n \cdot x]$, we have
$\limsup_{n \to \infty} A_f[F_n \cdot x] \le \int_X f\,d\mu$ almost everywhere. -/
theorem limsup_orbitAvg_le_integral_ae
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [ErgodicSMul Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    {f : X → ℝ} (hf : Integrable f μ)
    (hinv : ∀ g : Γ, ∀ᵐ x ∂μ,
      Filter.limsup (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop =
        Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop) :
    ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop ≤
      ((∫ y, f y ∂μ : ℝ) : EReal) := by
  let u : X → EReal := fun x ↦ Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop
  have hu_meas : AEMeasurable u μ :=
    AEMeasurable.limsup fun n ↦
      continuous_coe_real_ereal.measurable.comp_aemeasurable
        (aestronglyMeasurable_orbitAvg hf.aestronglyMeasurable (F n)).aemeasurable
  let I : ℝ := ∫ y, f y ∂μ
  have hrat : ∀ q : ℚ, I < (q : ℝ) → ∀ᵐ x ∂μ, u x ≤ ((q : ℝ) : EReal) := fun q hIq ↦ by
    let S : Set X := {x : X | ((q : ℝ) : EReal) < u x}
    have hS_meas : NullMeasurableSet S μ := hu_meas.nullMeasurable measurableSet_Ioi
    have hS_inv : ∀ g : Γ, (g • ·) ⁻¹' S =ᵐ[μ] S := fun g ↦
      (hinv g).mono fun x hx ↦ by
        change ((q : ℝ) : EReal) < u (g • x) ↔ ((q : ℝ) : EReal) < u x
        have hux : u (g • x) = u x := hx
        rw [hux]
    rcases eventuallyEmptyOrUniv_iff.mp
        (MeasureTheory.aeconst_of_forall_preimage_smul_ae_eq Γ hS_meas hS_inv) with
      hS_all | hS_none
    · exfalso
      have hle : (q : ℝ) ≤ I :=
        le_integral_of_ae_lt_limsup_orbitAvg htiling hne hf hS_all
      linarith
    · exact hS_none.mono fun x hx ↦ le_of_not_gt hx
  have hall : ∀ᵐ x ∂μ, ∀ q : ℚ, I < (q : ℝ) → u x ≤ ((q : ℝ) : EReal) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hIq : I < (q : ℝ)
      · exact (hrat q hIq).mono fun x hx _ ↦ hx
      · exact Eventually.of_forall fun _ h ↦ (hIq h).elim
  refine hall.mono fun x hx ↦ ?_
  change u x ≤ (I : EReal)
  by_contra! hgt
  rcases eq_or_ne (u x) ⊤ with htop | hntop
  · obtain ⟨q, hIq⟩ := exists_rat_gt I
    have hle := hx q hIq
    rw [htop] at hle
    exact EReal.coe_ne_top (q : ℝ) (top_le_iff.mp hle)
  · have hnbot : u x ≠ ⊥ := ((EReal.bot_lt_coe I).trans hgt).ne'
    lift u x to ℝ using ⟨hntop, hnbot⟩ with r hr
    have hIr : I < r := EReal.coe_lt_coe_iff.mp hgt
    obtain ⟨q, hIq, hqr⟩ := exists_rat_btwn hIr
    have hle : r ≤ (q : ℝ) := EReal.coe_le_coe_iff.mp (hx q hIq)
    linarith

/-- Dual lower bound: under ergodicity, `HasTilingProperty μ F`, eventually nonempty $F_n$, and
almost-everywhere $\Gamma$-invariance of $\liminf_{n \to \infty} A_f[F_n \cdot x]$, we have
$\int_X f\,d\mu \le \liminf_{n \to \infty} A_f[F_n \cdot x]$ almost everywhere. -/
theorem integral_le_liminf_orbitAvg_ae
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [ErgodicSMul Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    {f : X → ℝ} (hf : Integrable f μ)
    (hinv : ∀ g : Γ, ∀ᵐ x ∂μ,
      Filter.liminf (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop =
        Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop) :
    ∀ᵐ x ∂μ, ((∫ y, f y ∂μ : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
  have hinv_neg : ∀ g : Γ, ∀ᵐ x ∂μ,
      Filter.limsup (fun n ↦ (orbitAvg (-f) (F n) (g • x) : EReal)) atTop =
        Filter.limsup (fun n ↦ (orbitAvg (-f) (F n) x : EReal)) atTop :=
    fun g ↦ (hinv g).mono fun x hx ↦ by
      rw [limsup_orbitAvg_neg_eq, limsup_orbitAvg_neg_eq, hx]
  refine (limsup_orbitAvg_le_integral_ae htiling hne hf.neg hinv_neg).mono fun x hx ↦ ?_
  rw [limsup_orbitAvg_neg_eq, show (∫ y, (-f) y ∂μ) = -∫ y, f y ∂μ from integral_neg f,
    EReal.coe_neg] at hx
  exact EReal.neg_le_neg_iff.mp hx

/-- Converse direction of the pointwise ergodic characterization: on a probability space with a
measure-preserving action of a countable group $\Gamma$ and eventually nonempty $F_n$, if
$A_f[F_n \cdot x] \to \int_X f\,d\mu$ almost everywhere for every $f \in L^\infty(\mu)$, then the
action is ergodic (`ErgodicSMul Γ X μ`). -/
theorem ergodicSMul_of_tendsto_orbitAvg_memLp_top
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [SMulInvariantMeasure Γ X μ] {F : ℕ → Finset Γ}
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    (hconv : ∀ f : X → ℝ, MemLp f ⊤ μ →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ))) :
    ErgodicSMul Γ X μ := by
  refine ⟨fun {s} hs hsinv ↦ eventuallyEmptyOrUniv_iff'.mpr ?_⟩
  let f : X → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hf_lp : MemLp f ⊤ μ :=
    memLp_indicator_const ⊤ hs.nullMeasurableSet (1 : ℝ) (Or.inr (by simp))
  have hf_int : ∫ y, f y ∂μ = μ.real s := by
    simpa [f] using integral_indicator_const (1 : ℝ) hs
  have hf_inv : ∀ᵐ x ∂μ, ∀ g : Γ, f (g • x) = f x :=
    ae_all_iff.mpr fun g ↦ (hsinv g).mono fun x hx ↦ by
      have hmem : g • x ∈ s ↔ x ∈ s := hx
      by_cases hxs : x ∈ s
      · simp [f, hxs, hmem.mpr hxs]
      · simp [f, hxs, mt hmem.mp hxs]
  have hae : ∀ᵐ x ∂μ, μ.real s = f x := by
    filter_upwards [hconv f hf_lp, hf_inv] with x hx_lim hx_inv
    have hx_const : Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (f x)) := by
      refine tendsto_const_nhds.congr' (hne.mono fun n hFn ↦ ?_)
      have horb : orbitAvg f (F n) x = orbitAvg (fun _ ↦ f x) (F n) x := by
        simp only [orbitAvg_def]
        congr 1
        exact Finset.sum_congr rfl fun γ _ ↦ hx_inv γ
      exact (horb.trans (orbitAvg_const hFn (f x) x)).symm
    rw [hf_int] at hx_lim
    exact tendsto_nhds_unique hx_lim hx_const
  obtain ⟨x₀, hx₀⟩ := hae.exists
  by_cases hxs : x₀ ∈ s
  · right
    have hreal : μ.real s = 1 := by simpa [f, hxs] using hx₀
    have hμs : μ s = 1 := by
      rw [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_one_iff (μ s)).mp hreal
    rw [ae_eq_univ_iff_measure_eq hs.nullMeasurableSet, measure_univ]
    exact hμs
  · left
    have hreal : μ.real s = 0 := by simpa [f, hxs] using hx₀
    rw [ae_eq_empty]
    exact (measureReal_eq_zero_iff (h := measure_ne_top μ s)).mp hreal

/-- Converse direction from $L^1(\mu)$ orbit-average convergence to `ErgodicSMul Γ X μ`. -/
theorem ergodicSMul_of_tendsto_orbitAvg
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [SMulInvariantMeasure Γ X μ] {F : ℕ → Finset Γ}
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    (hconv : ∀ f : X → ℝ, Integrable f μ →
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ))) :
    ErgodicSMul Γ X μ :=
  ergodicSMul_of_tendsto_orbitAvg_memLp_top hne fun f hf ↦ hconv f (hf.integrable le_top)

/-- **Repaired $L^1$ Tserunyan ergodic characterization**: for a probability-measure-preserving
action of a countable group $\Gamma$ having `HasTilingProperty μ F` along an eventually nonempty
sequence $(F_n)$ such that $\limsup_{n \to \infty} A_f[F_n \cdot x]$ is almost everywhere
$\Gamma$-invariant for every $f \in L^1(\mu)$, the action is ergodic if and only if
$A_f[F_n \cdot x] \to \int_X f\,d\mu$ almost everywhere for every $f \in L^1(\mu)$. -/
theorem ergodicSMul_iff_tendsto_orbitAvg_of_hasTilingProperty
    {Γ X : Type*} [Group Γ] [Countable Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    (hinv : ∀ (g : Γ) (f : X → ℝ), Integrable f μ →
      ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop =
        Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop) :
    ErgodicSMul Γ X μ ↔
      ∀ f : X → ℝ, Integrable f μ →
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine ⟨fun herg f hf ↦ ?_, ergodicSMul_of_tendsto_orbitAvg hne⟩
  have hsup : ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop ≤
      ((∫ y, f y ∂μ : ℝ) : EReal) :=
    limsup_orbitAvg_le_integral_ae htiling hne hf fun g ↦ hinv g f hf
  have hinf : ∀ᵐ x ∂μ, ((∫ y, f y ∂μ : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
    refine (limsup_orbitAvg_le_integral_ae htiling hne hf.neg
      (fun g ↦ hinv g (-f) hf.neg)).mono fun x hx ↦ ?_
    rw [limsup_orbitAvg_neg_eq, show (∫ y, (-f) y ∂μ) = -∫ y, f y ∂μ from integral_neg f,
      EReal.coe_neg] at hx
    exact EReal.neg_le_neg_iff.mp hx
  filter_upwards [hinf, hsup] with x hx_inf hx_sup
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hx_inf hx_sup)

private lemma abs_orbitAvg_smul_sub_le
    {Γ X : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X]
    {f : X → ℝ} {B : ℝ} (S : Finset Γ) (g : Γ) {x : X}
    (hx : ∀ h : Γ, |f (h • x)| ≤ B) :
    |orbitAvg f S (g • x) - orbitAvg f S x| ≤
      B * (((S.image (· * g) ∆ S).card : ℝ) / (S.card : ℝ)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let A : Finset Γ := S.image (· * g)
  have hsum_A : ∑ γ ∈ S, f (γ • (g • x)) = ∑ η ∈ A, f (η • x) := by
    have hmul : ∑ γ ∈ S, f (γ • (g • x)) = ∑ γ ∈ S, f ((γ * g) • x) :=
      Finset.sum_congr rfl fun γ _ ↦ by rw [mul_smul]
    have himg : ∑ η ∈ A, f (η • x) = ∑ γ ∈ S, f ((γ * g) • x) :=
      Finset.sum_image (f := fun η ↦ f (η • x)) fun a _ b _ hab ↦ mul_left_injective g hab
    exact hmul.trans himg.symm
  have hdiff_sum :
      (∑ η ∈ A, f (η • x)) - (∑ η ∈ S, f (η • x)) =
        (∑ η ∈ A \ S, f (η • x)) - (∑ η ∈ S \ A, f (η • x)) := by
    have hA : ∑ η ∈ A, f (η • x) =
        (∑ η ∈ A \ S, f (η • x)) + ∑ η ∈ A ∩ S, f (η • x) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
    have hS' : ∑ η ∈ S, f (η • x) =
        (∑ η ∈ S \ A, f (η • x)) + ∑ η ∈ A ∩ S, f (η • x) := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S A),
        Finset.sdiff_union_inter]
    linarith
  have habs_sum : |(∑ η ∈ A, f (η • x)) - (∑ η ∈ S, f (η • x))| ≤
      B * ((A ∆ S).card : ℝ) := by
    rw [hdiff_sum]
    have h1 : |(∑ η ∈ A \ S, f (η • x)) - (∑ η ∈ S \ A, f (η • x))| ≤
        |∑ η ∈ A \ S, f (η • x)| + |∑ η ∈ S \ A, f (η • x)| := abs_sub _ _
    have h2 : |∑ η ∈ A \ S, f (η • x)| ≤ ((A \ S).card : ℝ) * B := by
      calc
        |∑ η ∈ A \ S, f (η • x)| ≤ ∑ η ∈ A \ S, |f (η • x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _η ∈ A \ S, B := Finset.sum_le_sum fun η _ ↦ hx η
        _ = ((A \ S).card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : |∑ η ∈ S \ A, f (η • x)| ≤ ((S \ A).card : ℝ) * B := by
      calc
        |∑ η ∈ S \ A, f (η • x)| ≤ ∑ η ∈ S \ A, |f (η • x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _η ∈ S \ A, B := Finset.sum_le_sum fun η _ ↦ hx η
        _ = ((S \ A).card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_symm : (A ∆ S).card = (A \ S).card + (S \ A).card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have hcast : ((A ∆ S).card : ℝ) = ((A \ S).card : ℝ) + ((S \ A).card : ℝ) := by
      exact_mod_cast hcard_symm
    have hmul_B : (((A \ S).card : ℝ) + ((S \ A).card : ℝ)) * B = B * ((A ∆ S).card : ℝ) := by
      rw [← hcast]
      ring
    linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [orbitAvg_def, orbitAvg_def, hsum_A, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
  calc
    (S.card : ℝ)⁻¹ * |(∑ η ∈ A, f (η • x)) - (∑ η ∈ S, f (η • x))|
        ≤ (S.card : ℝ)⁻¹ * (B * ((A ∆ S).card : ℝ)) :=
      mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hSpos.le)
    _ = B * (((A ∆ S).card : ℝ) / (S.card : ℝ)) := by ring

private lemma limsup_ereal_eq_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (h : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop =
      Filter.limsup (fun n ↦ (v n : EReal)) atTop := by
  have hle : ∀ {a b : ℕ → ℝ}, Tendsto (fun n ↦ a n - b n) atTop (𝓝 0) →
      Filter.limsup (fun n ↦ (a n : EReal)) atTop ≤
        Filter.limsup (fun n ↦ (b n : EReal)) atTop := by
    intro a b hab
    by_contra! hlt
    obtain ⟨q₁, hq₁b, hq₁a⟩ := EReal.exists_rat_btwn_of_lt hlt
    obtain ⟨q₂, hq₁₂, hq₂a⟩ := EReal.exists_rat_btwn_of_lt hq₁a
    have hq_lt : (q₁ : ℝ) < (q₂ : ℝ) :=
      EReal.coe_lt_coe_iff.mp (by simpa using hq₁₂)
    have hev_b : ∀ᶠ n in atTop, b n < (q₁ : ℝ) :=
      (eventually_lt_of_limsup_lt (by simpa using hq₁b)).mono fun n hn ↦
        EReal.coe_lt_coe_iff.mp hn
    have hev_ab : ∀ᶠ n in atTop, a n - b n < (q₂ : ℝ) - (q₁ : ℝ) :=
      hab.eventually (gt_mem_nhds (sub_pos.mpr hq_lt))
    have hev_a : ∀ᶠ n in atTop, a n < (q₂ : ℝ) :=
      (hev_b.and hev_ab).mono fun n ⟨hbn, habn⟩ ↦ by linarith
    have hfreq_a : ∃ᶠ n in atTop, (q₂ : ℝ) < a n :=
      (frequently_lt_of_lt_limsup (h := by simpa using hq₂a)).mono fun n hn ↦
        EReal.coe_lt_coe_iff.mp hn
    obtain ⟨n, hgt_n, hlt_n⟩ := (hfreq_a.and_eventually hev_a).exists
    linarith
  have hsymm : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0) := by
    simpa using h.neg
  exact le_antisymm (hle h) (hle hsymm)

/-- Under right-Følner shift decay $|(F_n g) \triangle F_n| / |F_n| \to 0$, every
$f \in L^\infty(\mu)$ satisfies $\lim_{n \to \infty} (A_f[F_n \cdot (g \cdot x)] - A_f[F_n \cdot x])
= 0$ almost everywhere. -/
theorem tendsto_orbitAvg_sub_smul_of_memLp_top
    {Γ X : Type*} [Group Γ] [Countable Γ] [DecidableEq Γ] [MeasurableSpace X]
    {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ}
    (hrfolner : ∀ g : Γ,
      Tendsto (fun n ↦ (((F n).image (· * g) ∆ F n).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0))
    (g : Γ) {f : X → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) (g • x) - orbitAvg f (F n) x) atTop (𝓝 0) := by
  have heL : eLpNormEssSup f μ ≠ ⊤ :=
    (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top).ne
  let C : ℝ := (eLpNormEssSup f μ).toReal
  have hae_C : ∀ᵐ z ∂μ, |f z| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with z hz
    have htr := ENNReal.toReal_mono heL hz
    simpa [C, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg (f z))] using htr
  have hae_orb : ∀ᵐ x ∂μ, ∀ h : Γ, |f (h • x)| ≤ C :=
    ae_all_iff.mpr fun h ↦
      (measurePreserving_smul h μ).quasiMeasurePreserving.tendsto_ae.eventually hae_C
  filter_upwards [hae_orb] with x hx
  have hlim_zero : Tendsto
      (fun n ↦ C * ((((F n).image (· * g) ∆ F n).card : ℝ) / ((F n).card : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hrfolner g).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using abs_orbitAvg_smul_sub_le (F n) g hx)
      hlim_zero

/-- Under right-Følner shift decay, $\limsup_{n \to \infty} A_f[F_n \cdot x]$ is almost everywhere
$\Gamma$-invariant for every $f \in L^\infty(\mu)$. -/
theorem limsup_orbitAvg_smul_ae_eq_of_memLp_top
    {Γ X : Type*} [Group Γ] [Countable Γ] [DecidableEq Γ] [MeasurableSpace X]
    {μ : Measure X} [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ}
    (hrfolner : ∀ g : Γ,
      Tendsto (fun n ↦ (((F n).image (· * g) ∆ F n).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0))
    (g : Γ) {f : X → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop =
      Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop :=
  (tendsto_orbitAvg_sub_smul_of_memLp_top hrfolner g hf).mono fun _ hx ↦
    limsup_ereal_eq_of_tendsto_sub_zero hx

/-- **Repaired $L^\infty$ Tserunyan ergodic characterization under right-Følner shift decay**: for
a probability-measure-preserving action of a countable group $\Gamma$ having `HasTilingProperty μ F`
along an eventually nonempty sequence $(F_n)$ satisfying $|(F_n g) \triangle F_n| / |F_n| \to 0$
for every $g \in \Gamma$, the action is ergodic if and only if $A_f[F_n \cdot x] \to \int_X f\,d\mu$
almost everywhere for every $f \in L^\infty(\mu)$. -/
theorem ergodicSMul_iff_tendsto_orbitAvg_memLp_top_of_hasTilingProperty
    {Γ X : Type*} [Group Γ] [Countable Γ] [DecidableEq Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (htiling : HasTilingProperty μ F)
    (hne : ∀ᶠ n in atTop, (F n).Nonempty)
    (hrfolner : ∀ g : Γ,
      Tendsto (fun n ↦ (((F n).image (· * g) ∆ F n).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0)) :
    ErgodicSMul Γ X μ ↔
      ∀ f : X → ℝ, MemLp f ⊤ μ →
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine ⟨fun herg f hf ↦ ?_, ergodicSMul_of_tendsto_orbitAvg_memLp_top hne⟩
  have hf_int : Integrable f μ := hf.integrable le_top
  have hsup : ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop ≤
      ((∫ y, f y ∂μ : ℝ) : EReal) :=
    limsup_orbitAvg_le_integral_ae htiling hne hf_int fun g ↦
      limsup_orbitAvg_smul_ae_eq_of_memLp_top hrfolner g hf
  have hinf : ∀ᵐ x ∂μ, ((∫ y, f y ∂μ : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
    refine (limsup_orbitAvg_le_integral_ae htiling hne hf_int.neg fun g ↦
      limsup_orbitAvg_smul_ae_eq_of_memLp_top hrfolner g hf.neg).mono fun x hx ↦ ?_
    rw [limsup_orbitAvg_neg_eq, show (∫ y, (-f) y ∂μ) = -∫ y, f y ∂μ from integral_neg f,
      EReal.coe_neg] at hx
    exact EReal.neg_le_neg_iff.mp hx
  filter_upwards [hinf, hsup] with x hx_inf hx_sup
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hx_inf hx_sup)

end RepairedErgodicEquivalences

/-! ### 4. Singleton Tiling and Standard Borel Counterexample (Formalization Notes Item 1) -/

section CounterexampleWithoutFolner

/-- Every action of a group $\Gamma$ on a probability space $(X, \mu)$ satisfies
`HasTilingProperty` along the constant singleton sequence $F_n = \{1\}$, since every nonempty
finite subset $T \subseteq \Gamma$ is partitioned exactly into singleton right translates
$\{1\} \cdot \{\gamma\}$ ($\gamma \in T$). -/
theorem hasTilingProperty_const_singleton_one
    {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    HasTilingProperty μ (fun _ : ℕ ↦ ({1} : Finset Γ)) := by
  classical
  intro ℓ _ _ ε hε K
  let T : Finset Γ := insert 1 K
  refine ⟨T, Set.univ, Finset.insert_nonempty 1 K, Finset.card_le_card (Finset.subset_insert 1 K),
    MeasurableSet.univ, ?_, fun x _ ↦ ?_⟩
  · rw [probReal_univ]
    linarith
  · let centers : List (Γ × ℕ) := T.toList.map fun γ ↦ (γ, 0)
    refine isTiledUpTo_of_group_tiles (fun _ ↦ ({1} : Finset Γ)) ℓ ε T x centers ?_ ?_ ?_
    · rw [List.map_map]
      refine List.Pairwise.map (fun γ : Γ ↦ (({1} : Finset Γ) : Set Γ) * ({γ} : Set Γ)) ?_
        T.nodup_toList
      intro γ₁ γ₂ hne
      simpa using Set.disjoint_singleton.mpr hne
    · intro q hq
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hq
      have hγT : γ ∈ T := Finset.mem_toList.mp hγ
      simpa using Set.singleton_subset_iff.mpr hγT
    · have hsum : (centers.map fun _ : Γ × ℕ ↦ ({1} : Finset Γ).card).sum = T.card := by
        simp [centers, List.map_map, Function.comp_def]
      rw [hsum]
      exact mul_le_of_le_one_left (Nat.cast_nonneg T.card) (by linarith)

private def IrrationalCircleRot : Type := UnitAddCircle

private abbrev toCircle (x : IrrationalCircleRot) : UnitAddCircle := x
private abbrev ofCircle (x : UnitAddCircle) : IrrationalCircleRot := x

private instance instTopologicalSpaceIrrationalCircleRot :
    TopologicalSpace IrrationalCircleRot :=
  inferInstanceAs (TopologicalSpace UnitAddCircle)

private instance instMeasureSpaceIrrationalCircleRot : MeasureSpace IrrationalCircleRot :=
  inferInstanceAs (MeasureSpace UnitAddCircle)

private instance instBorelSpaceIrrationalCircleRot : BorelSpace IrrationalCircleRot :=
  inferInstanceAs (BorelSpace UnitAddCircle)

private instance instPolishSpaceIrrationalCircleRot : PolishSpace IrrationalCircleRot :=
  inferInstanceAs (PolishSpace UnitAddCircle)

private instance instStandardBorelSpaceIrrationalCircleRot :
    StandardBorelSpace IrrationalCircleRot :=
  inferInstanceAs (StandardBorelSpace UnitAddCircle)

private instance instIsProbabilityMeasureIrrationalCircleRot :
    IsProbabilityMeasure (volume : Measure IrrationalCircleRot) where
  measure_univ := UnitAddCircle.measure_univ

private def rotAngle : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)

private lemma addOrderOf_rotAngle : addOrderOf rotAngle = 0 := by
  have hirr : Irrational (Real.sqrt 2 / (1 : ℝ)) := by simpa using irrational_sqrt_two
  exact AddCircle.denseRange_zsmul_iff.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hirr)

private instance instMulActionMultiplicativeIntIrrationalCircleRot :
    MulAction (Multiplicative ℤ) IrrationalCircleRot where
  smul g x := ofCircle (Multiplicative.toAdd g • rotAngle + toCircle x)
  one_smul x := by
    change ofCircle ((0 : ℤ) • rotAngle + toCircle x) = ofCircle (toCircle x)
    rw [zero_zsmul, zero_add]
  mul_smul g₁ g₂ x := by
    change ofCircle ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) • rotAngle +
        toCircle x) =
      ofCircle (Multiplicative.toAdd g₁ • rotAngle +
        (Multiplicative.toAdd g₂ • rotAngle + toCircle x))
    rw [add_zsmul, add_assoc]

private instance instMeasurableConstSMulMultiplicativeIntIrrationalCircleRot :
    MeasurableConstSMul (Multiplicative ℤ) IrrationalCircleRot where
  measurable_const_smul g := by
    change Measurable (fun x : UnitAddCircle ↦ Multiplicative.toAdd g • rotAngle + x)
    exact measurable_const_add _

private instance instSMulInvariantMeasureMultiplicativeIntIrrationalCircleRot :
    SMulInvariantMeasure (Multiplicative ℤ) IrrationalCircleRot
      (volume : Measure IrrationalCircleRot) where
  measure_preimage_smul g s _ := by
    change (volume : Measure UnitAddCircle)
        ((fun x : UnitAddCircle ↦ Multiplicative.toAdd g • rotAngle + x) ⁻¹' s) =
      (volume : Measure UnitAddCircle) s
    exact measure_preimage_add (volume : Measure UnitAddCircle)
      (Multiplicative.toAdd g • rotAngle) s

private instance instErgodicSMulMultiplicativeIntIrrationalCircleRot :
    ErgodicSMul (Multiplicative ℤ) IrrationalCircleRot
      (volume : Measure IrrationalCircleRot) where
  aeconst_of_forall_preimage_smul_ae_eq {s} hs hinv := by
    have herg : Ergodic (rotAngle + ·) (volume : Measure UnitAddCircle) :=
      AddCircle.ergodic_add_left.mpr addOrderOf_rotAngle
    have h1 : (rotAngle + ·) ⁻¹' (s : Set UnitAddCircle) =ᵐ[volume]
        (s : Set UnitAddCircle) := by
      have hsmul :
          (fun x : IrrationalCircleRot ↦ (Multiplicative.ofAdd 1 : Multiplicative ℤ) • x) =
            (fun x : IrrationalCircleRot ↦ ofCircle (rotAngle + toCircle x)) := by
        funext x
        change ofCircle ((1 : ℤ) • rotAngle + toCircle x) = ofCircle (rotAngle + toCircle x)
        rw [one_zsmul]
      exact hsmul ▸ hinv (Multiplicative.ofAdd 1)
    exact herg.aeconst_set hs.nullMeasurableSet h1

private lemma free_smul_irrationalCircleRot
    (g : Multiplicative ℤ) (x : IrrationalCircleRot) (h : g • x = x) : g = 1 := by
  have hadd : Multiplicative.toAdd g • rotAngle + toCircle x = toCircle x := h
  have hzsmul : Multiplicative.toAdd g • rotAngle = 0 := by
    simpa using congrArg (· - toCircle x) hadd
  have hnotfin : ¬ IsOfFinAddOrder rotAngle := addOrderOf_eq_zero_iff.mp addOrderOf_rotAngle
  by_contra hne
  have htoAdd : Multiplicative.toAdd g ≠ 0 := fun hz ↦ hne (Multiplicative.toAdd.injective hz)
  exact hnotfin (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨Multiplicative.toAdd g, htoAdd, hzsmul⟩)

private def irrationalCircleTestFn : IrrationalCircleRot → ℝ :=
  fun x ↦ (Metric.ball (0 : UnitAddCircle) (1 / 4)).indicator (fun _ ↦ (1 : ℝ)) (toCircle x)

private lemma memLp_top_irrationalCircleTestFn :
    MemLp irrationalCircleTestFn ⊤ (volume : Measure IrrationalCircleRot) := by
  change MemLp ((Metric.ball (0 : UnitAddCircle) (1 / 4)).indicator fun _ ↦ (1 : ℝ))
    ⊤ (volume : Measure UnitAddCircle)
  exact memLp_indicator_const ⊤ Metric.isOpen_ball.measurableSet.nullMeasurableSet
    (1 : ℝ) (Or.inr (by simp))

private lemma integral_irrationalCircleTestFn :
    ∫ y, irrationalCircleTestFn y ∂(volume : Measure IrrationalCircleRot) = 1 / 2 := by
  change ∫ y : UnitAddCircle,
      (Metric.ball (0 : UnitAddCircle) (1 / 4)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume = 1 / 2
  rw [integral_indicator_const (1 : ℝ) Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
    measureReal_def, measure_congr AddCircle.closedBall_ae_eq_ball.symm,
    AddCircle.volume_closedBall]
  have hmin : min (1 : ℝ) (2 * (1 / 4)) = 1 / 2 := by norm_num
  rw [hmin, ENNReal.toReal_ofReal (by norm_num)]

private lemma not_tendsto_orbitAvg_irrationalCircleTestFn (x : IrrationalCircleRot) :
    ¬ Tendsto
      (fun _ : ℕ ↦ orbitAvg irrationalCircleTestFn ({1} : Finset (Multiplicative ℤ)) x)
      atTop (𝓝 (∫ y, irrationalCircleTestFn y ∂(volume : Measure IrrationalCircleRot))) := by
  rw [integral_irrationalCircleTestFn]
  simp only [orbitAvg_singleton, one_smul, tendsto_const_nhds_iff]
  unfold irrationalCircleTestFn
  by_cases hx : toCircle x ∈ Metric.ball (0 : UnitAddCircle) (1 / 4)
  · rw [Set.indicator_of_mem hx]
    norm_num
  · rw [Set.indicator_of_notMem hx]
    norm_num

/-- **Standard Borel counterexample without asymptotic invariance**: there exist a countable
infinite discrete amenable group $\Gamma$, a standard Borel probability space $(X, \mu)$ with a
free, measurable, measure-preserving, ergodic action of $\Gamma$, a sequence $F : \mathbb{N} \to
\mathrm{Finset}\,\Gamma$ of nonempty finite sets along which *every* action on a probability space
has `HasTilingProperty` (in particular `HasTilingProperty μ F`), and a bounded integrable function
$f \in L^\infty(\mu) \subseteq L^1(\mu)$ whose orbit averages $A_f[F_n \cdot x]$ fail to converge to
$\int_X f\,d\mu$ at every point (hence fail to converge almost everywhere). -/
theorem exists_counterexample_tserunyan_without_folner :
    ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Countable Γ) (_ : Infinite Γ),
      IsDiscreteAmenable Γ ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
        (_ : BorelSpace X) (_ : PolishSpace X) (_ : StandardBorelSpace X)
        (μ : Measure X) (_ : IsProbabilityMeasure μ)
        (_ : MulAction Γ X) (_ : MeasurableConstSMul Γ X)
        (_ : SMulInvariantMeasure Γ X μ) (_ : ErgodicSMul Γ X μ)
        (F : ℕ → Finset Γ),
        (∀ (g : Γ) (x : X), g • x = x → g = 1) ∧
        (∀ n, (F n).Nonempty) ∧
        (∀ (Y : Type) [MeasurableSpace Y] [MulAction Γ Y]
          (ν : Measure Y) [IsProbabilityMeasure ν], HasTilingProperty ν F) ∧
        HasTilingProperty μ F ∧
        ∃ f : X → ℝ, MemLp f ⊤ μ ∧ Integrable f μ ∧
          (∀ x : X, ¬ Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ))) ∧
          ¬ (∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ))) := by
  have hcount : Countable (Multiplicative ℤ) :=
    Countable.of_equiv ℤ Multiplicative.ofAdd
  have hinf : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  have hamen : IsDiscreteAmenable (Multiplicative ℤ) := by
    let _ : Countable (Multiplicative ℤ) := hcount
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    have _ : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    have _ : IsTopologicalGroup (Multiplicative ℤ) := {}
    exact isDiscreteAmenable_iff_amenable.mpr inferInstance
  refine ⟨Multiplicative ℤ, inferInstance, hcount, hinf, hamen,
    IrrationalCircleRot, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (volume : Measure IrrationalCircleRot), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun _ ↦ ({1} : Finset (Multiplicative ℤ)),
    free_smul_irrationalCircleRot, fun _ ↦ Finset.singleton_nonempty 1,
    fun Y _ _ ν _ ↦ hasTilingProperty_const_singleton_one ν,
    hasTilingProperty_const_singleton_one _,
    irrationalCircleTestFn, memLp_top_irrationalCircleTestFn,
    memLp_top_irrationalCircleTestFn.integrable le_top,
    not_tendsto_orbitAvg_irrationalCircleTestFn, ?_⟩
  intro hae
  obtain ⟨x, hx⟩ := hae.exists
  exact not_tendsto_orbitAvg_irrationalCircleTestFn x hx

end CounterexampleWithoutFolner

end Papers.arxiv_1904_10031
