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

public import Papers.arxiv_1904_10031.Hochman
public import Papers.arxiv_1904_10031.TempelmanTiling
public import Papers.arxiv_1904_10031.Tserunyan

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The Pointwise Ergodic Theorem Along Increasing Tempelman Følner Sequences

Formalization of the main pointwise ergodic theorem, the single-scale Vitali weak-type $(1, 1)$
maximal inequality, almost-everywhere $\Gamma$-invariance of upper and lower orbit averages, and
rank-$2$ torus witnesses and counterexamples for Boretsky and Zomback, *A tiling property for
actions of amenable groups along Tempelman Følner sequences* (`arXiv:1904.10031v4`), proved under
standard Lean axioms.

## Main declarations

- **Single-scale Vitali weak-type $(1, 1)$ maximal inequality**:
  `Papers.arxiv_1904_10031.orbitAvg_maximal_ineq_of_isIncreasingTempelmanFolnerSeq`: proves
  $\mu\{x \mid \exists n \ge N_0,\; \lambda < A_{|f|}[F_n \cdot x]\} \le (C / \lambda) \|f\|_{L^1}$
  from `vitali_covering_group` and Calderón transference.
- **Almost-everywhere $\Gamma$-invariance of upper and lower orbit averages**:
  `Papers.arxiv_1904_10031.limsup_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq` and
  `Papers.arxiv_1904_10031.liminf_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq`, proved
  via Hilbert-space $L^2(\mu)$ Koopman orthogonal decomposition, left-Følner coboundary decay, and
  the single-scale Vitali maximal inequality.
- **Pointwise ergodic theorem and finite-rank abelian synthesis**:
  - `Papers.arxiv_1904_10031.ergodicSMul_iff_tendsto_orbitAvg_of_isIncreasingTempelmanFolnerSeq`:
    combines `hasTilingProperty_of_isIncreasingTempelmanFolnerSeq` with Tserunyan's reduction
    `ergodicSMul_iff_tendsto_orbitAvg_of_hasTilingProperty`.
  - `Papers.arxiv_1904_10031` theorem
    `exists_isIncreasingTempelmanFolnerSeq_and_ergodic_iff_of_freeAbelianRank_lt_top`:
    combines Hochman's theorem with the pointwise ergodic characterization.
- **Subgroup pullback tiling transfer, rank-$2$ torus witness, and growing-tile counterexample**:
  - `Papers.arxiv_1904_10031.hasTilingProperty_map_of_injective`.
  - `Papers.arxiv_1904_10031.exists_rank_two_tempelman_tiling_ergodic_witness`.
  - `Papers.arxiv_1904_10031.exists_counterexample_tserunyan_growing_without_folner`.

## Source correspondence

- `main.tex`, Section 1 (Theorem 2, lines 216–220 and 227), Section 2 (Theorem 3, lines 252–256),
  Section 3 (Theorem 4, lines 262–271), and Section 4 (line 326 and Figure 1, lines 391–399).

## Formalization notes

In Section 3 (Theorem 4, line 271) of `arXiv:1904.10031v4`, Tserunyan's reduction invokes
$\Gamma$-invariance of $f^*(x) := \limsup_{n \to \infty} A_f[F_n \cdot x]$ assuming only
`HasTilingProperty`. Strengthening `exists_counterexample_tserunyan_without_folner` (`F_n = {1}`),
`exists_counterexample_tserunyan_growing_without_folner` constructs a strictly growing increasing
sequence on $\mathbb{Z}^2$ with $1 \in F_n$, $|F_n| = 2n + 1 \to \infty$, Tempelman constant at
most $2$, and universal `HasTilingProperty` on $\mathbb{Z}^2$ whose orbit averages fail to converge
almost everywhere for an $L^\infty$ observable under a free ergodic action on
$(\mathbb{R}/\mathbb{Z})^2$. For increasing Tempelman Følner sequences in Theorem 2,
`limsup_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq` establishes the needed
almost-everywhere $\Gamma$-invariance unconditionally for all $f \in L^1(X, \mu)$.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_1904_10031

/-! ### 1. Single-Scale Vitali Weak-Type $(1, 1)$ Maximal Ergodic Inequality -/

section MaximalInequality

private lemma abs_orbitAvg_le {Γ X : Type*} [SMul Γ X] (f : X → ℝ) (S : Finset Γ) (x : X) :
    |orbitAvg f S x| ≤ orbitAvg (fun y ↦ |f y|) S x := by
  rw [orbitAvg_def, orbitAvg_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma sum_list_disjoint_finset_le {α β : Type*}
    (L : List α) (t : α → Finset β) (D : Finset β) {φ : β → ℝ}
    (hφ : ∀ b ∈ D, 0 ≤ φ b) (hdisj : (L.map t).Pairwise Disjoint) (hsub : ∀ a ∈ L, t a ⊆ D) :
    (L.map fun a ↦ ∑ b ∈ t a, φ b).sum ≤ ∑ b ∈ D, φ b := by
  classical
  induction L generalizing D with
  | nil => simpa using Finset.sum_nonneg hφ
  | cons a tl ih =>
    obtain ⟨hatl, htl_disj⟩ := List.pairwise_cons.mp hdisj
    have haD : t a ⊆ D := hsub a List.mem_cons_self
    have htl_sub : ∀ a' ∈ tl, t a' ⊆ D \ t a := fun a' ha' x hx ↦
      Finset.mem_sdiff.mpr ⟨hsub a' (List.mem_cons_of_mem _ ha') hx,
        Finset.disjoint_right.mp (hatl (t a') (List.mem_map_of_mem ha')) hx⟩
    have hih := ih (D \ t a) (fun b hb ↦ hφ b (Finset.sdiff_subset hb)) htl_disj htl_sub
    have hsplit : (∑ b ∈ t a, φ b) + ∑ b ∈ D \ t a, φ b = ∑ b ∈ D, φ b := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset haD]
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma tendsto_finset_sum_zero' {α : Type*} (A : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ A, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ A, f a n) atTop (𝓝 0) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a B)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma measureReal_maximal_trunc_le
    {Γ X : Type*} [Group Γ] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    {N₀ M : ℕ} (hNM : N₀ ≤ M) (h1 : ∀ n ≥ N₀, (1 : Γ) ∈ F n)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y) (hg_int : Integrable g μ)
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {x : X | ∃ n ∈ Finset.Icc N₀ M, lam < orbitAvg g (F n) x} ≤
      ((tempelmanConstant F : ℝ) / lam) * ∫ y, g y ∂μ := by
  classical
  let E_M : Set X := {x : X | ∃ n ∈ Finset.Icc N₀ M, lam < orbitAvg g (F n) x}
  have hE_meas : MeasurableSet E_M := by
    have hE_eq : E_M = ⋃ n ∈ Finset.Icc N₀ M, {x : X | lam < orbitAvg g (F n) x} := by
      ext x; simp [E_M]
    rw [hE_eq]
    exact MeasurableSet.biUnion (Finset.Icc N₀ M).countable_toSet fun n _ ↦
      measurableSet_lt measurable_const (measurable_orbitAvg hg_meas (F n))
  let C : ℕ := tempelmanConstant F
  let D : ℕ → Finset Γ := fun K ↦ ((F M).product (F K)).image fun p ↦ p.1 * p.2
  have hK_bound : ∀ K ≥ M,
      μ.real E_M ≤ ((C : ℝ) / lam) * (((D K).card : ℝ) / ((F K).card : ℝ)) * ∫ y, g y ∂μ := by
    intro K hMK
    have h1K : (1 : Γ) ∈ F K := h1 K (hNM.trans hMK)
    have hFK_ne : (F K).Nonempty := ⟨1, h1K⟩
    have hFK_pos : (0 : ℝ) < ((F K).card : ℝ) := Nat.cast_pos.mpr hFK_ne.card_pos
    have hDK_ne : (D K).Nonempty :=
      ⟨1, Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨h1 M hNM, h1K⟩, one_mul 1⟩⟩
    have hDK_pos : (0 : ℝ) < ((D K).card : ℝ) := Nat.cast_pos.mpr hDK_ne.card_pos
    let indE : X → ℝ := E_M.indicator 1
    have hindE_int : Integrable indE μ := (integrable_const (1 : ℝ)).indicator hE_meas
    have hpt : ∀ x : X, lam * (((F K).card : ℝ) * orbitAvg indE (F K) x) ≤
        (C : ℝ) * (((D K).card : ℝ) * orbitAvg g (D K) x) := fun x ↦ by
      let S_x : Finset Γ := (F K).filter fun γ ↦ γ • x ∈ E_M
      let l_x : Γ → ℕ := fun γ ↦
        if h : ∃ n ∈ Finset.Icc N₀ M, lam < orbitAvg g (F n) (γ • x) then
          Classical.choose h
        else N₀
      have hl_spec : ∀ {γ : Γ}, γ ∈ S_x →
          N₀ ≤ l_x γ ∧ l_x γ ≤ M ∧ lam < orbitAvg g (F (l_x γ)) (γ • x) := fun {γ} hγ ↦ by
        have hex := (Finset.mem_filter.mp hγ).2
        have hl_eq : l_x γ = Classical.choose hex := dite_eq_left_of_eq_true (eq_true hex)
        obtain ⟨hIcc, hgt⟩ := Classical.choose_spec hex
        rw [hl_eq]
        exact ⟨(Finset.mem_Icc.mp hIcc).1, (Finset.mem_Icc.mp hIcc).2, hgt⟩
      have hone_x : ∀ γ ∈ S_x, (1 : Γ) ∈ F (l_x γ) := fun γ hγ ↦ h1 (l_x γ) (hl_spec hγ).1
      obtain ⟨centers, -, hmemS, hdisj_set, hncard_eq, hvit, -⟩ :=
        vitali_covering_group hF l_x S_x hone_x
      have hSx_le : S_x.card ≤ C * (centers.map fun γ ↦ (F (l_x γ)).card).sum := by
        have hfin_u : ((S_x : Set Γ) ∪
            ⋃ γ ∈ centers, (F (l_x γ) : Set Γ) * ({γ} : Set Γ)).Finite :=
          S_x.finite_toSet.union <| centers.finite_toSet.biUnion fun γ _ ↦
            (F (l_x γ)).finite_toSet.mul (Set.finite_singleton γ)
        calc
          S_x.card = (S_x : Set Γ).ncard := (Set.ncard_coe_finset S_x).symm
          _ ≤ ((S_x : Set Γ) ∪ ⋃ γ ∈ centers, (F (l_x γ) : Set Γ) * ({γ} : Set Γ)).ncard :=
            Set.ncard_le_ncard Set.subset_union_left hfin_u
          _ ≤ C * (centers.map fun γ ↦ (F (l_x γ)).card).sum := hncard_eq ▸ hvit
      let tileFin : Γ → Finset Γ := fun γ ↦ (F (l_x γ)).map ⟨(· * γ), mul_left_injective γ⟩
      have htile_coe : ∀ γ : Γ, (tileFin γ : Set Γ) = (F (l_x γ) : Set Γ) * ({γ} : Set Γ) :=
        fun γ ↦ Set.ext fun _ ↦ ⟨fun h ↦ let ⟨a, ha, heq⟩ := Finset.mem_map.mp h
          ⟨a, ha, γ, rfl, heq⟩, fun ⟨a, ha, _, hy, heq⟩ ↦
          Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, (Set.mem_singleton_iff.mp hy) ▸ heq⟩)⟩
      have hdisj_fin : (centers.map tileFin).Pairwise Disjoint :=
        (List.pairwise_map.mp hdisj_set).imp
          (fun h ↦ by rwa [← Finset.disjoint_coe, htile_coe, htile_coe]) |> List.pairwise_map.mpr
      have hsub_DK : ∀ γ ∈ centers, tileFin γ ⊆ D K := fun γ hγ u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
        have hγS := hmemS γ hγ
        exact Finset.mem_image.mpr ⟨(a, γ), Finset.mem_product.mpr
          ⟨hF.isIncreasingFolnerSeq.monotone (hl_spec hγS).2.1 ha,
           (Finset.mem_filter.mp hγS).1⟩, rfl⟩
      have htile_sum_ge : ∀ γ ∈ centers,
          lam * ((F (l_x γ)).card : ℝ) ≤ ∑ u ∈ tileFin γ, g (u • x) := fun γ hγ ↦ by
        have hγS := hmemS γ hγ
        have hgt := (hl_spec hγS).2.2
        rw [orbitAvg_def] at hgt
        have hcard_pos : (0 : ℝ) < ((F (l_x γ)).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, hone_x γ hγS⟩)
        have hmul := (mul_lt_mul_of_pos_left hgt hcard_pos).le
        rw [mul_inv_cancel_left₀ hcard_pos.ne', mul_comm ((F (l_x γ)).card : ℝ) lam] at hmul
        exact hmul.trans_eq (by simp [tileFin, mul_smul])
      have hlist_le : ∀ (L : List Γ), (∀ γ ∈ L, γ ∈ centers) →
          lam * ((L.map fun γ ↦ (F (l_x γ)).card).sum : ℝ) ≤
            (L.map fun γ ↦ ∑ u ∈ tileFin γ, g (u • x)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons a tl ih =>
          have ha_le := htile_sum_ge a (hL a List.mem_cons_self)
          have htl_le := ih fun b hb ↦ hL b (List.mem_cons_of_mem _ hb)
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]; linarith
      have hsum_DK := sum_list_disjoint_finset_le centers tileFin (D K)
        (fun u _ ↦ hg_nonneg (u • x)) hdisj_fin hsub_DK
      have hLHS_eq : ((F K).card : ℝ) * orbitAvg indE (F K) x = (S_x.card : ℝ) := by
        rw [orbitAvg_def, mul_inv_cancel_left₀ hFK_pos.ne']
        simp [S_x, indE, Set.indicator_apply, Finset.sum_boole]
      have hRHS_eq : ((D K).card : ℝ) * orbitAvg g (D K) x = ∑ u ∈ D K, g (u • x) := by
        rw [orbitAvg_def, mul_inv_cancel_left₀ hDK_pos.ne']
      have hSx_real : (S_x.card : ℝ) ≤
          (C : ℝ) * ((centers.map fun γ ↦ (F (l_x γ)).card).sum : ℝ) := by exact_mod_cast hSx_le
      rw [hLHS_eq, hRHS_eq]
      calc
        lam * (S_x.card : ℝ)
            ≤ (C : ℝ) * (lam * ((centers.map fun γ ↦ (F (l_x γ)).card).sum : ℝ)) := by
          nlinarith [hlam.le]
        _ ≤ (C : ℝ) * (centers.map fun γ ↦ ∑ u ∈ tileFin γ, g (u • x)).sum :=
          mul_le_mul_of_nonneg_left (hlist_le centers fun _ h ↦ h) (Nat.cast_nonneg C)
        _ ≤ (C : ℝ) * ∑ u ∈ D K, g (u • x) :=
          mul_le_mul_of_nonneg_left hsum_DK (Nat.cast_nonneg C)
    have hint_mono := integral_mono
      ((integrable_orbitAvg hindE_int (F K)).const_mul ((F K).card : ℝ) |>.const_mul lam)
      ((integrable_orbitAvg hg_int (D K)).const_mul ((D K).card : ℝ) |>.const_mul (C : ℝ)) hpt
    rw [integral_const_mul, integral_const_mul, integral_orbitAvg hFK_ne hindE_int,
      integral_indicator_one hE_meas, integral_const_mul, integral_const_mul,
      integral_orbitAvg hDK_ne hg_int] at hint_mono
    have hdiv : μ.real E_M ≤
        ((C : ℝ) * (((D K).card : ℝ) * ∫ y, g y ∂μ)) / (lam * ((F K).card : ℝ)) :=
      (le_div_iff₀ (mul_pos hlam hFK_pos)).mpr (by linarith)
    exact hdiv.trans_eq (by field_simp [hlam.ne', hFK_pos.ne'])
  have hDK_ratio_le : ∀ K ≥ M, ((D K).card : ℝ) / ((F K).card : ℝ) ≤
      1 + ∑ h ∈ F M, (((h • F K) ∆ F K).card : ℝ) / ((F K).card : ℝ) := fun K hMK ↦ by
    have hFK_pos : (0 : ℝ) < ((F K).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1 K (hNM.trans hMK)⟩)
    have hsub : D K ⊆ F K ∪ (F M).biUnion fun h ↦ (h • F K) ∆ F K := fun u hu ↦ by
      obtain ⟨⟨h, b⟩, hhb, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hh, hb⟩ := Finset.mem_product.mp hhb
      by_cases hmem : h * b ∈ F K
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨h, hh,
          Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨b, hb, rfl⟩, hmem⟩)⟩
    have hcard_le : (D K).card ≤ (F K).card + ∑ h ∈ F M, ((h • F K) ∆ F K).card :=
      (Finset.card_le_card hsub).trans <|
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hcast : ((D K).card : ℝ) ≤
        ((F K).card : ℝ) + ∑ h ∈ F M, (((h • F K) ∆ F K).card : ℝ) := by exact_mod_cast hcard_le
    refine (div_le_div_of_nonneg_right hcast hFK_pos.le).trans_eq ?_
    rw [add_div, div_self hFK_pos.ne', Finset.sum_div]
  have hsum_zero : Tendsto
      (fun K ↦ ∑ h ∈ F M, (((h • F K) ∆ F K).card : ℝ) / ((F K).card : ℝ)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero' (F M) _ fun h _ ↦
      hF.isIncreasingFolnerSeq.isFolnerSeq.tendsto_card_smul_symmDiff_div h
  have hRHS_lim : Tendsto
      (fun K ↦ ((C : ℝ) / lam) *
        (1 + ∑ h ∈ F M, (((h • F K) ∆ F K).card : ℝ) / ((F K).card : ℝ)) * ∫ y, g y ∂μ)
      atTop (𝓝 (((C : ℝ) / lam) * ∫ y, g y ∂μ)) := by
    have h1_lim := (tendsto_const_nhds (x := (1 : ℝ))).add hsum_zero
    simpa using (h1_lim.const_mul ((C : ℝ) / lam)).mul_const (∫ y, g y ∂μ)
  refine ge_of_tendsto hRHS_lim ?_
  filter_upwards [eventually_ge_atTop M] with K hMK
  exact (hK_bound K hMK).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hDK_ratio_le K hMK) (div_nonneg (Nat.cast_nonneg C) hlam.le))
    (integral_nonneg hg_nonneg)

/-- **Single-scale Vitali weak-type $(1, 1)$ maximal ergodic inequality**: for any
probability-measure-preserving action of $\Gamma$ on $(X, \mu)$, any increasing Tempelman Følner
sequence $(F_n)_{n \in \mathbb{N}}$ with $1 \in F_n$ for all $n \ge N_0$, any $f \in L^1(\mu)$,
and any threshold $\lambda > 0$,
$$\mu\bigl(\{x \in X \mid \exists n \ge N_0,\; \lambda < A_{|f|}[F_n \cdot x]\}\bigr)
  \le \frac{C}{\lambda} \int_X |f(y)|\,d\mu(y),$$
where $C = \mathrm{tempelmanConstant}(F)$. -/
theorem orbitAvg_maximal_ineq_of_isIncreasingTempelmanFolnerSeq
    {Γ X : Type*} [Group Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    {N₀ : ℕ} (h1 : ∀ n ≥ N₀, (1 : Γ) ∈ F n)
    {f : X → ℝ} (hf : Integrable f μ) {lam : ℝ} (hlam : 0 < lam) :
    μ.real {x : X | ∃ n ≥ N₀, lam < orbitAvg (fun y ↦ |f y|) (F n) x} ≤
      ((tempelmanConstant F : ℝ) / lam) * ∫ y, |f y| ∂μ := by
  have _ : Countable Γ := hF.isIncreasingFolnerSeq.isFolnerSeq.countable
  let f₁ : X → ℝ := hf.aestronglyMeasurable.mk f
  have hf₁_meas : Measurable f₁ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₁_ae : f =ᵐ[μ] f₁ := hf.aestronglyMeasurable.ae_eq_mk
  let g₀ : X → ℝ := fun y ↦ |f y|
  let g : X → ℝ := fun y ↦ |f₁ y|
  have hg_meas : Measurable g := continuous_abs.measurable.comp hf₁_meas
  have hg₀_ae : g₀ =ᵐ[μ] g := hf₁_ae.mono fun _ h ↦ by simp [g₀, g, h]
  have hg_int : Integrable g μ := hf.abs.congr hg₀_ae
  have horb_ae : ∀ᵐ x ∂μ, ∀ γ : Γ, g₀ (γ • x) = g (γ • x) :=
    ae_all_iff.mpr fun γ ↦ (measurePreserving_smul γ μ).quasiMeasurePreserving.ae_eq_comp hg₀_ae
  have hset_ae : {x : X | ∃ n ≥ N₀, lam < orbitAvg g₀ (F n) x} =ᵐ[μ]
      {x : X | ∃ n ≥ N₀, lam < orbitAvg g (F n) x} := by
    filter_upwards [horb_ae] with x hx
    have horb_n : ∀ n : ℕ, orbitAvg g₀ (F n) x = orbitAvg g (F n) x := fun n ↦ by
      rw [orbitAvg_def, orbitAvg_def]
      exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ hx γ)
    exact ⟨fun ⟨n, hn, hlt⟩ ↦ ⟨n, hn, horb_n n ▸ hlt⟩,
      fun ⟨n, hn, hlt⟩ ↦ ⟨n, hn, (horb_n n).symm ▸ hlt⟩⟩
  rw [measureReal_congr hset_ae, integral_congr_ae hg₀_ae]
  let A : ℕ → Set X := fun m ↦ {x : X | ∃ n ∈ Finset.Icc N₀ (N₀ + m), lam < orbitAvg g (F n) x}
  have hA_mono : Monotone A := fun m₁ m₂ hm x ⟨n, hn, hlt⟩ ↦
    ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.add_le_add_left hm N₀)⟩, hlt⟩
  have hA_union : (⋃ m, A m) = {x : X | ∃ n ≥ N₀, lam < orbitAvg g (F n) x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A, Finset.mem_Icc]
    exact ⟨fun ⟨_, n, ⟨hlo, _⟩, hlt⟩ ↦ ⟨n, hlo, hlt⟩,
      fun ⟨n, hlo, hlt⟩ ↦ ⟨n - N₀, n, ⟨hlo, by omega⟩, hlt⟩⟩
  have htend_real : Tendsto (fun m ↦ μ.real (A m)) atTop (𝓝 (μ.real (⋃ m, A m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ m, A m))).comp
      (tendsto_measure_iUnion_atTop hA_mono)
  rw [← hA_union]
  exact le_of_tendsto' htend_real fun m ↦
    measureReal_maximal_trunc_le hF (Nat.le_add_right N₀ m) h1 hg_meas (fun _ ↦ abs_nonneg _)
      hg_int hlam

end MaximalInequality

/-! ### 2. Almost-Everywhere $\Gamma$-Invariance of `limsup` and `liminf` -/

section AsymptoticInvariance

private def koopmanOp {Γ X : Type*} [MeasurableSpace X] [SMul Γ X] [MeasurableConstSMul Γ X]
    (μ : Measure X) [SMulInvariantMeasure Γ X μ] (g : Γ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g μ)

private def coboundarySubmodule (Γ X : Type*) [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    [MeasurableConstSMul Γ X] (μ : Measure X) [SMulInvariantMeasure Γ X μ] :
    ClosedSubmodule ℝ (Lp ℝ 2 μ) :=
  ⟨(Submodule.span ℝ {x : Lp ℝ 2 μ |
    ∃ (g : Γ) (ψ : Lp ℝ 2 μ), x = ψ - koopmanOp μ g ψ}).topologicalClosure, isClosed_closure⟩

private lemma koopmanOp_coeFn {Γ X : Type*} [MeasurableSpace X] [SMul Γ X]
    [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    (g : Γ) (v : Lp ℝ 2 μ) :
    (koopmanOp μ g v : X → ℝ) =ᵐ[μ] fun x ↦ (v : X → ℝ) (g • x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g μ)

private lemma koopmanOp_comp {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    (g₁ g₂ : Γ) (v : Lp ℝ 2 μ) :
    koopmanOp μ g₁ (koopmanOp μ g₂ v) = koopmanOp μ (g₂ * g₁) v := by
  apply Lp.ext
  have h1 := koopmanOp_coeFn g₁ (koopmanOp μ g₂ v)
  have h2 : (fun x ↦ (koopmanOp μ g₂ v : X → ℝ) (g₁ • x)) =ᵐ[μ]
      fun x ↦ (v : X → ℝ) (g₂ • (g₁ • x)) :=
    (measurePreserving_smul g₁ μ).quasiMeasurePreserving.ae_eq_comp (koopmanOp_coeFn g₂ v)
  have h3 : (fun x ↦ (v : X → ℝ) (g₂ • (g₁ • x))) =ᵐ[μ]
      fun x ↦ (v : X → ℝ) ((g₂ * g₁) • x) := ae_of_all _ fun x ↦ by simp [mul_smul]
  exact h1.trans (h2.trans (h3.trans (koopmanOp_coeFn (g₂ * g₁) v).symm))

private lemma koopmanOp_one {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
    [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    (v : Lp ℝ 2 μ) : koopmanOp μ (1 : Γ) v = v := by
  apply Lp.ext
  exact (koopmanOp_coeFn (1 : Γ) v).trans (ae_of_all _ fun x ↦ by simp)

private lemma koopmanOp_eq_self_of_mem_orthogonal {Γ X : Type*} [Group Γ] [MeasurableSpace X]
    [MulAction Γ X] [MeasurableConstSMul Γ X] {μ : Measure X} [SMulInvariantMeasure Γ X μ]
    {f₀ : Lp ℝ 2 μ} (hf₀ : f₀ ∈ (coboundarySubmodule Γ X μ : Submodule ℝ (Lp ℝ 2 μ))ᗮ)
    (g : Γ) : koopmanOp μ g f₀ = f₀ := by
  let ψ : Lp ℝ 2 μ := koopmanOp μ g f₀ - f₀
  have hcob : koopmanOp μ g⁻¹ ψ - ψ ∈ (coboundarySubmodule Γ X μ : Submodule ℝ (Lp ℝ 2 μ)) := by
    have hmem : ψ - koopmanOp μ g⁻¹ ψ ∈ (coboundarySubmodule Γ X μ : Submodule ℝ (Lp ℝ 2 μ)) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g⁻¹, ψ, rfl⟩)
    simpa only [neg_sub] using (coboundarySubmodule Γ X μ).neg_mem hmem
  have horth : inner ℝ f₀ (koopmanOp μ g⁻¹ ψ - ψ) = 0 :=
    (real_inner_comm _ _).trans (hf₀ _ hcob)
  have hadj : inner ℝ (koopmanOp μ g f₀) ψ = inner ℝ f₀ (koopmanOp μ g⁻¹ ψ) := by
    calc inner ℝ (koopmanOp μ g f₀) ψ
        = inner ℝ (koopmanOp μ g f₀) (koopmanOp μ g (koopmanOp μ g⁻¹ ψ)) := by
          rw [koopmanOp_comp, inv_mul_cancel, koopmanOp_one]
      _ = inner ℝ f₀ (koopmanOp μ g⁻¹ ψ) := (koopmanOp μ g).inner_map_map f₀ (koopmanOp μ g⁻¹ ψ)
  have hzero : inner ℝ ψ ψ = 0 := by
    rw [show inner ℝ ψ ψ = inner ℝ (koopmanOp μ g f₀ - f₀) ψ from rfl,
      inner_sub_left, hadj, ← inner_sub_right, horth]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma abs_orbitAvg_coboundary_le {Γ X : Type*} [Group Γ] [MulAction Γ X]
    {s : X → ℝ} {B : ℝ} (hs : ∀ z, |s z| ≤ B) (h : Γ) (S : Finset Γ) (y : X) :
    have := Classical.decEq Γ
    |orbitAvg (fun z ↦ s z - s (h • z)) S y| ≤
      B * ((((h • S) ∆ S).card : ℝ) / (S.card : ℝ)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let A : Finset Γ := h • S
  have hsum_A : ∑ γ ∈ S, s (h • (γ • y)) = ∑ η ∈ A, s (η • y) :=
    (Finset.sum_congr rfl fun γ _ ↦ by rw [mul_smul]).trans
      (Finset.sum_image (g := (h * ·)) fun _ _ _ _ hab ↦ mul_right_injective h hab).symm
  have hdiff_sum : (∑ γ ∈ S, (s (γ • y) - s (h • (γ • y)))) =
      (∑ η ∈ S \ A, s (η • y)) - (∑ η ∈ A \ S, s (η • y)) := by
    rw [Finset.sum_sub_distrib, hsum_A]
    have hS' : ∑ η ∈ S, s (η • y) = (∑ η ∈ S \ A, s (η • y)) + ∑ η ∈ A ∩ S, s (η • y) := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S A),
        Finset.sdiff_union_inter]
    have hA' : ∑ η ∈ A, s (η • y) = (∑ η ∈ A \ S, s (η • y)) + ∑ η ∈ A ∩ S, s (η • y) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
    linarith
  have hpart_le : ∀ U : Finset Γ, |∑ η ∈ U, s (η • y)| ≤ (U.card : ℝ) * B := fun U ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun η _ ↦ hs (η • y)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have habs_sum : |∑ γ ∈ S, (s (γ • y) - s (h • (γ • y)))| ≤ B * ((A ∆ S).card : ℝ) := by
    rw [hdiff_sum]
    have h1 := (abs_sub (∑ η ∈ S \ A, s (η • y)) (∑ η ∈ A \ S, s (η • y))).trans
      (add_le_add (hpart_le (S \ A)) (hpart_le (A \ S)))
    have hcard : ((A ∆ S).card : ℝ) = ((A \ S).card : ℝ) + ((S \ A).card : ℝ) := by
      exact_mod_cast (Finset.symmDiff_def A S ▸
        Finset.card_union_of_disjoint (s := A \ S) (t := S \ A) disjoint_sdiff_sdiff)
    have hmul_B : ((S \ A).card : ℝ) * B + ((A \ S).card : ℝ) * B = B * ((A ∆ S).card : ℝ) := by
      rw [hcard]; ring
    linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [orbitAvg_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
  exact (mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hSpos.le)).trans_eq (by ring)

private lemma exists_coboundary_fn_dist_lt
    {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsFolnerSeq F)
    {w₂ : Lp ℝ 2 μ} (hw₂ : w₂ ∈ (coboundarySubmodule Γ X μ : Submodule ℝ (Lp ℝ 2 μ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : X → ℝ) (hw : MemLp w 2 μ),
      Measurable w ∧
      (∀ y : X, Tendsto (fun n ↦ orbitAvg w (F n) y) atTop (𝓝 0)) ∧
      ‖w₂ - hw.toLp w‖ < δ := by
  classical
  have hw' : w₂ ∈ closure (Submodule.span ℝ {x : Lp ℝ 2 μ |
      ∃ (g : Γ) (ψ : Lp ℝ 2 μ), x = ψ - koopmanOp μ g ψ} : Set (Lp ℝ 2 μ)) := hw₂
  rw [Metric.mem_closure_iff] at hw'
  obtain ⟨v, hv_span, hdist⟩ := hw' (δ / 2) (by positivity)
  have hspan : ∀ u ∈ Submodule.span ℝ {x : Lp ℝ 2 μ |
      ∃ (g : Γ) (ψ : Lp ℝ 2 μ), x = ψ - koopmanOp μ g ψ},
      ∀ η : ℝ, 0 < η → ∃ (w : X → ℝ) (hw : MemLp w 2 μ),
        Measurable w ∧ (∀ y : X, Tendsto (fun n ↦ orbitAvg w (F n) y) atTop (𝓝 0)) ∧
        ‖u - hw.toLp w‖ < η := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      intro η hη
      rcases hx with ⟨g, ψ, rfl⟩
      have hdense : Dense (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) :=
        Lp.simpleFunc.dense (by norm_num)
      obtain ⟨y, hdist_y, ⟨s, hs⟩⟩ := Metric.dense_iff.mp hdense ψ (η / 2) (by positivity)
      have hs_lp : MemLp s 2 μ := s.memLp_of_isFiniteMeasure 2 μ
      have hy_eq : y = hs_lp.toLp s := Lp.ext <|
        hs ▸ (AEEqFun.coeFn_mk s s.aestronglyMeasurable).trans hs_lp.coeFn_toLp.symm
      let w : X → ℝ := fun z ↦ s z - s (g • z)
      have hw_meas : Measurable w :=
        s.measurable.sub (s.measurable.comp (measurable_const_smul g))
      have hw_lp : MemLp w 2 μ :=
        hs_lp.sub (hs_lp.comp_measurePreserving (measurePreserving_smul g μ))
      have hw_toLp : hw_lp.toLp w = y - koopmanOp μ g y := by
        rw [hy_eq]
        apply Lp.ext
        filter_upwards [hw_lp.coeFn_toLp,
          Lp.coeFn_sub (hs_lp.toLp s) (koopmanOp μ g (hs_lp.toLp s)),
          hs_lp.coeFn_toLp, koopmanOp_coeFn g (hs_lp.toLp s),
          (measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hs_lp.coeFn_toLp]
          with z hz1 hz2 hz3 hz4 hz5
        rw [hz1, hz2, Pi.sub_apply, hz3, hz4]
        exact congrArg (s z - ·) hz5.symm
      have hw_lim : ∀ z : X, Tendsto (fun n ↦ orbitAvg w (F n) z) atTop (𝓝 0) := fun z ↦ by
        obtain ⟨M, hM⟩ := s.exists_forall_norm_le
        let B : ℝ := max M 0
        have hB : ∀ q, |s q| ≤ B := fun q ↦
          (by simpa [Real.norm_eq_abs] using hM q : |s q| ≤ M).trans (le_max_left _ _)
        have hrhs : Tendsto
            (fun n ↦ B * ((((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ))) atTop (𝓝 0) := by
          simpa using (hF.tendsto_card_smul_symmDiff_div g).const_mul B
        exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ by simpa [Real.norm_eq_abs, w] using abs_orbitAvg_coboundary_le hB g (F n) z)
            hrhs
      refine ⟨w, hw_lp, hw_meas, hw_lim, ?_⟩
      rw [hw_toLp, show (ψ - koopmanOp μ g ψ) - (y - koopmanOp μ g y) =
        (ψ - y) - koopmanOp μ g (ψ - y) by rw [map_sub]; abel]
      have hlt : ‖ψ - y‖ < η / 2 := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist_y
        exact hdist_y
      calc ‖(ψ - y) - koopmanOp μ g (ψ - y)‖
          ≤ ‖ψ - y‖ + ‖koopmanOp μ g (ψ - y)‖ := norm_sub_le _ _
        _ = ‖ψ - y‖ + ‖ψ - y‖ := by rw [(koopmanOp μ g).norm_map]
        _ < η := by linarith
    | zero =>
      intro η hη
      exact ⟨0, MemLp.zero, measurable_const, fun _ ↦ by simp [orbitAvg_def], by simpa using hη⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro η hη
      obtain ⟨w₁, hw₁, hm₁, hlim₁, hd₁⟩ := ih₁ (η / 2) (by positivity)
      obtain ⟨w₂', hw₂', hm₂, hlim₂, hd₂⟩ := ih₂ (η / 2) (by positivity)
      refine ⟨w₁ + w₂', hw₁.add hw₂', hm₁.add hm₂, fun z ↦ ?_, ?_⟩
      · have hadd : ∀ n, orbitAvg (w₁ + w₂') (F n) z =
            orbitAvg w₁ (F n) z + orbitAvg w₂' (F n) z := fun n ↦ orbitAvg_add w₁ w₂' (F n) z
        simpa [hadd] using (hlim₁ z).add (hlim₂ z)
      · rw [MemLp.toLp_add hw₁ hw₂',
          show (x₁ + x₂) - (hw₁.toLp w₁ + hw₂'.toLp w₂') =
            (x₁ - hw₁.toLp w₁) + (x₂ - hw₂'.toLp w₂') by abel]
        exact (norm_add_le _ _).trans_lt (by linarith)
    | smul c x _ ih =>
      intro η hη
      by_cases hc : c = 0
      · exact ⟨0, MemLp.zero, measurable_const, fun _ ↦ by simp [orbitAvg_def],
          by simpa [hc] using hη⟩
      · have hc_pos : 0 < |c| := abs_pos.mpr hc
        obtain ⟨w₁, hw₁, hm₁, hlim₁, hd₁⟩ := ih (η / |c|) (div_pos hη hc_pos)
        refine ⟨c • w₁, hw₁.const_smul c, hm₁.const_smul c, fun z ↦ ?_, ?_⟩
        · have hsmul : ∀ n, orbitAvg (c • w₁) (F n) z = c * orbitAvg w₁ (F n) z := fun n ↦
            orbitAvg_const_mul c w₁ (F n) z
          simpa [hsmul] using (hlim₁ z).const_mul c
        · rw [MemLp.toLp_const_smul c hw₁, ← smul_sub, norm_smul, Real.norm_eq_abs]
          exact (mul_lt_mul_of_pos_left hd₁ hc_pos).trans_eq (mul_div_cancel₀ η hc_pos.ne')
  obtain ⟨w, hw, hm, hlim, hd⟩ := hspan v hv_span (δ / 2) (by positivity)
  have hdv : ‖w₂ - v‖ < δ / 2 := by simpa [dist_eq_norm] using hdist
  refine ⟨w, hw, hm, hlim, ?_⟩
  rw [show w₂ - hw.toLp w = (w₂ - v) + (v - hw.toLp w) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma integral_abs_coeFn_le_L2_prob {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (z : Lp ℝ 2 μ) :
    ∫ x, |(z : X → ℝ) x| ∂μ ≤ ‖z‖ := by
  have hz1 : Integrable (z : X → ℝ) μ := (Lp.memLp z).integrable one_le_two
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    (Lp.aestronglyMeasurable z)
  rw [measure_univ, ENNReal.one_rpow, mul_one] at hle
  have htoReal := ENNReal.toReal_mono (Lp.memLp z).eLpNorm_ne_top hle
  have hnorm1 : ∫ x, |(z : X → ℝ) x| ∂μ = (eLpNorm (z : X → ℝ) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hz1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hz1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  exact hnorm1 ▸ htoReal.trans_eq (Lp.norm_def z).symm

private lemma exists_invariant_coboundary_decomp_measurable
    {Γ X : Type*} [Group Γ] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsFolnerSeq F)
    {f : X → ℝ} (hf_meas : Measurable f) (hf : Integrable f μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f₀ w r : X → ℝ),
      Measurable f₀ ∧ (∀ h : Γ, (fun x ↦ f₀ (h • x)) =ᵐ[μ] f₀) ∧
      (∀ y : X, Tendsto (fun n ↦ orbitAvg w (F n) y) atTop (𝓝 0)) ∧
      Measurable r ∧ Integrable r μ ∧ (∀ x, f x = f₀ x + w x + r x) ∧ ∫ x, |r x| ∂μ < δ := by
  have hdense1 : Dense (Lp.simpleFunc ℝ 1 μ : Set (Lp ℝ 1 μ)) := Lp.simpleFunc.dense (by norm_num)
  obtain ⟨y₁, hy₁_dist, ⟨u, hu_eq⟩⟩ :=
    Metric.dense_iff.mp hdense1 (hf.toL1 f) (δ / 2) (by positivity)
  have hy₁_toL1 : y₁ = (u.integrable_of_isFiniteMeasure).toL1 u := Lp.ext <|
    hu_eq ▸ (AEEqFun.coeFn_mk u u.aestronglyMeasurable).trans
      (u.integrable_of_isFiniteMeasure).coeFn_toL1.symm
  have hL1_fu : ∫ x, |f x - u x| ∂μ < δ / 2 := by
    have hsub := hf.sub u.integrable_of_isFiniteMeasure
    have hnorm : ∫ x, |f x - u x| ∂μ = ‖hf.toL1 f - y₁‖ := by
      rw [hy₁_toL1, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy₁_dist
    exact hnorm ▸ hy₁_dist
  let u₂ : Lp ℝ 2 μ := (u.memLp_of_isFiniteMeasure 2 μ).toLp u
  let S := coboundarySubmodule Γ X μ
  let w₂ : Lp ℝ 2 μ := (S : Submodule ℝ (Lp ℝ 2 μ)).starProjection u₂
  let f₀₂ : Lp ℝ 2 μ := u₂ - w₂
  have hf₀₂_orth : f₀₂ ∈ (S : Submodule ℝ (Lp ℝ 2 μ))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u₂
  have hw₂_mem : w₂ ∈ (S : Submodule ℝ (Lp ℝ 2 μ)) :=
    Submodule.starProjection_apply_mem (S : Submodule ℝ (Lp ℝ 2 μ)) u₂
  let f₀ : X → ℝ := (Lp.aestronglyMeasurable f₀₂).mk f₀₂
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f₀₂).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f₀₂ : X → ℝ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f₀₂).ae_eq_mk
  have hf₀_int : Integrable f₀ μ := ((Lp.memLp f₀₂).integrable one_le_two).congr hf₀_ae
  have hf₀_inv : ∀ h : Γ, (fun x ↦ f₀ (h • x)) =ᵐ[μ] f₀ := fun h ↦ by
    have hkp := koopmanOp_eq_self_of_mem_orthogonal hf₀₂_orth h
    have h1 : (fun x ↦ (f₀₂ : X → ℝ) (h • x)) =ᵐ[μ] (f₀₂ : X → ℝ) :=
      (koopmanOp_coeFn h f₀₂).symm.trans (by rw [hkp])
    exact ((measurePreserving_smul h μ).quasiMeasurePreserving.ae_eq_comp hf₀_ae.symm).trans
      (h1.trans hf₀_ae)
  obtain ⟨w, hw_lp, hw_meas, hw_lim, hl_dist⟩ :=
    exists_coboundary_fn_dist_lt hF hw₂_mem (δ := δ / 2) (by positivity)
  let r : X → ℝ := fun x ↦ f x - f₀ x - w x
  have hr_meas : Measurable r := (hf_meas.sub hf₀_meas).sub hw_meas
  have hr_int : Integrable r μ := (hf.sub hf₀_int).sub (hw_lp.integrable one_le_two)
  have hcob_int : Integrable ((w₂ : X → ℝ) - w) μ :=
    ((Lp.memLp w₂).integrable one_le_two).sub (hw_lp.integrable one_le_two)
  have hr_split : (fun x ↦ |r x|) =ᵐ[μ] fun x ↦ |(f x - u x) + ((w₂ : X → ℝ) x - w x)| := by
    filter_upwards [hf₀_ae, (u.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp,
      Lp.coeFn_sub u₂ w₂] with x hfx hux hsubx
    have hf₀_eq : f₀ x = u x - (w₂ : X → ℝ) x := by rw [← hfx, hsubx, Pi.sub_apply, hux]
    exact congrArg abs (by simp only [r, hf₀_eq]; ring)
  have hw_L1 : ∫ x, |(w₂ : X → ℝ) x - w x| ∂μ < δ / 2 := by
    have hdiff_ae : ((w₂ - hw_lp.toLp w : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ (w₂ : X → ℝ) x - w x := by
      filter_upwards [Lp.coeFn_sub w₂ (hw_lp.toLp w), hw_lp.coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    calc ∫ x, |(w₂ : X → ℝ) x - w x| ∂μ
        = ∫ x, |((w₂ - hw_lp.toLp w : Lp ℝ 2 μ) : X → ℝ) x| ∂μ :=
          integral_congr_ae (hdiff_ae.symm.mono fun _ h ↦ by simp [h])
      _ ≤ ‖w₂ - hw_lp.toLp w‖ := integral_abs_coeFn_le_L2_prob _
      _ < δ / 2 := hl_dist
  have hr_L1 : ∫ x, |r x| ∂μ < δ := by
    calc ∫ x, |r x| ∂μ
        = ∫ x, |(f x - u x) + ((w₂ : X → ℝ) x - w x)| ∂μ := integral_congr_ae hr_split
      _ ≤ ∫ x, |f x - u x| + |(w₂ : X → ℝ) x - w x| ∂μ :=
        integral_mono (hf.sub u.integrable_of_isFiniteMeasure |>.add hcob_int |>.abs)
          ((hf.sub u.integrable_of_isFiniteMeasure).abs.add hcob_int.abs) fun _ ↦ abs_add_le _ _
      _ = (∫ x, |f x - u x| ∂μ) + ∫ x, |(w₂ : X → ℝ) x - w x| ∂μ :=
        integral_add (hf.sub u.integrable_of_isFiniteMeasure).abs hcob_int.abs
      _ < δ := by linarith
  exact ⟨f₀, w, r, hf₀_meas, hf₀_inv, hw_lim, hr_meas, hr_int, fun x ↦ by simp [r], hr_L1⟩

private lemma limsup_orbitAvg_smul_le_ae_of_isIncreasingTempelmanFolnerSeq
    {Γ X : Type*} [Group Γ] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    (g : Γ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Filter.limsup (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop ≤
      Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
  have _ : Countable Γ := hF.isIncreasingFolnerSeq.isFolnerSeq.countable
  obtain ⟨N₀, h1⟩ := hF.isIncreasingFolnerSeq.exists_forall_one_mem
  let f₁ : X → ℝ := hf.aestronglyMeasurable.mk f
  have hf₁_meas : Measurable f₁ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₁_ae : f =ᵐ[μ] f₁ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₁_int : Integrable f₁ μ := hf.congr hf₁_ae
  have horb_ae : ∀ᵐ x ∂μ, ∀ h : Γ, f (h • x) = f₁ (h • x) :=
    ae_all_iff.mpr fun h ↦ (measurePreserving_smul h μ).quasiMeasurePreserving.ae_eq_comp hf₁_ae
  let C : ℕ := tempelmanConstant F
  let Unbdd : Set X := {x : X |
    ∀ m : ℕ, ∃ n ≥ N₀, (m : ℝ) + 1 < orbitAvg (fun y ↦ |f₁ y|) (F n) x}
  have hUnbdd_zero : μ Unbdd = 0 := by
    have hreal_le : ∀ m : ℕ, μ.real Unbdd ≤ ((C : ℝ) / ((m : ℝ) + 1)) * ∫ y, |f₁ y| ∂μ := fun m ↦ by
      have hsub : Unbdd ⊆
          {x : X | ∃ n ≥ N₀, (m : ℝ) + 1 < orbitAvg (fun y ↦ |f₁ y|) (F n) x} := fun _ hx ↦ hx m
      exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans
        (orbitAvg_maximal_ineq_of_isIncreasingTempelmanFolnerSeq hF h1 hf₁_int (by positivity))
    have hrhs_lim : Tendsto
        (fun m : ℕ ↦ ((C : ℝ) / ((m : ℝ) + 1)) * ∫ y, |f₁ y| ∂μ) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (C : ℝ) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C : ℝ)
      have heq : (fun m : ℕ ↦ ((C : ℝ) / ((m : ℝ) + 1)) * ∫ y, |f₁ y| ∂μ) =
          fun m : ℕ ↦ (C : ℝ) * (1 / ((m : ℝ) + 1)) * ∫ y, |f₁ y| ∂μ := by ext m; ring
      simpa [heq] using hdiv.mul_const (∫ y, |f₁ y| ∂μ)
    exact (measureReal_eq_zero_iff (h := measure_ne_top μ Unbdd)).mp
      (le_antisymm (ge_of_tendsto' hrhs_lim hreal_le) measureReal_nonneg)
  have hae_bdd_x : ∀ᵐ x ∂μ, x ∉ Unbdd :=
    ae_iff.mpr (by simpa [Classical.not_not] using hUnbdd_zero)
  have hae_bdd_gx : ∀ᵐ x ∂μ, g • x ∉ Unbdd :=
    (measurePreserving_smul g μ).quasiMeasurePreserving.tendsto_ae.eventually hae_bdd_x
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let Bad : ℕ → Set X := fun k ↦
    {x : X | ∃ q : ℚ,
      Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) x : EReal)) atTop < ((q : ℝ) : EReal) ∧
      (((q : ℝ) + 3 * ε k : ℝ) : EReal) <
        Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) (g • x) : EReal)) atTop}
  have hBad_zero : ∀ k : ℕ, μ (Bad k) = 0 := fun k ↦ by
    have hεk : 0 < ε k := by positivity
    have hreal_le_δ : ∀ δ : ℝ, 0 < δ → μ.real (Bad k) ≤ 2 * ((C : ℝ) / ε k) * δ := fun δ hδ ↦ by
      obtain ⟨f₀, w, r, _, hf₀_inv, hw_lim, hr_meas, hr_int, hdecomp, hr_L1⟩ :=
        exists_invariant_coboundary_decomp_measurable
          hF.isIncreasingFolnerSeq.isFolnerSeq hf₁_meas hf₁_int hδ
      let N_inv : Set X := {x : X | ¬ ∀ h : Γ, f₀ (h • x) = f₀ x}
      have hN_inv_zero : μ N_inv = 0 := ae_iff.mp (ae_all_iff.mpr hf₀_inv)
      let R_bad : Set X := {x : X | ∃ n ≥ N₀, ε k < orbitAvg (fun y ↦ |r y|) (F n) x}
      have hR_meas : MeasurableSet R_bad := by
        have heq : R_bad = ⋃ n, ⋃ (_ : n ≥ N₀),
            {x : X | ε k < orbitAvg (fun y ↦ |r y|) (F n) x} := by ext x; simp [R_bad]
        rw [heq]
        exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_lt measurable_const
            (measurable_orbitAvg (continuous_abs.measurable.comp hr_meas) _)
      have hR_bound : μ.real R_bad ≤ ((C : ℝ) / ε k) * δ :=
        (orbitAvg_maximal_ineq_of_isIncreasingTempelmanFolnerSeq hF h1 hr_int hεk).trans
          (mul_le_mul_of_nonneg_left hr_L1.le (div_nonneg (Nat.cast_nonneg C) hεk.le))
      have hRg_eq : μ.real ((g • ·) ⁻¹' R_bad) = μ.real R_bad := by
        simp only [measureReal_def, SMulInvariantMeasure.measure_preimage_smul g hR_meas]
      have hsub_Bad : Bad k ⊆ N_inv ∪ (R_bad ∪ (g • ·) ⁻¹' R_bad) := fun x ⟨q, hlim_x, hlim_gx⟩ ↦ by
        by_contra hx_good
        simp only [Set.mem_union, Set.mem_preimage, not_or] at hx_good
        obtain ⟨hx_inv, hx_R, hgx_R⟩ := hx_good
        have hf₀_all : ∀ h : Γ, f₀ (h • x) = f₀ x := Classical.not_not.mp hx_inv
        have hf₀_orb : ∀ n ≥ N₀, orbitAvg f₀ (F n) (g • x) = orbitAvg f₀ (F n) x := fun n hn ↦ by
          have hFn : (F n).Nonempty := ⟨1, h1 n hn⟩
          have h1_orb : orbitAvg f₀ (F n) x = f₀ x := by
            rw [← orbitAvg_const hFn (f₀ x) x, orbitAvg_def, orbitAvg_def]
            exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ hf₀_all γ)
          have h2_orb : orbitAvg f₀ (F n) (g • x) = f₀ x := by
            rw [← orbitAvg_const hFn (f₀ x) (g • x), orbitAvg_def, orbitAvg_def]
            exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ by
              rw [← mul_smul]; exact hf₀_all (γ * g))
          exact h2_orb.trans h1_orb.symm
        have hw_x : ∀ᶠ n in atTop, |orbitAvg w (F n) x| < ε k / 2 :=
          ((tendsto_zero_iff_norm_tendsto_zero.mp (hw_lim x)).eventually
            (gt_mem_nhds (by positivity : 0 < ε k / 2))).mono fun _ hn ↦ by
              simpa [Real.norm_eq_abs] using hn
        have hw_gx : ∀ᶠ n in atTop, |orbitAvg w (F n) (g • x)| < ε k / 2 :=
          ((tendsto_zero_iff_norm_tendsto_zero.mp (hw_lim (g • x))).eventually
            (gt_mem_nhds (by positivity : 0 < ε k / 2))).mono fun _ hn ↦ by
              simpa [Real.norm_eq_abs] using hn
        have hr_x : ∀ n ≥ N₀, |orbitAvg r (F n) x| ≤ ε k := fun n hn ↦
          (abs_orbitAvg_le r (F n) x).trans <| le_of_not_gt fun hgt ↦ hx_R ⟨n, hn, hgt⟩
        have hr_gx : ∀ n ≥ N₀, |orbitAvg r (F n) (g • x)| ≤ ε k := fun n hn ↦
          (abs_orbitAvg_le r (F n) (g • x)).trans <| le_of_not_gt fun hgt ↦ hgx_R ⟨n, hn, hgt⟩
        have hev_x_lt : ∀ᶠ n in atTop, orbitAvg f₁ (F n) x < (q : ℝ) :=
          (eventually_lt_of_limsup_lt hlim_x).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
        have horb_decomp : ∀ (y : X) (n : ℕ), orbitAvg f₁ (F n) y =
            orbitAvg f₀ (F n) y + orbitAvg w (F n) y + orbitAvg r (F n) y := fun y n ↦ by
          rw [show f₁ = fun z ↦ (f₀ z + w z) + r z from funext hdecomp, orbitAvg_add, orbitAvg_add]
        have hev_gx_lt : ∀ᶠ n in atTop, orbitAvg f₁ (F n) (g • x) < (q : ℝ) + 3 * ε k := by
          filter_upwards [eventually_ge_atTop N₀, hev_x_lt, hw_x, hw_gx] with n hn hfx hwx hwgx
          have hrx := hr_x n hn; have hrgx := hr_gx n hn
          have hf₀_eq := hf₀_orb n hn
          have hdx := horb_decomp x n; have hdgx := horb_decomp (g • x) n
          rw [abs_lt] at hwx hwgx; rw [abs_le] at hrx hrgx
          linarith
        have hfreq_gx : ∃ᶠ n in atTop, (q : ℝ) + 3 * ε k < orbitAvg f₁ (F n) (g • x) :=
          (frequently_lt_of_lt_limsup (h := hlim_gx)).mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
        obtain ⟨_, hgt_n, hlt_n⟩ := (hfreq_gx.and_eventually hev_gx_lt).exists
        linarith
      have hμ_le : μ (Bad k) ≤ μ (R_bad ∪ (g • ·) ⁻¹' R_bad) :=
        (measure_mono hsub_Bad).trans <|
          (measure_union_le _ _).trans_eq (by rw [hN_inv_zero, zero_add])
      have hreal_union : μ.real (Bad k) ≤ μ.real R_bad + μ.real ((g • ·) ⁻¹' R_bad) :=
        (ENNReal.toReal_mono (measure_ne_top μ _) hμ_le).trans (measureReal_union_le _ _)
      rw [hRg_eq] at hreal_union
      linarith
    have hlim_δ : Tendsto
        (fun j : ℕ ↦ 2 * ((C : ℝ) / ε k) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ((C : ℝ) / ε k))
    exact (measureReal_eq_zero_iff (h := measure_ne_top μ (Bad k))).mp <|
      le_antisymm (ge_of_tendsto' hlim_δ fun j ↦ hreal_le_δ _ (by positivity)) measureReal_nonneg
  have hae_no_Bad : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∉ Bad k :=
    ae_all_iff.mpr fun k ↦ ae_iff.mpr (by simpa [Classical.not_not] using hBad_zero k)
  filter_upwards [horb_ae, hae_bdd_x, hae_bdd_gx, hae_no_Bad] with x hx_eq hx_bdd hgx_bdd hx_good
  have horb_f_eq : ∀ (y : X), (∀ h : Γ, f (h • y) = f₁ (h • y)) →
      ∀ n : ℕ, orbitAvg f (F n) y = orbitAvg f₁ (F n) y := fun y hy n ↦ by
    rw [orbitAvg_def, orbitAvg_def]
    exact congrArg _ (Finset.sum_congr rfl fun γ _ ↦ hy γ)
  simp_rw [horb_f_eq x hx_eq,
    horb_f_eq (g • x) fun h ↦ by rw [← mul_smul]; exact hx_eq (h * g)]
  have hfin_limsup : ∀ {y : X}, y ∉ Unbdd →
      Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) y : EReal)) atTop ≠ ⊤ ∧
      Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) y : EReal)) atTop ≠ ⊥ := fun {y} hy ↦ by
    simp only [Unbdd, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hy
    obtain ⟨m, hm⟩ := hy
    have hev_hi : ∀ᶠ n in atTop, (orbitAvg f₁ (F n) y : EReal) ≤ (((m : ℝ) + 1 : ℝ) : EReal) :=
      (eventually_ge_atTop N₀).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr <|
        (le_abs_self _).trans ((abs_orbitAvg_le f₁ (F n) y).trans (hm n hn))
    have hev_lo : ∀ᶠ n in atTop, ((-((m : ℝ) + 1) : ℝ) : EReal) ≤ (orbitAvg f₁ (F n) y : EReal) :=
      (eventually_ge_atTop N₀).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr <|
        neg_le_of_abs_le ((abs_orbitAvg_le f₁ (F n) y).trans (hm n hn))
    exact ⟨((limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hev_hi).trans_lt (EReal.coe_lt_top _)).ne,
      ((EReal.bot_lt_coe _).trans_le (le_limsup_of_frequently_le hev_lo.frequently)).ne'⟩
  obtain ⟨hx_ntop, hx_nbot⟩ := hfin_limsup hx_bdd
  obtain ⟨hgx_ntop, hgx_nbot⟩ := hfin_limsup hgx_bdd
  lift Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) x : EReal)) atTop to ℝ
    using ⟨hx_ntop, hx_nbot⟩ with ru hru
  lift Filter.limsup (fun n ↦ (orbitAvg f₁ (F n) (g • x) : EReal)) atTop to ℝ
    using ⟨hgx_ntop, hgx_nbot⟩ with rv hrv
  rw [EReal.coe_le_coe_iff]
  by_contra! hlt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ε k < (rv - ru) / 3 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (by linarith : 0 < (rv - ru) / 3))).exists
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : ru < rv - 3 * ε k)
  exact hx_good k ⟨q, hru ▸ EReal.coe_lt_coe_iff.mpr hq_lo,
    hrv ▸ EReal.coe_lt_coe_iff.mpr (by linarith)⟩

/-- **Almost-everywhere $\Gamma$-invariance of upper orbit averages**: for any
probability-measure-preserving action of $\Gamma$ on $(X, \mu)$, any increasing Tempelman Følner
sequence $(F_n)_{n \in \mathbb{N}}$, any $g \in \Gamma$, and any $f \in L^1(\mu)$,
$$\limsup_{n \to \infty} A_f[F_n \cdot (g \cdot x)] = \limsup_{n \to \infty} A_f[F_n \cdot x]$$
for $\mu$-almost every $x \in X$. -/
theorem limsup_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq
    {Γ X : Type*} [Group Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    (g : Γ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ,
      Filter.limsup (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop =
        Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
  have hle₁ := limsup_orbitAvg_smul_le_ae_of_isIncreasingTempelmanFolnerSeq hF g hf
  have hle_inv := limsup_orbitAvg_smul_le_ae_of_isIncreasingTempelmanFolnerSeq hF g⁻¹ hf
  have hle₂ : ∀ᵐ x ∂μ,
      Filter.limsup (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop ≤
        Filter.limsup (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop :=
    ((measurePreserving_smul g μ).quasiMeasurePreserving.tendsto_ae.eventually
      hle_inv).mono fun _ hx ↦ by simpa [inv_smul_smul] using hx
  filter_upwards [hle₁, hle₂] with _ hx₁ hx₂ using le_antisymm hx₁ hx₂

/-- **Almost-everywhere $\Gamma$-invariance of lower orbit averages**: for any
probability-measure-preserving action of $\Gamma$ on $(X, \mu)$, any increasing Tempelman Følner
sequence $(F_n)_{n \in \mathbb{N}}$, any $g \in \Gamma$, and any $f \in L^1(\mu)$,
$$\liminf_{n \to \infty} A_f[F_n \cdot (g \cdot x)] = \liminf_{n \to \infty} A_f[F_n \cdot x]$$
for $\mu$-almost every $x \in X$. -/
theorem liminf_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq
    {Γ X : Type*} [Group Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    (g : Γ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ,
      Filter.liminf (fun n ↦ (orbitAvg f (F n) (g • x) : EReal)) atTop =
        Filter.liminf (fun n ↦ (orbitAvg f (F n) x : EReal)) atTop := by
  have hneg_eq : ∀ y : X, Filter.limsup (fun n ↦ (orbitAvg (-f) (F n) y : EReal)) atTop =
      -Filter.liminf (fun n ↦ (orbitAvg f (F n) y : EReal)) atTop := fun y ↦ by
    have hfun : (fun n ↦ (orbitAvg (-f) (F n) y : EReal)) =
        -(fun n ↦ (orbitAvg f (F n) y : EReal)) := by ext n; simp [orbitAvg_neg]
    rw [hfun, EReal.limsup_neg]
  refine (limsup_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq hF g hf.neg).mono
    fun x hx ↦ ?_
  rw [hneg_eq (g • x), hneg_eq x] at hx
  exact neg_inj.mp hx

end AsymptoticInvariance

/-! ### 3. Main Pointwise Ergodic Theorem and Finite-Rank Abelian Corollary -/

section MainPointwiseErgodic

/-- **Pointwise Ergodic Theorem Along Increasing Tempelman Følner Sequences**: for any
probability-measure-preserving action of a group $\Gamma$ on a probability space $(X, \mu)$ and
any increasing Tempelman Følner sequence $(F_n)_{n \in \mathbb{N}}$ in $\Gamma$, the action of
$\Gamma$ on $(X, \mu)$ is ergodic if and only if for every $f \in L^1(X, \mu)$,
$$\lim_{n \to \infty} A_f[F_n \cdot x] = \int_X f(y)\,d\mu(y)$$
for $\mu$-almost every $x \in X$. -/
theorem ergodicSMul_iff_tendsto_orbitAvg_of_isIncreasingTempelmanFolnerSeq
    {Γ X : Type*} [Group Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F) :
    ErgodicSMul Γ X μ ↔
      ∀ f : X → ℝ, Integrable f μ →
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have _ : Countable Γ := hF.isIncreasingFolnerSeq.isFolnerSeq.countable
  exact ergodicSMul_iff_tendsto_orbitAvg_of_hasTilingProperty
    (hasTilingProperty_of_isIncreasingTempelmanFolnerSeq hF)
    (eventually_atTop.mpr hF.isIncreasingFolnerSeq.eventually_nonempty)
    (fun g _ hf ↦ limsup_orbitAvg_smul_ae_eq_of_isIncreasingTempelmanFolnerSeq hF g hf)

/-- **Combined Hochman and Pointwise Ergodic Theorem**: every countable commutative group $G$ of
finite free abelian rank $r(G) < \infty$ admits an increasing Tempelman Følner sequence
$(F_n)_{n \in \mathbb{N}}$ along which ergodicity of any probability-measure-preserving action of
$G$ on $(X, \mu)$ is equivalent to almost-everywhere convergence
$A_f[F_n \cdot x] \to \int_X f\,d\mu$ for all $f \in L^1(X, \mu)$. -/
theorem exists_isIncreasingTempelmanFolnerSeq_and_ergodic_iff_of_freeAbelianRank_lt_top
    {G : Type*} [CommGroup G] [Countable G] (hr : freeAbelianRank G < ⊤) :
    ∃ F : ℕ → Finset G, IsIncreasingTempelmanFolnerSeq F ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
        [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ],
        ErgodicSMul G X μ ↔
          ∀ f : X → ℝ, Integrable f μ →
            ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨F, hF⟩ := exists_isIncreasingTempelmanFolnerSeq_of_freeAbelianRank_lt_top hr
  exact ⟨F, hF, fun _ _ _ _ _ _ _ ↦
    ergodicSMul_iff_tendsto_orbitAvg_of_isIncreasingTempelmanFolnerSeq hF⟩

end MainPointwiseErgodic

/-! ### 4. Rank-2 Torus Non-Vacuity Witness and Growing-Tile Counterexample -/

section RankTwoTorusWitnesses

private def PullbackAction {H Γ : Type*} [Group H] [Group Γ] (_φ : H →* Γ) (Y : Type*) :
    Type _ := Y

private abbrev toPullback {H Γ Y : Type*} [Group H] [Group Γ] (φ : H →* Γ)
    (y : PullbackAction φ Y) : Y := y

private abbrev ofPullback {H Γ Y : Type*} [Group H] [Group Γ] (φ : H →* Γ)
    (y : Y) : PullbackAction φ Y := y

private instance instMeasurableSpacePullbackAction {H Γ Y : Type*} [Group H] [Group Γ]
    (φ : H →* Γ) [MeasurableSpace Y] : MeasurableSpace (PullbackAction φ Y) :=
  inferInstanceAs (MeasurableSpace Y)

private instance instMulActionPullbackAction {H Γ Y : Type*} [Group H] [Group Γ] (φ : H →* Γ)
    [MulAction Γ Y] : MulAction H (PullbackAction φ Y) where
  smul h y := ofPullback φ ((φ h) • toPullback φ y)
  one_smul y := by
    change ofPullback φ ((φ 1) • toPullback φ y) = ofPullback φ (toPullback φ y)
    rw [map_one, one_smul]
  mul_smul h₁ h₂ y := by
    change ofPullback φ ((φ (h₁ * h₂)) • toPullback φ y) =
      ofPullback φ ((φ h₁) • ((φ h₂) • toPullback φ y))
    rw [map_mul, mul_smul]

private instance instMeasurableConstSMulPullbackAction {H Γ Y : Type*} [Group H] [Group Γ]
    (φ : H →* Γ) [MeasurableSpace Y] [MulAction Γ Y] [MeasurableConstSMul Γ Y] :
    MeasurableConstSMul H (PullbackAction φ Y) where
  measurable_const_smul h := by
    change Measurable (fun y : Y ↦ (φ h) • y)
    exact measurable_const_smul (φ h)

private lemma smulInvariantMeasure_pullbackAction {H Γ Y : Type*} [Group H] [Group Γ]
    (φ : H →* Γ) [MeasurableSpace Y] [MulAction Γ Y] {ν : Measure Y}
    [SMulInvariantMeasure Γ Y ν] :
    SMulInvariantMeasure H (PullbackAction φ Y) (ν : Measure (PullbackAction φ Y)) where
  measure_preimage_smul h _ hs := SMulInvariantMeasure.measure_preimage_smul (φ h) hs

/-- **Tiling property transfer along an injective group homomorphism**: if $\varphi : H \to \Gamma$
is an injective group homomorphism from an infinite group $H$, and a sequence
$F_1 : \mathbb{N} \to \mathrm{Finset}\,H$ is an increasing Tempelman Følner sequence in $H$, then
for every probability-measure-preserving action of $\Gamma$ on a probability space $(Y, \nu)$, the
pushed-forward sequence $n \mapsto (F_1(n)).\mathrm{map}\,\varphi$ satisfies
`HasTilingProperty ν`. -/
theorem hasTilingProperty_map_of_injective
    {H Γ Y : Type*} [Group H] [Infinite H] [Group Γ]
    (φ : H →* Γ) (hφ : Function.Injective φ)
    {F₁ : ℕ → Finset H} (hF₁ : IsIncreasingTempelmanFolnerSeq F₁)
    [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    [MulAction Γ Y] [MeasurableConstSMul Γ Y] [SMulInvariantMeasure Γ Y ν] :
    HasTilingProperty ν (fun n ↦ (F₁ n).map ⟨φ, hφ⟩) := by
  let ν' : Measure (PullbackAction φ Y) := ν
  have _ : IsProbabilityMeasure ν' := inferInstanceAs (IsProbabilityMeasure ν)
  have _ : SMulInvariantMeasure H (PullbackAction φ Y) ν' :=
    smulInvariantMeasure_pullbackAction φ (ν := ν)
  have htiling₁ : HasTilingProperty ν' F₁ :=
    hasTilingProperty_of_isIncreasingTempelmanFolnerSeq hF₁
  rw [hasTilingProperty_iff_forall_nat_of_infinite] at htiling₁
  rw [hasTilingProperty_iff]
  intro ℓ hℓ_meas hℓ_mono ε hε K
  obtain ⟨T₁, Z, hT₁_ne, hK_le, hZ_meas, hZ_prob, hZ_tiled⟩ :=
    htiling₁ ℓ hℓ_meas hℓ_mono ε hε K.card
  let T : Finset Γ := T₁.map ⟨φ, hφ⟩
  have horb_map : ∀ (S : Finset H) (y : Y), orbitMultiset (S.map ⟨φ, hφ⟩) y =
      orbitMultiset (Γ := H) (X := PullbackAction φ Y) S (ofPullback φ y) := fun S y ↦ by
    rw [orbitMultiset_def, orbitMultiset_def]
    simp only [Finset.map_val, Multiset.map_map, Embedding.coeFn_mk]
    rfl
  refine ⟨T, Z, hT₁_ne.map, by simpa [T] using hK_le, hZ_meas, hZ_prob, fun x hxZ ↦ ?_⟩
  obtain ⟨tiles, hle, hcard⟩ :=
    (isTiledUpTo_iff (Γ := H) (X := PullbackAction φ Y) F₁ ℓ ε T₁ (ofPullback φ x)).mp
      (hZ_tiled (ofPullback φ x) hxZ)
  let tilesY : List (Y × ℕ) := tiles.map fun p ↦ (toPullback φ p.1, p.2)
  have hmap_eq :
      (tilesY.map fun q : Y × ℕ ↦ orbitMultiset ((F₁ (ℓ q.2 q.1)).map ⟨φ, hφ⟩) q.1) =
        tiles.map fun p : PullbackAction φ Y × ℕ ↦ orbitMultiset (F₁ (ℓ p.2 p.1)) p.1 := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ ↦ horb_map (F₁ (ℓ p.2 (toPullback φ p.1))) (toPullback φ p.1)
  refine (isTiledUpTo_iff (fun n ↦ (F₁ n).map ⟨φ, hφ⟩) ℓ ε T x).mpr ⟨tilesY, ?_, ?_⟩
  · rw [hmap_eq, show T = T₁.map ⟨φ, hφ⟩ from rfl, horb_map T₁ x]
    exact hle
  · rw [hmap_eq, show T.card = T₁.card from Finset.card_map _]
    exact hcard

private def intBox (d n : ℕ) : Finset (Multiplicative (Fin d → ℤ)) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).map
    ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩

private lemma mem_intBox_iff {d n : ℕ} {w : Multiplicative (Fin d → ℤ)} :
    w ∈ intBox d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ w.toAdd i ∧ w.toAdd i ≤ (n : ℤ) := by
  simp only [intBox, Finset.mem_map, Embedding.coeFn_mk, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨v, hv, hvw⟩ i ↦ hvw ▸ hv i, fun hw ↦ ⟨w.toAdd, hw, rfl⟩⟩

private lemma one_mem_intBox (d n : ℕ) : (1 : Multiplicative (Fin d → ℤ)) ∈ intBox d n :=
  mem_intBox_iff.mpr fun _ ↦ by simp only [toAdd_one, Pi.zero_apply]; exact ⟨by omega, by omega⟩

private lemma monotone_intBox (d : ℕ) : Monotone (intBox d) := fun _ _ hmn _ hw ↦
  mem_intBox_iff.mpr fun i ↦
    ⟨by have := (mem_intBox_iff.mp hw i).1; omega, by have := (mem_intBox_iff.mp hw i).2; omega⟩

private lemma card_intBox (d n : ℕ) : (intBox d n).card = (2 * n + 1) ^ d := by
  rw [intBox, Finset.card_map, Fintype.card_piFinset_const]
  congr 1; rw [Int.card_Icc]; omega

private lemma isTempelmanBound_intBox (d : ℕ) : IsTempelmanBound (intBox d) (2 ^ d) := by
  refine (isTempelmanBound_iff_of_monotone (monotone_intBox d) (2 ^ d)).mpr fun n ↦ ?_
  have hsub : ((intBox d n : Set (Multiplicative (Fin d → ℤ)))⁻¹ *
      (intBox d n : Set (Multiplicative (Fin d → ℤ)))) ⊆
      (intBox d (2 * n) : Set (Multiplicative (Fin d → ℤ))) := by
    rintro z ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_inv, Finset.mem_coe] at ha; rw [Finset.mem_coe] at hb ⊢
    refine mem_intBox_iff.mpr fun i ↦ ?_
    have hai := mem_intBox_iff.mp ha i; have hbi := mem_intBox_iff.mp hb i
    have hmul_eq : (a * b).toAdd i = -(a⁻¹.toAdd i) + b.toAdd i := by simp [toAdd_mul, toAdd_inv]
    rw [hmul_eq]; omega
  calc
    ((intBox d n : Set (Multiplicative (Fin d → ℤ)))⁻¹ *
        (intBox d n : Set (Multiplicative (Fin d → ℤ)))).ncard
        ≤ (intBox d (2 * n) : Set (Multiplicative (Fin d → ℤ))).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 * (2 * n) + 1) ^ d := by rw [Set.ncard_coe_finset, card_intBox]
    _ ≤ (2 * (2 * n + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
    _ = 2 ^ d * (intBox d n).card := by rw [Nat.mul_pow, card_intBox]

private lemma isFolnerSeq_intBox (d : ℕ) : IsFolnerSeq (intBox d) := by
  classical
  have hU : (⋃ n, (intBox d n : Set (Multiplicative (Fin d → ℤ)))) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.mpr
      ⟨Finset.univ.sup fun i : Fin d ↦ (w.toAdd i).natAbs,
       Finset.mem_coe.mpr <| mem_intBox_iff.mpr fun i ↦ by
         have := Finset.le_sup (f := fun j : Fin d ↦ (w.toAdd j).natAbs) (Finset.mem_univ i)
         omega⟩
  have hsymm_lim : ∀ g : Multiplicative (Fin d → ℤ),
      Tendsto (fun n ↦ (((g • intBox d n) ∆ intBox d n).card : ℝ) / ((intBox d n).card : ℝ))
        atTop (𝓝 0) := fun g ↦ by
    let M : ℕ := Finset.univ.sup fun i : Fin d ↦ (g.toAdd i).natAbs
    have hM_coord : ∀ i : Fin d, (g.toAdd i).natAbs ≤ M := fun i ↦
      Finset.le_sup (f := fun j : Fin d ↦ (g.toAdd j).natAbs) (Finset.mem_univ i)
    have hratio_one : Tendsto
        (fun n : ℕ ↦ 1 - (2 * (M : ℝ)) * (1 / (2 * (n : ℝ) + 1))) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ by positivity)
          (fun n ↦ one_div_le_one_div_of_le (by positivity) (by linarith))
          tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (2 * (M : ℝ)))
    have hrhs_zero : Tendsto
        (fun n : ℕ ↦ 2 * (1 - (1 - (2 * (M : ℝ)) * (1 / (2 * (n : ℝ) + 1))) ^ d))
        atTop (𝓝 0) := by
      have hp := hratio_one.pow d; rw [one_pow] at hp
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul (2 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hrhs_zero
    filter_upwards [eventually_ge_atTop M] with n hMn
    have hinter_sub : intBox d (n - M) ⊆ (g • intBox d n) ∩ intBox d n := fun x hx ↦ by
      have hinv_x : g⁻¹ * x ∈ intBox d n := mem_intBox_iff.mpr fun i ↦ by
        have hxi := mem_intBox_iff.mp hx i; have hgi := hM_coord i
        have hmul_eq : (g⁻¹ * x).toAdd i = -g.toAdd i + x.toAdd i := by simp [toAdd_mul]
        rw [hmul_eq]; omega
      exact Finset.mem_inter.mpr ⟨Finset.mem_smul_finset.mpr ⟨g⁻¹ * x, hinv_x,
        mul_inv_cancel_left g x⟩, monotone_intBox d (Nat.sub_le n M) hx⟩
    have hinter_card : (intBox d (n - M)).card ≤ ((g • intBox d n) ∩ intBox d n).card :=
      Finset.card_le_card hinter_sub
    have hsymm_card : ((g • intBox d n) ∆ intBox d n).card ≤
        2 * ((intBox d n).card - (intBox d (n - M)).card) := by
      have h1 := Finset.card_sdiff_add_card_inter (g • intBox d n) (intBox d n)
      have h2 := Finset.card_sdiff_add_card_inter (intBox d n) (g • intBox d n)
      rw [Finset.inter_comm] at h2; rw [Finset.card_smul_finset] at h1
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
    have hb_le_a : (2 * (n - M) + 1) ^ d ≤ (2 * n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hcast_symm : (((g • intBox d n) ∆ intBox d n).card : ℝ) ≤
        2 * (((2 * n + 1 : ℝ) ^ d) - ((2 * (n - M) + 1 : ℕ) : ℝ) ^ d) := by
      have hnat : ((g • intBox d n) ∆ intBox d n).card ≤
          2 * ((2 * n + 1) ^ d - (2 * (n - M) + 1) ^ d) := by simpa [card_intBox] using hsymm_card
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      rw [Nat.cast_mul, Nat.cast_sub hb_le_a, Nat.cast_pow, Nat.cast_pow] at hcast
      simpa using hcast
    have hb_ratio : (((2 * (n - M) + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) =
        1 - (2 * (M : ℝ)) * (1 / (2 * (n : ℝ) + 1)) := by
      have hsub_cast : ((2 * (n - M) + 1 : ℕ) : ℝ) = (2 * (n : ℝ) + 1) - 2 * (M : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hMn]; ring
      have hden_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      rw [hsub_cast]; field_simp [hden_ne]
    calc
      (((g • intBox d n) ∆ intBox d n).card : ℝ) / ((intBox d n).card : ℝ)
          ≤ (2 * (((2 * n + 1 : ℝ) ^ d) - ((2 * (n - M) + 1 : ℕ) : ℝ) ^ d)) /
              ((2 * (n : ℝ) + 1) ^ d) := by
        rw [card_intBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact div_le_div_of_nonneg_right hcast_symm (by positivity)
      _ = 2 * (1 - (((2 * (n - M) + 1 : ℕ) : ℝ) / (2 * (n : ℝ) + 1)) ^ d) := by
        have hden_ne : (2 * (n : ℝ) + 1) ^ d ≠ 0 := by positivity
        rw [div_pow]; field_simp [hden_ne]
      _ = 2 * (1 - (1 - (2 * (M : ℝ)) * (1 / (2 * (n : ℝ) + 1))) ^ d) := by rw [hb_ratio]
  refine (isFolnerSeq_iff (intBox d)).mpr ⟨fun n ↦ ⟨1, one_mem_intBox d n⟩, hU,
    fun R ↦ squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      (tendsto_finset_sum_zero' R _ fun r _ ↦
        tendsto_finset_sum_zero' R _ fun q _ ↦ hsymm_lim (r * q⁻¹))⟩
  calc
    ((setBoundary R (intBox d n : Set (Multiplicative (Fin d → ℤ)))).ncard : ℝ) /
          ((intBox d n).card : ℝ)
        ≤ ((∑ r ∈ R, ∑ q ∈ R, (((r * q⁻¹) • intBox d n) ∆ intBox d n).card : ℕ) : ℝ) /
            ((intBox d n).card : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ncard_setBoundary_le_sum_card_smul_symmDiff R (intBox d n)))
        (Nat.cast_nonneg _)
    _ = ∑ r ∈ R, ∑ q ∈ R,
          ((((r * q⁻¹) • intBox d n) ∆ intBox d n).card : ℝ) / ((intBox d n).card : ℝ) := by
      simp [Nat.cast_sum, Finset.sum_div]

private lemma isIncreasingTempelmanFolnerSeq_intBox (d : ℕ) :
    IsIncreasingTempelmanFolnerSeq (intBox d) :=
  (isIncreasingTempelmanFolnerSeq_iff (intBox d)).mpr
    ⟨(isTempelmanFolnerSeq_iff (intBox d)).mpr
      ⟨isFolnerSeq_intBox d, ⟨2 ^ d, isTempelmanBound_intBox d⟩⟩, monotone_intBox d⟩

private def IrrationalTorusRot : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
private abbrev toTorus (z : IrrationalTorusRot) : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := z
private abbrev ofTorus (z : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) : IrrationalTorusRot := z

private instance : TopologicalSpace IrrationalTorusRot :=
  inferInstanceAs (TopologicalSpace (UnitAddCircle × UnitAddCircle))
private instance : MeasureSpace IrrationalTorusRot :=
  inferInstanceAs (MeasureSpace (UnitAddCircle × UnitAddCircle))
private instance : BorelSpace IrrationalTorusRot :=
  inferInstanceAs (BorelSpace (UnitAddCircle × UnitAddCircle))
private instance : PolishSpace IrrationalTorusRot :=
  inferInstanceAs (PolishSpace (UnitAddCircle × UnitAddCircle))
private instance : StandardBorelSpace IrrationalTorusRot :=
  inferInstanceAs (StandardBorelSpace (UnitAddCircle × UnitAddCircle))

private instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) where
  measure_univ := UnitAddCircle.measure_univ

private instance : IsProbabilityMeasure (volume : Measure IrrationalTorusRot) :=
  inferInstanceAs (IsProbabilityMeasure
    ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)))

private def torusAngle : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))

private lemma denseRange_zsmul_torusAngle : DenseRange (fun m : ℤ ↦ m • torusAngle) :=
  AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)

private lemma addOrderOf_torusAngle : addOrderOf torusAngle = 0 :=
  AddCircle.denseRange_zsmul_iff.mp denseRange_zsmul_torusAngle

private instance : Nontrivial IrrationalTorusRot := by
  refine ⟨ofTorus (torusAngle, 0), ofTorus (0, 0), fun h ↦ ?_⟩
  have h1 : torusAngle = 0 := congrArg Prod.fst h
  exact (addOrderOf_eq_zero_iff.mp addOrderOf_torusAngle)
    (h1 ▸ isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨1, one_ne_zero, zsmul_zero 1⟩)

private lemma isAddLeftInvariant_volume_prod_unitAddCircle :
    (((volume : Measure UnitAddCircle).prod
      (volume : Measure UnitAddCircle))).IsAddLeftInvariant where
  map_add_left_eq_self v :=
    ((measurePreserving_add_left (volume : Measure UnitAddCircle) v.1).prod
      (measurePreserving_add_left (volume : Measure UnitAddCircle) v.2)).map_eq

private lemma aeconst_torus_of_dense_vadd
    (μ₀ : Measure (UnitAddCircle × UnitAddCircle))
    [IsFiniteMeasure μ₀] [μ₀.InnerRegular] [μ₀.IsAddLeftInvariant]
    {s : Set (UnitAddCircle × UnitAddCircle)} (hsm : NullMeasurableSet s μ₀)
    (hd : Dense {p : UnitAddCircle × UnitAddCircle | (p +ᵥ ·) ⁻¹' s =ᵐ[μ₀] s}) :
    EventuallyEmptyOrUniv s (ae μ₀) := by
  have _ : MeasurableAdd₂ (UnitAddCircle × UnitAddCircle) := ⟨continuous_add.measurable⟩
  have _ : MeasurableNeg (UnitAddCircle × UnitAddCircle) := ⟨continuous_neg.measurable⟩
  exact aeconst_of_dense_setOfPred_preimage_vadd_ae (M := UnitAddCircle × UnitAddCircle) hsm hd

private instance : MulAction (Multiplicative (Fin 2 → ℤ)) IrrationalTorusRot where
  smul g z := ofTorus
    (Multiplicative.toAdd g 0 • torusAngle + (toTorus z).1,
     Multiplicative.toAdd g 1 • torusAngle + (toTorus z).2)
  one_smul z := by
    change ofTorus ((0 : ℤ) • torusAngle + (toTorus z).1,
      (0 : ℤ) • torusAngle + (toTorus z).2) = z; simp
  mul_smul g₁ g₂ z := by
    change ofTorus
      ((Multiplicative.toAdd g₁ 0 + Multiplicative.toAdd g₂ 0) • torusAngle + (toTorus z).1,
       (Multiplicative.toAdd g₁ 1 + Multiplicative.toAdd g₂ 1) • torusAngle + (toTorus z).2) =
      ofTorus
      (Multiplicative.toAdd g₁ 0 • torusAngle +
        (Multiplicative.toAdd g₂ 0 • torusAngle + (toTorus z).1),
       Multiplicative.toAdd g₁ 1 • torusAngle +
        (Multiplicative.toAdd g₂ 1 • torusAngle + (toTorus z).2))
    simp [add_zsmul, add_assoc]

private instance : MeasurableConstSMul (Multiplicative (Fin 2 → ℤ)) IrrationalTorusRot where
  measurable_const_smul g := by
    change Measurable (fun z : UnitAddCircle × UnitAddCircle ↦
      (Multiplicative.toAdd g 0 • torusAngle, Multiplicative.toAdd g 1 • torusAngle) + z)
    exact measurable_const_add _

private instance : SMulInvariantMeasure (Multiplicative (Fin 2 → ℤ)) IrrationalTorusRot
    (volume : Measure IrrationalTorusRot) where
  measure_preimage_smul g _ hs :=
    ((measurePreserving_add_left (volume : Measure UnitAddCircle)
        (Multiplicative.toAdd g 0 • torusAngle)).prod
      (measurePreserving_add_left (volume : Measure UnitAddCircle)
        (Multiplicative.toAdd g 1 • torusAngle))).measure_preimage hs.nullMeasurableSet

private instance : ErgodicSMul (Multiplicative (Fin 2 → ℤ)) IrrationalTorusRot
    (volume : Measure IrrationalTorusRot) where
  aeconst_of_forall_preimage_smul_ae_eq {s} hs hinv := by
    have _ : (((volume : Measure UnitAddCircle).prod
        (volume : Measure UnitAddCircle))).IsAddLeftInvariant :=
      isAddLeftInvariant_volume_prod_unitAddCircle
    refine aeconst_torus_of_dense_vadd
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle))
      (s := ofTorus ⁻¹' s) hs.nullMeasurableSet ?_
    refine (denseRange_zsmul_torusAngle.prod denseRange_zsmul_torusAngle).mono ?_
    rintro ⟨_, _⟩ ⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩
    exact hinv (Multiplicative.ofAdd ![m, k])

private lemma free_smul_irrationalTorusRot
    (g : Multiplicative (Fin 2 → ℤ)) (z : IrrationalTorusRot) (h : g • z = z) : g = 1 := by
  have h0 : Multiplicative.toAdd g 0 • torusAngle + (toTorus z).1 = (toTorus z).1 :=
    congrArg Prod.fst h
  have h1 : Multiplicative.toAdd g 1 • torusAngle + (toTorus z).2 = (toTorus z).2 :=
    congrArg Prod.snd h
  have hz0 : Multiplicative.toAdd g 0 • torusAngle = 0 :=
    add_right_cancel (h0.trans (zero_add _).symm)
  have hz1 : Multiplicative.toAdd g 1 • torusAngle = 0 :=
    add_right_cancel (h1.trans (zero_add _).symm)
  have hnotfin : ¬ IsOfFinAddOrder torusAngle := addOrderOf_eq_zero_iff.mp addOrderOf_torusAngle
  have hcoord : ∀ {m : ℤ}, m • torusAngle = 0 → m = 0 := fun {m} hm ↦ by
    by_contra hne; exact hnotfin (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m, hne, hm⟩)
  apply Multiplicative.toAdd.injective
  ext i; fin_cases i
  · exact hcoord hz0
  · exact hcoord hz1

private def torusSndBallFn : IrrationalTorusRot → ℝ :=
  fun z ↦ (Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 4)).indicator (fun _ ↦ (1 : ℝ)) (toTorus z).2

private lemma measurable_torusSndBallFn : Measurable torusSndBallFn :=
  (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp measurable_snd

private lemma memLp_top_torusSndBallFn :
    MemLp torusSndBallFn ⊤ (volume : Measure IrrationalTorusRot) := by
  refine MemLp.of_bound measurable_torusSndBallFn.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]; unfold torusSndBallFn
  by_cases hz : (toTorus z).2 ∈ Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 4)
  · rw [Set.indicator_of_mem hz]; norm_num
  · rw [Set.indicator_of_notMem hz]; norm_num

private lemma integral_torusSndBallFn :
    ∫ z, torusSndBallFn z ∂(volume : Measure IrrationalTorusRot) = 1 / 2 := by
  let g₁ : UnitAddCircle → ℝ :=
    (Metric.ball (0 : UnitAddCircle) (1 / 4)).indicator fun _ ↦ (1 : ℝ)
  have hprod : ∫ z : UnitAddCircle × UnitAddCircle, (1 : ℝ) * g₁ z.2 ∂
      ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) =
      (∫ _x : UnitAddCircle, (1 : ℝ) ∂volume) * (∫ y : UnitAddCircle, g₁ y ∂volume) :=
    integral_prod_mul (fun _ : UnitAddCircle ↦ (1 : ℝ)) g₁
  have hg₁_int : ∫ y : UnitAddCircle, g₁ y ∂volume = 1 / 2 := by
    rw [integral_indicator_const (1 : ℝ) Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
      measureReal_def, measure_congr AddCircle.closedBall_ae_eq_ball.symm,
      AddCircle.volume_closedBall]
    have hmin : min (1 : ℝ) (2 * (1 / 4)) = 1 / 2 := by norm_num
    rw [hmin, ENNReal.toReal_ofReal (by norm_num)]
  have h1_int : ∫ _x : UnitAddCircle, (1 : ℝ) ∂volume = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  simp only [one_mul] at hprod
  change ∫ z : UnitAddCircle × UnitAddCircle, g₁ z.2 ∂
    ((volume : Measure UnitAddCircle).prod (volume : Measure UnitAddCircle)) = 1 / 2
  rw [hprod, h1_int, hg₁_int, one_mul]

/-- **Intended-domain rank-$2$ non-vacuity witness**: for $\Gamma_2 = \mathbb{Z}^2$
(`Multiplicative (Fin 2 → ℤ)`), the irrational $\mathbb{Z}^2$-rotation on the standard Borel
probability space $X = (\mathbb{R}/\mathbb{Z})^2$ along the $2$-dimensional boxes
$F_n = [-n, n]^2$ satisfies simultaneously:
- $r(\Gamma_2) = 2$, countability, infiniteness, and discrete amenability;
- Polish standard Borel probability space structure with a nontrivial carrier and a free,
  measurable, measure-preserving, ergodic action of $\Gamma_2$;
- `IsIncreasingTempelmanFolnerSeq F` with $|F_n| = (2n + 1)^2$ and `HasTilingProperty μ F`;
- an explicit observable $f \in L^\infty(\mu) \subseteq L^1(\mu)$ with $0 < \int f\,d\mu < 1$
  whose orbit averages $A_f[F_n \cdot x]$ converge almost everywhere to $\int f\,d\mu$. -/
theorem exists_rank_two_tempelman_tiling_ergodic_witness :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : PolishSpace X) (_ : StandardBorelSpace X) (_ : Nontrivial X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : MulAction (Multiplicative (Fin 2 → ℤ)) X)
      (_ : MeasurableConstSMul (Multiplicative (Fin 2 → ℤ)) X)
      (_ : SMulInvariantMeasure (Multiplicative (Fin 2 → ℤ)) X μ)
      (_ : ErgodicSMul (Multiplicative (Fin 2 → ℤ)) X μ),
      let Γ₂ := Multiplicative (Fin 2 → ℤ)
      let F : ℕ → Finset Γ₂ := fun n ↦
        (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).map
          ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
      freeAbelianRank Γ₂ = 2 ∧
      Countable Γ₂ ∧
      Infinite Γ₂ ∧
      IsDiscreteAmenable Γ₂ ∧
      (∀ (g : Γ₂) (x : X), g • x = x → g = 1) ∧
      IsIncreasingTempelmanFolnerSeq F ∧
      (∀ n : ℕ, (F n).card = (2 * n + 1) ^ 2) ∧
      HasTilingProperty μ F ∧
      ∃ f : X → ℝ, MemLp f ⊤ μ ∧ Integrable f μ ∧
        0 < ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ < 1 ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ orbitAvg f (F n) x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let Γ₂ := Multiplicative (Fin 2 → ℤ)
  have hcount : Countable Γ₂ := Countable.of_equiv (Fin 2 → ℤ) Multiplicative.ofAdd
  have hinf : Infinite Γ₂ := Infinite.of_injective
    (fun m : ℤ ↦ Multiplicative.ofAdd ![m, 0]) fun _ _ hab ↦
      congrArg (fun w : Γ₂ ↦ w.toAdd 0) hab
  have hamen : IsDiscreteAmenable Γ₂ := by
    let _ : Countable Γ₂ := hcount
    exact isDiscreteAmenable_of_commGroup Γ₂
  have hF : IsIncreasingTempelmanFolnerSeq (intBox 2) := isIncreasingTempelmanFolnerSeq_intBox 2
  have hf_int : Integrable torusSndBallFn (volume : Measure IrrationalTorusRot) :=
    memLp_top_torusSndBallFn.integrable le_top
  have hconv := (ergodicSMul_iff_tendsto_orbitAvg_of_isIncreasingTempelmanFolnerSeq
    (μ := (volume : Measure IrrationalTorusRot)) hF).mp inferInstance torusSndBallFn hf_int
  refine ⟨IrrationalTorusRot, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (volume : Measure IrrationalTorusRot), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    freeAbelianRank_multiplicative_fin_int 2, hcount, hinf, hamen,
    free_smul_irrationalTorusRot, hF, card_intBox 2,
    hasTilingProperty_of_isIncreasingTempelmanFolnerSeq hF,
    torusSndBallFn, memLp_top_torusSndBallFn, hf_int, ?_, ?_, hconv⟩ <;>
  · rw [integral_torusSndBallFn]; norm_num

/-- **Growing-tile counterexample without the Følner condition**: on the free, ergodic,
probability-measure-preserving irrational $\mathbb{Z}^2$-rotation on the standard Borel probability
space $(\mathbb{R}/\mathbb{Z})^2$, the horizontal segments
$F_{\mathrm{horiz}}(n) = [-n, n] \times \{0\} \subseteq \mathbb{Z}^2$ satisfy:
- $1 \in F_{\mathrm{horiz}}(n)$ for all $n$, `Monotone`, `IsTempelmanBound F_horiz 2`, and
  $|F_{\mathrm{horiz}}(n)| = 2n + 1 \to \infty$ (while `¬ IsFolnerSeq F_horiz`);
- *every* probability-measure-preserving action of $\mathbb{Z}^2$ on any probability space
  $(Y, \nu)$ satisfies `HasTilingProperty ν F_horiz`;
- yet for an explicit cylinder indicator $f \in L^\infty(\mu) \subseteq L^1(\mu)$ with
  $0 < \int f\,d\mu < 1$, we have $A_f[F_{\mathrm{horiz}}(n) \cdot z] = f(z)$ for all $z$ and $n$,
  so orbit averages fail to converge to $\int f\,d\mu$ everywhere (and hence fail to converge
  almost everywhere). -/
theorem exists_counterexample_tserunyan_growing_without_folner :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : PolishSpace X) (_ : StandardBorelSpace X) (_ : Nontrivial X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : MulAction (Multiplicative (Fin 2 → ℤ)) X)
      (_ : MeasurableConstSMul (Multiplicative (Fin 2 → ℤ)) X)
      (_ : SMulInvariantMeasure (Multiplicative (Fin 2 → ℤ)) X μ)
      (_ : ErgodicSMul (Multiplicative (Fin 2 → ℤ)) X μ)
      (F_horiz : ℕ → Finset (Multiplicative (Fin 2 → ℤ))),
      let Γ₂ := Multiplicative (Fin 2 → ℤ)
      (∀ (g : Γ₂) (x : X), g • x = x → g = 1) ∧
      (∀ n : ℕ, (1 : Γ₂) ∈ F_horiz n) ∧
      Monotone F_horiz ∧
      IsTempelmanBound F_horiz 2 ∧
      (∀ n : ℕ, (F_horiz n).card = 2 * n + 1) ∧
      Tendsto (fun n ↦ (F_horiz n).card) atTop atTop ∧
      ¬ IsFolnerSeq F_horiz ∧
      (∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
        [MulAction Γ₂ Y] [MeasurableConstSMul Γ₂ Y] [SMulInvariantMeasure Γ₂ Y ν],
        HasTilingProperty ν F_horiz) ∧
      HasTilingProperty μ F_horiz ∧
      ∃ f : X → ℝ, MemLp f ⊤ μ ∧ Integrable f μ ∧
        0 < ∫ z, f z ∂μ ∧ ∫ z, f z ∂μ < 1 ∧
        (∀ (z : X) (n : ℕ), orbitAvg f (F_horiz n) z = f z) ∧
        (∀ z : X, ¬ Tendsto (fun n ↦ orbitAvg f (F_horiz n) z) atTop (𝓝 (∫ w, f w ∂μ))) ∧
        ¬ (∀ᵐ z ∂μ, Tendsto (fun n ↦ orbitAvg f (F_horiz n) z) atTop (𝓝 (∫ w, f w ∂μ))) := by
  let Γ₁ := Multiplicative (Fin 1 → ℤ)
  let Γ₂ := Multiplicative (Fin 2 → ℤ)
  let φ : Γ₁ →* Γ₂ :=
    { toFun := fun w ↦ Multiplicative.ofAdd ![w.toAdd 0, 0]
      map_one' := Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl) }
  have hφ : Function.Injective φ := fun _ _ huv ↦ Multiplicative.toAdd.injective <| by
    ext i; rw [Fin.eq_zero i]; exact congrArg (fun w : Γ₂ ↦ w.toAdd 0) huv
  have hinf₁ : Infinite Γ₁ := Infinite.of_injective
    (fun m : ℤ ↦ Multiplicative.ofAdd fun _ ↦ m) fun _ _ hab ↦
      congrArg (fun w : Γ₁ ↦ w.toAdd 0) hab
  let F_horiz : ℕ → Finset Γ₂ := fun n ↦
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).map
      ⟨fun m ↦ Multiplicative.ofAdd ![m, 0], fun _ _ hab ↦
        congrArg (fun w : Γ₂ ↦ w.toAdd 0) hab⟩
  have hF_eq_map : ∀ n : ℕ, F_horiz n = (intBox 1 n).map ⟨φ, hφ⟩ := fun n ↦ by
    ext g
    simp only [F_horiz, intBox, Finset.mem_map, Embedding.coeFn_mk, Fintype.mem_piFinset,
      Finset.mem_Icc]
    exact ⟨fun ⟨m, hm, hmg⟩ ↦ ⟨Multiplicative.ofAdd fun _ ↦ m, ⟨fun _ ↦ m, fun _ ↦ hm, rfl⟩, hmg⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hg⟩ ↦ ⟨v 0, hv 0, hg⟩⟩
  have h1_horiz : ∀ n : ℕ, (1 : Γ₂) ∈ F_horiz n := fun n ↦ by
    rw [hF_eq_map n]; exact Finset.mem_map.mpr ⟨1, one_mem_intBox 1 n, map_one φ⟩
  have hmono_horiz : Monotone F_horiz := fun m n hmn ↦ by
    rw [hF_eq_map m, hF_eq_map n]; exact Finset.map_subset_map.mpr (monotone_intBox 1 hmn)
  have htemp_horiz : IsTempelmanBound F_horiz 2 := by
    refine (isTempelmanBound_iff_of_monotone hmono_horiz 2).mpr fun n ↦ ?_
    have himg : ((F_horiz n : Set Γ₂)⁻¹ * (F_horiz n : Set Γ₂)) =
        φ '' ((intBox 1 n : Set Γ₁)⁻¹ * (intBox 1 n : Set Γ₁)) := by
      rw [hF_eq_map n]; ext z; constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [Set.mem_inv, Finset.mem_coe, Finset.mem_map] at ha
        rw [Finset.mem_coe, Finset.mem_map] at hb
        obtain ⟨u, hu, hφu⟩ := ha; obtain ⟨v, hv, hφv⟩ := hb
        simp only [Embedding.coeFn_mk] at hφu hφv
        exact ⟨u⁻¹ * v, Set.mem_mul.mpr ⟨u⁻¹, Set.mem_inv.mpr (by simpa using hu), v, hv, rfl⟩,
          by rw [map_mul, map_inv, hφu, inv_inv, hφv]⟩
      · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
        rw [Set.mem_inv, Finset.mem_coe] at hu; rw [Finset.mem_coe] at hv; rw [map_mul]
        exact Set.mem_mul.mpr ⟨φ u, Set.mem_inv.mpr
          (by rw [← map_inv, Finset.mem_coe]; exact Finset.mem_map_of_mem _ hu),
          φ v, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv), rfl⟩
    have hbound1 := (isTempelmanBound_iff_of_monotone (monotone_intBox 1) (2 ^ 1)).mp
      (isTempelmanBound_intBox 1) n
    rw [himg, Set.ncard_image_of_injective _ hφ, hF_eq_map n, Finset.card_map]
    simpa using hbound1
  have hcard_horiz : ∀ n : ℕ, (F_horiz n).card = 2 * n + 1 := fun n ↦ by
    rw [hF_eq_map n, Finset.card_map, card_intBox 1 n, pow_one]
  have htend_card : Tendsto (fun n ↦ (F_horiz n).card) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by rw [hcard_horiz]; omega⟩
  have hnot_folner : ¬ IsFolnerSeq F_horiz := fun hfol ↦ by
    obtain ⟨n, hn⟩ := hfol.exists_mem (Multiplicative.ofAdd ![0, 1])
    obtain ⟨_, -, hm_eq⟩ := Finset.mem_map.mp hn
    have h1 : (0 : ℤ) = 1 := congrArg (fun w : Γ₂ ↦ w.toAdd 1) hm_eq
    omega
  have htiling_all : ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
      [MulAction Γ₂ Y] [MeasurableConstSMul Γ₂ Y] [SMulInvariantMeasure Γ₂ Y ν],
      HasTilingProperty ν F_horiz := fun Y _ ν _ _ _ _ ↦ by
    let _ : Infinite Γ₁ := hinf₁
    simpa [funext hF_eq_map] using
      hasTilingProperty_map_of_injective (ν := ν) φ hφ (isIncreasingTempelmanFolnerSeq_intBox 1)
  have horb_eq : ∀ (z : IrrationalTorusRot) (n : ℕ),
      orbitAvg torusSndBallFn (F_horiz n) z = torusSndBallFn z := fun z n ↦ by
    rw [← orbitAvg_const ⟨1, h1_horiz n⟩ (torusSndBallFn z) z, orbitAvg_def, orbitAvg_def]
    refine congrArg _ (Finset.sum_congr rfl fun γ hγ ↦ ?_)
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp hγ
    change torusSndBallFn (ofTorus (m • torusAngle + (toTorus z).1,
      (0 : ℤ) • torusAngle + (toTorus z).2)) = torusSndBallFn z
    simp [torusSndBallFn]
  have hnot_pt : ∀ z : IrrationalTorusRot,
      ¬ Tendsto (fun n ↦ orbitAvg torusSndBallFn (F_horiz n) z) atTop
          (𝓝 (∫ w, torusSndBallFn w ∂(volume : Measure IrrationalTorusRot))) := fun z ↦ by
    rw [integral_torusSndBallFn]; simp_rw [horb_eq z, tendsto_const_nhds_iff]
    unfold torusSndBallFn
    by_cases hz : (toTorus z).2 ∈ Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 4)
    · rw [Set.indicator_of_mem hz]; norm_num
    · rw [Set.indicator_of_notMem hz]; norm_num
  have hnot_ae : ¬ (∀ᵐ z ∂(volume : Measure IrrationalTorusRot),
      Tendsto (fun n ↦ orbitAvg torusSndBallFn (F_horiz n) z) atTop
        (𝓝 (∫ w, torusSndBallFn w ∂(volume : Measure IrrationalTorusRot)))) :=
    fun hae ↦ let ⟨z, hz⟩ := hae.exists; hnot_pt z hz
  have hf_int : Integrable torusSndBallFn (volume : Measure IrrationalTorusRot) :=
    memLp_top_torusSndBallFn.integrable le_top
  refine ⟨IrrationalTorusRot, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (volume : Measure IrrationalTorusRot), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, F_horiz,
    free_smul_irrationalTorusRot, h1_horiz, hmono_horiz, htemp_horiz, hcard_horiz, htend_card,
    hnot_folner, htiling_all, htiling_all IrrationalTorusRot _,
    torusSndBallFn, memLp_top_torusSndBallFn, hf_int, ?_, ?_, horb_eq, hnot_pt, hnot_ae⟩ <;>
  · rw [integral_torusSndBallFn]; norm_num

end RankTwoTorusWitnesses

end Papers.arxiv_1904_10031
