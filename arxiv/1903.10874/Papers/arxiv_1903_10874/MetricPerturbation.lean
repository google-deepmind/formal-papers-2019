module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakop Hakopian, Harutyun Kloyan, "On the
   dimension of spaces of algebraic curves passing through $n$-independent nodes",
   arXiv:1903.10874 (v4), https://arxiv.org/abs/1903.10874. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.PlaneInterpolation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Perturbation Stability and Line-Avoidance Extensions of `n`-Independent Nodes

Formalization of the metric perturbation and simultaneous extension lemmas from Section 2 of
Hakopian and Kloyan, *On the dimension of spaces of algebraic curves passing through
$n$-independent nodes* (`arXiv:1903.10874v4`), together with an algebraic two-node extension
avoiding all secant lines over arbitrary infinite fields. All proofs run under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1903_10874.isIndependent_of_dist_lt`: open-ball perturbation stability of
  `n`-independent node tuples in `EuclideanSpace 𝕜 (Fin 2)` over any `[RCLike 𝕜]` (Lemma 2.2).
* `Papers.arxiv_1903_10874.isIndependent_insert_of_dist_lt`: single-node perturbation stability
  for an `n`-independent insertion `insert (WithLp.ofLp B) X`.
* `Papers.arxiv_1903_10874.exists_eval_ne_zero_of_dist_lt`: nonvanishing of a nonzero bivariate
  polynomial on any open ball in `EuclideanSpace 𝕜 (Fin 2)`.
* `Papers.arxiv_1903_10874.exists_dist_lt_isIndependent_insert`: single-set case (`m = 1`) of
  simultaneous `n`-independent node extension in an open ball.
* `Papers.arxiv_1903_10874.exists_dist_lt_forall_isIndependent_insert`: simultaneous extension
  of finitely many `n`-independent sets of cardinality `< N_n` inside any open ball (Lemma 2.4).
* `Papers.arxiv_1903_10874.lineThrough`: explicit degree-`1` bivariate line through two points
  and its evaluation/symmetry properties.
* `Papers.arxiv_1903_10874.exists_insert_two_avoiding_lines`: algebraic counterpart over any
  infinite field `K`, constructing two new nodes `B₁, B₂` whose join `l₀` avoids all nodes of `X`
  while preserving `n`-independence.
-/

public section

namespace Papers.arxiv_1903_10874

open PaperLib.PlaneInterpolation Module

section MetricPerturbation

/-- **Perturbation stability of `n`-independence** (Lemma 2.2): if `A` is an injective
tuple of `s` nodes in `EuclideanSpace 𝕜 (Fin 2)` (`[RCLike 𝕜]`) whose image is `n`-independent,
then there exists `ε > 0` such that every tuple `A'` with `dist (A i) (A' i) < ε` for all `i` is
injective and has `n`-independent image. -/
theorem isIndependent_of_dist_lt {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜]
    {n s : ℕ} {A : Fin s → EuclideanSpace 𝕜 (Fin 2)}
    (hA_inj : Function.Injective A)
    (hX : IsIndependent 𝕜 n (Finset.univ.image (fun i ↦ WithLp.ofLp (A i)))) :
    ∃ ε > 0, ∀ A' : Fin s → EuclideanSpace 𝕜 (Fin 2),
      (∀ i, dist (A i) (A' i) < ε) →
      Function.Injective A' ∧
        IsIndependent 𝕜 n (Finset.univ.image (fun i ↦ WithLp.ofLp (A' i))) := by
  classical
  have hmem : ∀ i : Fin s,
      WithLp.ofLp (A i) ∈ Finset.univ.image (fun j ↦ WithLp.ofLp (A j)) :=
    fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hp_exists : ∀ j : Fin s, ∃ p : MvPolynomial (Fin 2) 𝕜,
      IsFundamentalPoly 𝕜 n (Finset.univ.image (fun i ↦ WithLp.ofLp (A i)))
        (WithLp.ofLp (A j)) p :=
    fun j ↦ (isIndependent_def 𝕜 n _).mp hX (WithLp.ofLp (A j)) (hmem j)
  choose p hp using hp_exists
  let M : (Fin s → EuclideanSpace 𝕜 (Fin 2)) → Matrix (Fin s) (Fin s) 𝕜 :=
    fun Y ↦ Matrix.of fun i j ↦ MvPolynomial.eval (WithLp.ofLp (Y i)) (p j)
  have hMA : M A = 1 := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.one_apply]
    have hpj := (isFundamentalPoly_def 𝕜 n _ _ _).mp (hp j)
    by_cases hij : i = j
    · subst hij
      simp [hpj.2.2.1]
    · have hne : WithLp.ofLp (A i) ≠ WithLp.ofLp (A j) := fun h ↦
        hij (hA_inj ((WithLp.equiv 2 (Fin 2 → 𝕜)).injective h))
      simp [hij, hpj.2.2.2 (WithLp.ofLp (A i)) (hmem i) hne]
  have hdetA : (M A).det ≠ 0 := by
    rw [hMA, Matrix.det_one]
    exact one_ne_zero
  have hM_cont : Continuous M := by
    refine continuous_matrix fun i j ↦ ?_
    exact (MvPolynomial.continuous_eval (p j)).comp
      ((EuclideanSpace.equiv (Fin 2) 𝕜).continuous.comp (continuous_apply i))
  have hdet_cont : Continuous fun Y ↦ (M Y).det := hM_cont.matrix_det
  have hU_open : IsOpen {Y : Fin s → EuclideanSpace 𝕜 (Fin 2) | (M Y).det ≠ 0} :=
    isOpen_ne.preimage hdet_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hU_open A hdetA
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ :
      ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ {i j : Fin s}, i ≠ j → δ₂ ≤ dist (A i) (A j) / 2 := by
    let offDiag : Finset (Fin s × Fin s) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
    by_cases hne : offDiag.Nonempty
    · refine ⟨(offDiag.inf' hne fun q ↦ dist (A q.1) (A q.2)) / 2, ?_, fun {i j} hij ↦ ?_⟩
      · refine half_pos ((Finset.lt_inf'_iff hne).mpr fun q hq ↦ ?_)
        exact dist_pos.mpr (hA_inj.ne (Finset.mem_filter.mp hq).2)
      · have hmem_od : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hle : offDiag.inf' hne (fun q ↦ dist (A q.1) (A q.2)) ≤ dist (A i) (A j) :=
          (Finset.inf'_le_iff hne).mpr ⟨(i, j), hmem_od, le_rfl⟩
        linarith
    · refine ⟨1, one_pos, fun {i j} hij ↦ ?_⟩
      exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hne
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun A' hdist ↦ ?_⟩
  have hA'_inj : Function.Injective A' := by
    intro i j hij
    by_contra hne
    have h1 : dist (A i) (A' i) < δ₂ := (hdist i).trans_le (min_le_right _ _)
    have h2 : dist (A' j) (A j) < δ₂ := by
      rw [dist_comm]
      exact (hdist j).trans_le (min_le_right _ _)
    have htri : dist (A i) (A j) < δ₂ + δ₂ := by
      calc dist (A i) (A j) ≤ dist (A i) (A' i) + dist (A' i) (A j) := dist_triangle _ _ _
        _ = dist (A i) (A' i) + dist (A' j) (A j) := by rw [hij]
        _ < δ₂ + δ₂ := add_lt_add h1 h2
    have hle := hδ₂_le hne
    linarith
  refine ⟨hA'_inj, ?_⟩
  have hA'_ball : A' ∈ Metric.ball A δ₁ := by
    rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hδ₁_pos]
    intro i
    exact (hdist i).trans_le (min_le_left _ _)
  have hdet' : (M A').det ≠ 0 := hδ₁_ball hA'_ball
  have hinv : M A' * (M A')⁻¹ = 1 := Matrix.mul_nonsing_inv (M A') (isUnit_iff_ne_zero.mpr hdet')
  rw [isIndependent_def]
  intro C hC
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hC
  refine ⟨∑ j : Fin s, (M A')⁻¹ j k • p j, ?_⟩
  rw [isFundamentalPoly_def]
  refine ⟨hC, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ ((isFundamentalPoly_def 𝕜 n _ _ _).mp (hp j)).2.1
  · calc MvPolynomial.eval (WithLp.ofLp (A' k)) (∑ j : Fin s, (M A')⁻¹ j k • p j)
        = ∑ j : Fin s, MvPolynomial.eval (WithLp.ofLp (A' k)) (p j) * (M A')⁻¹ j k := by
          simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = (M A' * (M A')⁻¹) k k := by
          simp only [M, Matrix.mul_apply, Matrix.of_apply]
      _ = 1 := by rw [hinv, Matrix.one_apply_eq]
  · intro D hD hDC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hD
    have hik : i ≠ k := fun h ↦ hDC (by rw [h])
    calc MvPolynomial.eval (WithLp.ofLp (A' i)) (∑ j : Fin s, (M A')⁻¹ j k • p j)
        = ∑ j : Fin s, MvPolynomial.eval (WithLp.ofLp (A' i)) (p j) * (M A')⁻¹ j k := by
          simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = (M A' * (M A')⁻¹) i k := by
          simp only [M, Matrix.mul_apply, Matrix.of_apply]
      _ = 0 := by rw [hinv, Matrix.one_apply_ne hik]

/-- Single-node perturbation corollary of `isIndependent_of_dist_lt`: if `WithLp.ofLp B ∉ X` and
`insert (WithLp.ofLp B) X` is `n`-independent, then every `C` sufficiently close to `B` avoids `X`
and keeps `insert (WithLp.ofLp C) X` `n`-independent. -/
theorem isIndependent_insert_of_dist_lt {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜]
    {n : ℕ} {X : Finset (Fin 2 → 𝕜)} {B : EuclideanSpace 𝕜 (Fin 2)}
    (hBX : WithLp.ofLp B ∉ X)
    (hX : IsIndependent 𝕜 n (insert (WithLp.ofLp B) X)) :
    ∃ ε > 0, ∀ C : EuclideanSpace 𝕜 (Fin 2), dist B C < ε →
      WithLp.ofLp C ∉ X ∧ IsIndependent 𝕜 n (insert (WithLp.ofLp C) X) := by
  let S : Finset (Fin 2 → 𝕜) := insert (WithLp.ofLp B) X
  let e : S ≃ Fin (X.card + 1) := S.equivFinOfCardEq (Finset.card_insert_of_notMem hBX)
  let A : Fin (X.card + 1) → EuclideanSpace 𝕜 (Fin 2) :=
    fun i ↦ WithLp.toLp 2 (e.symm i).1
  have hA_inj : Function.Injective A := by
    intro i j hij
    exact e.symm.injective (Subtype.ext ((WithLp.equiv 2 (Fin 2 → 𝕜)).symm.injective hij))
  have himgA : Finset.univ.image (fun i ↦ WithLp.ofLp (A i)) = S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hz
      refine ⟨e ⟨z, hz⟩, ?_⟩
      simp
  have hX' : IsIndependent 𝕜 n (Finset.univ.image (fun i ↦ WithLp.ofLp (A i))) := by
    rw [himgA]
    exact hX
  obtain ⟨ε, hε, hpert⟩ := isIndependent_of_dist_lt hA_inj hX'
  refine ⟨ε, hε, fun C hBC ↦ ?_⟩
  let i₀ : Fin (X.card + 1) := e ⟨WithLp.ofLp B, Finset.mem_insert_self _ _⟩
  let A' : Fin (X.card + 1) → EuclideanSpace 𝕜 (Fin 2) :=
    fun i ↦ if i = i₀ then C else A i
  have hA'_dist : ∀ i, dist (A i) (A' i) < ε := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hAi₀ : A i₀ = B := by
        apply (WithLp.equiv 2 (Fin 2 → 𝕜)).injective
        simp [A, i₀]
      simp [A', hAi₀, hBC]
    · simp [A', hi, hε]
  obtain ⟨hA'_inj, himg_ind⟩ := hpert A' hA'_dist
  have hCX : WithLp.ofLp C ∉ X := by
    intro hmem
    let i₁ : Fin (X.card + 1) := e ⟨WithLp.ofLp C, Finset.mem_insert_of_mem hmem⟩
    have hi₁_ne : i₁ ≠ i₀ := by
      intro heq
      have hval : WithLp.ofLp C = WithLp.ofLp B :=
        congrArg Subtype.val (e.injective heq)
      exact hBX (hval ▸ hmem)
    have hAi₁ : A' i₁ = C := by
      simp only [A', hi₁_ne, ↓reduceIte, A, i₁]
      simp
    have hAi₀ : A' i₀ = C := by simp [A']
    exact hi₁_ne (hA'_inj (hAi₁.trans hAi₀.symm))
  have himgA' : Finset.univ.image (fun i ↦ WithLp.ofLp (A' i)) = insert (WithLp.ofLp C) X := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = i₀
      · left; simp [A', hi]
      · right
        have hmem : (e.symm i).1 ∈ S := (e.symm i).2
        have hneB : (e.symm i).1 ≠ WithLp.ofLp B := by
          intro heq
          apply hi
          exact e.symm.injective (Subtype.ext (by simp [i₀, heq]))
        simp only [S, Finset.mem_insert] at hmem
        have hval : WithLp.ofLp (A' i) = (e.symm i).1 := by simp [A', hi, A]
        rw [hval]
        exact hmem.resolve_left hneB
    · rintro (rfl | hz)
      · exact ⟨i₀, by simp [A']⟩
      · let i : Fin (X.card + 1) := e ⟨z, Finset.mem_insert_of_mem hz⟩
        have hi : i ≠ i₀ := by
          intro heq
          have hzB : z = WithLp.ofLp B := congrArg Subtype.val (e.injective heq)
          exact hBX (hzB ▸ hz)
        refine ⟨i, ?_⟩
        simp [A', hi, A, i]
  rw [himgA'] at himg_ind
  exact ⟨hCX, himg_ind⟩

/-- Any nonzero bivariate polynomial over `[RCLike 𝕜]` is nonzero at some point inside any open
ball of positive radius in `EuclideanSpace 𝕜 (Fin 2)`. -/
theorem exists_eval_ne_zero_of_dist_lt {𝕜 : Type*} [RCLike 𝕜]
    {p : MvPolynomial (Fin 2) 𝕜} (hp : p ≠ 0)
    (A : EuclideanSpace 𝕜 (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : EuclideanSpace 𝕜 (Fin 2), dist A A' < ε ∧ MvPolynomial.eval (WithLp.ofLp A') p ≠ 0 := by
  let s : Fin 2 → Set 𝕜 := fun i ↦ Metric.ball (A i) (ε / 2)
  have hs : ∀ i : Fin 2, (s i).Infinite := by
    intro i
    let f : ℝ → 𝕜 := fun t ↦ A i + (t : 𝕜)
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
      RCLike.ofReal_injective (add_left_cancel h)
    have hf_sub : f '' Set.Ioo 0 (ε / 2) ⊆ s i := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, RCLike.norm_ofReal,
        abs_of_pos ht.1]
      exact ht.2
    exact ((Set.Ioo_infinite (half_pos hε)).image hf_inj.injOn).mono hf_sub
  have hnot : ¬ ∀ x ∈ Set.pi Set.univ s, MvPolynomial.eval x p = 0 := by
    intro hall
    exact hp (MvPolynomial.funext_set s hs fun x hx ↦ by simp [hall x hx])
  push Not at hnot
  obtain ⟨x, hx_mem, hx_eval⟩ := hnot
  refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
  · have hcoord : ∀ i : Fin 2, dist (A i) (x i) < ε / 2 := fun i ↦ by
      rw [dist_comm]
      exact hx_mem i (Set.mem_univ i)
    have hsq : dist A (WithLp.toLp 2 x) ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      have h0 : dist (A 0) (x 0) ^ 2 < (ε / 2) ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := A 0) (y := x 0), hε]) (hcoord 0)
      have h1 : dist (A 1) (x 1) ^ 2 < (ε / 2) ^ 2 :=
        sq_lt_sq' (by linarith [dist_nonneg (x := A 1) (y := x 1), hε]) (hcoord 1)
      have h2 : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
      simpa using (add_lt_add h0 h1).trans h2
    nlinarith [dist_nonneg (x := A) (y := WithLp.toLp 2 x), hε]
  · simpa using hx_eval

/-- Single-set case (`m = 1`) of Lemma 2.4: an `n`-independent set `X` of cardinality
`< planePolyDim n` can be extended by a node `A'` inside any open ball `Metric.ball A ε`. -/
theorem exists_dist_lt_isIndependent_insert {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜]
    {n : ℕ} {X : Finset (Fin 2 → 𝕜)}
    (hX : IsIndependent 𝕜 n X) (hcard : X.card < planePolyDim n)
    (A : EuclideanSpace 𝕜 (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : EuclideanSpace 𝕜 (Fin 2), dist A A' < ε ∧
      WithLp.ofLp A' ∉ X ∧ IsIndependent 𝕜 n (insert (WithLp.ofLp A') X) := by
  have hpos : 0 < finrank 𝕜 (vanishingSubspace 𝕜 n X) := by
    rw [hX.finrank_vanishingSubspace]
    omega
  have hne_bot : vanishingSubspace 𝕜 n X ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hp_poly_ne : p.1 ≠ 0 := fun h ↦ hp_ne (Subtype.ext h)
  obtain ⟨A', hdist, hA'_eval⟩ := exists_eval_ne_zero_of_dist_lt hp_poly_ne A hε
  obtain ⟨hnot_mem, hX'⟩ := isIndependent_insert_of_vanish hX p.2
    ((mem_vanishingSubspace_iff 𝕜).mp hp_mem) hA'_eval
  exact ⟨A', hdist, hnot_mem, hX'⟩

/-- **Simultaneous `n`-independent extension in an open ball** (Lemma 2.4): given `m`
`n`-independent sets `X i` each of cardinality `< planePolyDim n`, any point `A`, and `ε > 0`,
there exists `A'` with `dist A A' < ε` such that `WithLp.ofLp A' ∉ X i` and
`insert (WithLp.ofLp A') (X i)` is `n`-independent for all `i : Fin m`. -/
theorem exists_dist_lt_forall_isIndependent_insert {𝕜 : Type*} [RCLike 𝕜] [DecidableEq 𝕜]
    {n m : ℕ} (X : Fin m → Finset (Fin 2 → 𝕜))
    (hX : ∀ i, IsIndependent 𝕜 n (X i) ∧ (X i).card < planePolyDim n)
    (A : EuclideanSpace 𝕜 (Fin 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : EuclideanSpace 𝕜 (Fin 2), dist A A' < ε ∧
      ∀ i, WithLp.ofLp A' ∉ X i ∧ IsIndependent 𝕜 n (insert (WithLp.ofLp A') (X i)) := by
  induction m generalizing A ε with
  | zero =>
    exact ⟨A, by rw [dist_self]; exact hε, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨B, hAB, hB⟩ := ih (Fin.init X) (fun i ↦ hX i.castSucc) A (half_pos hε)
    have hδ_exists : ∀ i : Fin m, ∃ δ > 0, ∀ C : EuclideanSpace 𝕜 (Fin 2), dist B C < δ →
        WithLp.ofLp C ∉ X i.castSucc ∧
          IsIndependent 𝕜 n (insert (WithLp.ofLp C) (X i.castSucc)) :=
      fun i ↦ isIndependent_insert_of_dist_lt (hB i).1 (hB i).2
    choose δ hδ_pos hδ_spec using hδ_exists
    let ε' : ℝ := if hm : (Finset.univ : Finset (Fin m)).Nonempty then
      min (ε / 2) (Finset.univ.inf' hm δ) else ε / 2
    have hε'_pos : 0 < ε' := by
      dsimp only [ε']
      split_ifs with hm
      · refine lt_min (half_pos hε) ((Finset.lt_inf'_iff hm).mpr fun i _ ↦ hδ_pos i)
      · exact half_pos hε
    have hε'_le_half : ε' ≤ ε / 2 := by
      dsimp only [ε']
      split_ifs with hm
      · exact min_le_left _ _
      · exact le_rfl
    have hε'_le_δ : ∀ i : Fin m, ε' ≤ δ i := fun i ↦ by
      have hm : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
      dsimp only [ε']
      split_ifs
      exact (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ i))
    obtain ⟨A', hBA', hA'_last⟩ := exists_dist_lt_isIndependent_insert
      (hX (Fin.last m)).1 (hX (Fin.last m)).2 B hε'_pos
    refine ⟨A', ?_, ?_⟩
    · calc dist A A' ≤ dist A B + dist B A' := dist_triangle A B A'
        _ < ε / 2 + ε' := add_lt_add hAB hBA'
        _ ≤ ε / 2 + ε / 2 := add_le_add_right hε'_le_half _
        _ = ε := add_halves ε
    · refine Fin.lastCases hA'_last fun i ↦ ?_
      exact hδ_spec i A' (hBA'.trans_le (hε'_le_δ i))

end MetricPerturbation

section AlgebraicAvoidance

/-- Explicit bivariate linear polynomial passing through two points `P, Q : Fin 2 → K`. -/
@[expose]
noncomputable def lineThrough {K : Type*} [CommRing K] (P Q : Fin 2 → K) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.C (Q 1 - P 1) * (MvPolynomial.X 0 - MvPolynomial.C (P 0)) -
    MvPolynomial.C (Q 0 - P 0) * (MvPolynomial.X 1 - MvPolynomial.C (P 1))

/-- Evaluation formula for `lineThrough P Q` at a point `R`. -/
theorem eval_lineThrough {K : Type*} [CommRing K] (P Q R : Fin 2 → K) :
    MvPolynomial.eval R (lineThrough P Q) =
      (Q 1 - P 1) * (R 0 - P 0) - (Q 0 - P 0) * (R 1 - P 1) := by
  simp [lineThrough]

/-- `lineThrough P Q` vanishes at `P`. -/
theorem eval_lineThrough_left {K : Type*} [CommRing K] (P Q : Fin 2 → K) :
    MvPolynomial.eval P (lineThrough P Q) = 0 := by
  rw [eval_lineThrough]
  ring

/-- `lineThrough P Q` vanishes at `Q`. -/
theorem eval_lineThrough_right {K : Type*} [CommRing K] (P Q : Fin 2 → K) :
    MvPolynomial.eval Q (lineThrough P Q) = 0 := by
  rw [eval_lineThrough]
  ring

/-- Alternating symmetry of `lineThrough` under swapping `Q` and `R`. -/
theorem eval_lineThrough_swap_right {K : Type*} [CommRing K] (P Q R : Fin 2 → K) :
    MvPolynomial.eval R (lineThrough P Q) = -MvPolynomial.eval Q (lineThrough P R) := by
  rw [eval_lineThrough, eval_lineThrough]
  ring

/-- For distinct points `P ≠ Q`, `lineThrough P Q` has exact total degree `1`. -/
theorem isLine_lineThrough {K : Type*} [CommRing K] {P Q : Fin 2 → K} (hPQ : P ≠ Q) :
    IsLine K (lineThrough P Q) := by
  classical
  have hsingle01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hzero0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    simp at h0
  have hzero1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h
    have h1 := DFunLike.congr_fun h 1
    simp at h1
  have hX_le : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    intro i
    rw [MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hmem : lineThrough P Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) K 1 := by
    refine sub_mem ?_ ?_
    · rw [← MvPolynomial.smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (sub_mem ?_ ?_)
      · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (hX_le 0)
      · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (by simp)
    · rw [← MvPolynomial.smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (sub_mem ?_ ?_)
      · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (hX_le 1)
      · exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (by simp)
  have hle : (lineThrough P Q).totalDegree ≤ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mp hmem
  have hexp : lineThrough P Q =
      MvPolynomial.C (Q 1 - P 1) * MvPolynomial.X 0 +
        MvPolynomial.C (-(Q 0 - P 0)) * MvPolynomial.X 1 +
        MvPolynomial.C ((Q 0 - P 0) * P 1 - (Q 1 - P 1) * P 0) := by
    simp only [lineThrough, map_neg, map_sub, map_mul]
    ring
  have hcoeff0 : (lineThrough P Q).coeff (Finsupp.single 0 1) = Q 1 - P 1 := by
    rw [hexp]
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, MvPolynomial.coeff_C]
    simp [hsingle01.symm, hzero0]
  have hcoeff1 : (lineThrough P Q).coeff (Finsupp.single 1 1) = -(Q 0 - P 0) := by
    rw [hexp]
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X, MvPolynomial.coeff_C]
    simp [hsingle01, hzero1]
  have hcoord : P 0 ≠ Q 0 ∨ P 1 ≠ Q 1 := by
    by_contra h
    push Not at h
    apply hPQ
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hge : 1 ≤ (lineThrough P Q).totalDegree := by
    rcases hcoord with h0 | h1
    · have hsupp : Finsupp.single (1 : Fin 2) 1 ∈ (lineThrough P Q).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff1]
        exact neg_ne_zero.mpr (sub_ne_zero.mpr h0.symm)
      have := MvPolynomial.le_totalDegree hsupp
      simpa using this
    · have hsupp : Finsupp.single (0 : Fin 2) 1 ∈ (lineThrough P Q).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff0]
        exact sub_ne_zero.mpr h1.symm
      have := MvPolynomial.le_totalDegree hsupp
      simpa using this
  exact (isLine_def K (lineThrough P Q)).mpr (le_antisymm hle hge)

/-- **Infinite-field two-node line-avoiding extension**: over any infinite field `K`, any
`n`-independent set `X` with `X.card + 2 ≤ planePolyDim n` can be extended by two nodes `B₁, B₂`
whose join `l₀` avoids all nodes of `X` while keeping `insert B₂ (insert B₁ X)` `n`-independent. -/
theorem exists_insert_two_avoiding_lines {K : Type*} [Field K] [Infinite K] [DecidableEq K]
    {n : ℕ} {X : Finset (Fin 2 → K)} (hX : IsIndependent K n X)
    (hcard : X.card + 2 ≤ planePolyDim n) :
    ∃ B₁ B₂ : Fin 2 → K, ∃ l₀ : MvPolynomial (Fin 2) K,
      IsLine K l₀ ∧ B₁ ∉ X ∧ B₂ ∉ insert B₁ X ∧
        IsIndependent K n (insert B₂ (insert B₁ X)) ∧
        MvPolynomial.eval B₁ l₀ = 0 ∧ MvPolynomial.eval B₂ l₀ = 0 ∧
        ∀ A ∈ X, MvPolynomial.eval A l₀ ≠ 0 := by
  have hpos₁ : 0 < finrank K (vanishingSubspace K n X) := by
    rw [hX.finrank_vanishingSubspace]
    omega
  have hne₁ : vanishingSubspace K n X ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos₁
    exact Nat.lt_irrefl 0 hpos₁
  obtain ⟨p₁, hp₁_mem, hp₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₁
  have hp₁_poly_ne : p₁.1 ≠ 0 := fun h ↦ hp₁_ne (Subtype.ext h)
  have hB₁_ex : ∃ B₁ : Fin 2 → K, MvPolynomial.eval B₁ p₁.1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp₁_poly_ne (MvPolynomial.funext fun B ↦ by simp [h B])
  obtain ⟨B₁, hp₁B₁⟩ := hB₁_ex
  obtain ⟨hB₁X, hX₁⟩ := isIndependent_insert_of_vanish hX p₁.2
    ((mem_vanishingSubspace_iff K).mp hp₁_mem) hp₁B₁
  have hpos₂ : 0 < finrank K (vanishingSubspace K n (insert B₁ X)) := by
    rw [hX₁.finrank_vanishingSubspace, Finset.card_insert_of_notMem hB₁X]
    omega
  have hne₂ : vanishingSubspace K n (insert B₁ X) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos₂
    exact Nat.lt_irrefl 0 hpos₂
  obtain ⟨p₂, hp₂_mem, hp₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₂
  have hp₂_poly_ne : p₂.1 ≠ 0 := fun h ↦ hp₂_ne (Subtype.ext h)
  let Q : MvPolynomial (Fin 2) K := p₂.1 * ∏ C ∈ X, lineThrough B₁ C
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero hp₂_poly_ne (Finset.prod_ne_zero_iff.mpr fun C hC ↦ ?_)
    have hCB₁ : B₁ ≠ C := fun h ↦ hB₁X (h ▸ hC)
    exact (isLine_lineThrough hCB₁).ne_zero
  have hB₂_ex : ∃ B₂ : Fin 2 → K, MvPolynomial.eval B₂ Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ_ne (MvPolynomial.funext fun B ↦ by simp [h B])
  obtain ⟨B₂, hQB₂⟩ := hB₂_ex
  simp only [Q, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQB₂
  obtain ⟨hp₂B₂, hlines⟩ := hQB₂
  obtain ⟨hB₂X₁, hX₂⟩ := isIndependent_insert_of_vanish hX₁ p₂.2
    ((mem_vanishingSubspace_iff K).mp hp₂_mem) hp₂B₂
  have hB₁B₂ : B₁ ≠ B₂ := fun h ↦ hB₂X₁ (h ▸ Finset.mem_insert_self B₁ X)
  refine ⟨B₁, B₂, lineThrough B₁ B₂, isLine_lineThrough hB₁B₂, hB₁X, hB₂X₁, hX₂,
    eval_lineThrough_left B₁ B₂, eval_lineThrough_right B₁ B₂, fun A hA ↦ ?_⟩
  rw [eval_lineThrough_swap_right]
  exact neg_ne_zero.mpr (hlines A hA)

end AlgebraicAvoidance

end Papers.arxiv_1903_10874
