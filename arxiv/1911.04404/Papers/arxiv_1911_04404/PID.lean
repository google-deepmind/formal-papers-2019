module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerco van Heerdt, Clemens Kupke, Jurriaan
   Rot, Alexandra Silva, "Learning Weighted Automata over Principal Ideal Domains",
   arXiv:1911.04404, https://arxiv.org/abs/1911.04404. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_04404.Solvability
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Associated
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Learning Weighted Automata over Principal Ideal Domains (Section 6) and Fields (Example 1)

Formalizes Section 6 (`sec:PIDs`, `main.tex:1007-1150`) and Section 4 Example 1 (fields,
`main.tex:828-848`) of arXiv:1911.04404 ("Learning Weighted Automata over Principal Ideal Domains"
by Gerco van Heerdt, Clemens Kupke, Jurriaan Rot, and Alexandra Silva), together with an
unconditional concrete instantiation on `ℤ` (`main.tex:1148`).

## Main results

* `pid_injective_of_surjective_of_finrank_le`: **Lemma 1** (`lem:nakayama`, `main.tex:1035-1043`).
* `pid_finrank_le_of_surjective`, `pid_finrank_lt_of_surjective_not_injective`: **Lemma 2**
  (`lem:quotrank`, `main.tex:1045-1058`).
* `pid_hankelSubmodule_free_finite`, `pid_tableSubmodule_free_and_rank_le`: **Lemma 3**
  (`lem:hankel`, `main.tex:1063-1081`).
* `pid_progressMeasure`, `pid_exists_progressMeasure`: **Proposition 2** (`prop:pidprogress`,
  `main.tex:1084-1092`).
* `pid_hankel_satisfiesACC`: **Proposition 3** (`prop:pidacc`, `main.tex:1095-1112`).
* `pid_isSolvable`: **Proposition 4** (`prop:pidsolvable`, `main.tex:1116-1130`), proved via
  Smith normal form unsolvability certificates and `Computable.find`.
* `euclideanDomain_isSolvable`: Remark on Euclidean domains (`main.tex:1131-1134`).
* `field_isSolvable`, `field_termination`: **Example 1** on computable fields
  (`main.tex:828-848`).
* `pid_algorithm_termination`: **Theorem 3** (`thm:pids`, `main.tex:1138-1146`).
* `int_computableRingOps`, `int_effectiveFactorization`, `int_isSolvable`, `intExampleWFA`,
  `int_theorem3_witness`: unconditional intended-domain instantiation over `ℤ`.
-/

public section

namespace Papers.arxiv_1911_04404

open Finset

/-! ### Section 6: Rank, Hankel Matrix, Progress Measure, and ACC over PIDs -/

section PIDAlgebra

variable {P : Type*} [CommRing P] [IsDomain P] [IsPrincipalIdealRing P]

omit [IsDomain P] in
/-- **Lemma 1** (`lem:nakayama`, `main.tex:1035-1043`): given finitely generated free modules
`M, N` over a PID with `rank(N) ≤ rank(M)`, every surjective linear map `f : N →ₗ[P] M` is
injective. -/
theorem pid_injective_of_surjective_of_finrank_le
    {M N : Type*} [AddCommGroup M] [Module P M] [Module.Finite P M] [Module.Free P M]
    [AddCommGroup N] [Module P N] [Module.Finite P N] [Module.Free P N]
    (f : N →ₗ[P] M) (hf : Function.Surjective f)
    (hrank : Module.finrank P N ≤ Module.finrank P M) :
    Function.Injective f :=
  (OrzechProperty.bijective_of_surjective_of_finrank_le f hf hrank).1

omit [IsDomain P] in
/-- **Lemma 2, part 1** (`lem:quotrank`, `main.tex:1045-1046`): if `f : N →ₗ[P] M` is a surjective
homomorphism of finitely generated free modules over a PID, then `rank(M) ≤ rank(N)`. -/
theorem pid_finrank_le_of_surjective
    {M N : Type*} [AddCommGroup M] [Module P M] [Module.Finite P M] [Module.Free P M]
    [AddCommGroup N] [Module P N] [Module.Finite P N] [Module.Free P N]
    (f : N →ₗ[P] M) (hf : Function.Surjective f) :
    Module.finrank P M ≤ Module.finrank P N := by
  by_contra hlt
  push Not at hlt
  have hinj : Function.Injective f :=
    pid_injective_of_surjective_of_finrank_le f hf (le_of_lt hlt)
  have hEq : Module.finrank P N = Module.finrank P M :=
    (LinearEquiv.ofBijective f ⟨hinj, hf⟩).finrank_eq
  omega

omit [IsDomain P] in
/-- **Lemma 2, part 2** (`lem:quotrank`, `main.tex:1047`): if `f : N →ₗ[P] M` is surjective and
not injective between finitely generated free modules over a PID, then `rank(M) < rank(N)`. -/
theorem pid_finrank_lt_of_surjective_not_injective
    {M N : Type*} [AddCommGroup M] [Module P M] [Module.Finite P M] [Module.Free P M]
    [AddCommGroup N] [Module P N] [Module.Finite P N] [Module.Free P N]
    (f : N →ₗ[P] M) (hf : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Module.finrank P M < Module.finrank P N := by
  by_contra hge
  push Not at hge
  exact hninj (pid_injective_of_surjective_of_finrank_le f hf hge)

omit [IsPrincipalIdealRing P] in
private theorem pi_isTorsionFree (ι : Type*) : Module.IsTorsionFree P (ι → P) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r f hrf ↦ ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    funext i
    have hi : r * f i = 0 := congrFun hrf i
    exact (mul_eq_zero.mp hi).resolve_left hr

private theorem submodule_finrank_le_of_free_finite
    {M : Type*} [AddCommGroup M] [Module P M] [Module.Finite P M] [Module.Free P M]
    (K : Submodule P M) :
    Module.Finite P K ∧ Module.Free P K ∧ Module.finrank P K ≤ Module.finrank P M := by
  classical
  let bM := Module.Free.chooseBasis P M
  have : Finite (Module.Free.ChooseBasisIndex P M) := Module.Finite.finite_basis bM
  have : Fintype (Module.Free.ChooseBasisIndex P M) := Fintype.ofFinite _
  obtain ⟨k, snf⟩ := Submodule.smithNormalForm bM K
  have hFreeK : Module.Free P K := Module.Free.of_basis snf.bN
  have hFinK : Module.Finite P K := Module.Finite.of_basis snf.bN
  have hrankK : Module.finrank P K = k := by
    rw [Module.finrank_eq_card_basis snf.bN, Fintype.card_fin]
  have hrankM : Module.finrank P M = Fintype.card (Module.Free.ChooseBasisIndex P M) :=
    Module.finrank_eq_card_basis bM
  have hle : k ≤ Fintype.card (Module.Free.ChooseBasisIndex P M) := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective snf.f snf.f.injective
  exact ⟨hFinK, hFreeK, by omega⟩

/-- **Lemma 3, Hankel matrix part** (`lem:hankel`, `main.tex:1063-1076`): the Hankel matrix of a
language accepted by an `n`-state WFA over a PID is a finitely generated free module of rank at
most `n`. -/
theorem pid_hankelSubmodule_free_finite {A : Type*} {L : List A → P}
    (hRec : IsRecognizable L) :
    Module.Finite P (hankelSubmodule L) ∧ Module.Free P (hankelSubmodule L) := by
  obtain ⟨n, aut, rfl⟩ := isRecognizable_iff.mp hRec
  let R₀ : Submodule P (Fin n →₀ P) := LinearMap.range aut.reach
  have hR₀ := submodule_finrank_le_of_free_finite (P := P) R₀
  have : Module.Finite P R₀ := hR₀.1
  have : Module.Free P R₀ := hR₀.2.1
  let H := hankelSubmodule aut.language
  let s : R₀ →ₗ[P] H :=
    (aut.obs.comp R₀.subtype).codRestrict H fun ⟨x, hx⟩ ↦ by
      obtain ⟨α, rfl⟩ := hx
      rw [mem_hankelSubmodule_iff, ← aut.obs_comp_reach]
      exact ⟨α, rfl⟩
  have hsurj : Function.Surjective s := by
    rintro ⟨y, hy⟩
    rw [mem_hankelSubmodule_iff, ← aut.obs_comp_reach] at hy
    obtain ⟨α, rfl⟩ := hy
    exact ⟨⟨aut.reach α, ⟨α, rfl⟩⟩, rfl⟩
  have hFinH : Module.Finite P H := Module.Finite.of_surjective s hsurj
  have : Module.IsTorsionFree P (List A → P) := pi_isTorsionFree (P := P) (List A)
  have : Module.IsTorsionFree P H :=
    Subtype.val_injective.moduleIsTorsionFree Subtype.val fun _ _ ↦ rfl
  have hFreeH : Module.Free P H := Module.free_of_finite_type_torsion_free'
  exact ⟨hFinH, hFreeH⟩

/-- **Lemma 3, quantitative rank bound** (`lem:hankel`, `main.tex:1068-1076`): the rank of the
Hankel matrix of an automaton `aut` over a PID is at most the number of states `Fintype.card Q`. -/
theorem pid_hankelSubmodule_finrank_le {A Q : Type*} [Fintype Q] (aut : WFA P A Q) :
    Module.finrank P (hankelSubmodule aut.language) ≤ Fintype.card Q := by
  classical
  let R₀ : Submodule P (Q →₀ P) := LinearMap.range aut.reach
  have hR₀ := submodule_finrank_le_of_free_finite (P := P) R₀
  have : Module.Finite P R₀ := hR₀.1
  have : Module.Free P R₀ := hR₀.2.1
  have hH := pid_hankelSubmodule_free_finite (P := P) (IsRecognizable.of_wfa aut)
  have : Module.Finite P (hankelSubmodule aut.language) := hH.1
  have : Module.Free P (hankelSubmodule aut.language) := hH.2
  let s : R₀ →ₗ[P] hankelSubmodule aut.language :=
    (aut.obs.comp R₀.subtype).codRestrict (hankelSubmodule aut.language) fun ⟨x, hx⟩ ↦ by
      obtain ⟨α, rfl⟩ := hx
      rw [mem_hankelSubmodule_iff, ← aut.obs_comp_reach]
      exact ⟨α, rfl⟩
  have hsurj : Function.Surjective s := by
    rintro ⟨y, hy⟩
    rw [mem_hankelSubmodule_iff, ← aut.obs_comp_reach] at hy
    obtain ⟨α, rfl⟩ := hy
    exact ⟨⟨aut.reach α, ⟨α, rfl⟩⟩, rfl⟩
  have hle1 : Module.finrank P (hankelSubmodule aut.language) ≤ Module.finrank P R₀ :=
    pid_finrank_le_of_surjective s hsurj
  have hrankQ : Module.finrank P (Q →₀ P) = Fintype.card Q := by
    rw [Module.finrank_eq_card_basis (Finsupp.basisSingleOne : Module.Basis Q P (Q →₀ P))]
  exact le_trans hle1 (hrankQ ▸ hR₀.2.2)

/-- **Lemma 3, full statement** (`lem:hankel`, `main.tex:1063-1081`): when targeting a language
accepted by a WFA over a PID, any module generated by an observation table `(R, C)` is finitely
generated and free, and its rank is bounded by the finite rank of the Hankel matrix. -/
theorem pid_tableSubmodule_free_and_rank_le {A : Type*} {L : List A → P}
    (hRec : IsRecognizable L) (R C : Set (List A)) :
    Module.Finite P (tableSubmodule L R C) ∧
    Module.Free P (tableSubmodule L R C) ∧
    Module.finrank P (tableSubmodule L R C) ≤ Module.finrank P (hankelSubmodule L) := by
  have hH := pid_hankelSubmodule_free_finite (P := P) hRec
  have : Module.Finite P (hankelSubmodule L) := hH.1
  have : Module.Free P (hankelSubmodule L) := hH.2
  -- `K := tableInfSubmodule L R ≤ hankelSubmodule L`.
  let Ksub : Submodule P (hankelSubmodule L) :=
    (tableInfSubmodule L R).comap (hankelSubmodule L).subtype
  have hK := submodule_finrank_le_of_free_finite (P := P) Ksub
  have : Module.Finite P Ksub := hK.1
  have : Module.Free P Ksub := hK.2.1
  let res : Ksub →ₗ[P] tableSubmodule L R C :=
    (restrictAllCols C |>.comp ((hankelSubmodule L).subtype.comp Ksub.subtype)).codRestrict
      (tableSubmodule L R C) fun ⟨⟨f, _⟩, hf⟩ ↦ by
        obtain ⟨α, hα⟩ := (mem_tableInfSubmodule_iff _ _ _).mp hf
        change rowInfLin L R α = f at hα
        exact (mem_tableSubmodule_iff _ _ _ _).mpr ⟨α, by
          change rowLin L R C α = restrictAllCols C f
          rw [← hα, restrictAllCols_rowInfLin]⟩
  have hsurj : Function.Surjective res := by
    rintro ⟨g, hg⟩
    obtain ⟨α, rfl⟩ := (mem_tableSubmodule_iff _ _ _ _).mp hg
    have hmemInf : rowInfLin L R α ∈ tableInfSubmodule L R :=
      (mem_tableInfSubmodule_iff _ _ _).mpr ⟨α, rfl⟩
    have hmemH : rowInfLin L R α ∈ hankelSubmodule L :=
      tableInfSubmodule_le_hankel L R hmemInf
    refine ⟨⟨⟨rowInfLin L R α, hmemH⟩, hmemInf⟩, ?_⟩
    apply Subtype.ext
    exact restrictAllCols_rowInfLin L R C α
  have hFinN : Module.Finite P (tableSubmodule L R C) := Module.Finite.of_surjective res hsurj
  have : Module.IsTorsionFree P (↥C → P) := pi_isTorsionFree (P := P) ↥C
  have : Module.IsTorsionFree P (tableSubmodule L R C) :=
    Subtype.val_injective.moduleIsTorsionFree Subtype.val fun _ _ ↦ rfl
  have hFreeN : Module.Free P (tableSubmodule L R C) := Module.free_of_finite_type_torsion_free'
  have hrank : Module.finrank P (tableSubmodule L R C) ≤ Module.finrank P Ksub :=
    pid_finrank_le_of_surjective res hsurj
  exact ⟨hFinN, hFreeN, le_trans hrank hK.2.2⟩

/-- **Proposition 2** (`prop:pidprogress`, `main.tex:1084-1092`), constructive progress measure:
assigning `size(S, E) = finrank P (tableSubmodule L S E)` yields a progress measure for any
language accepted by a WFA over a PID. -/
noncomputable def pid_progressMeasure {A : Type*} {L : List A → P}
    (hRec : IsRecognizable L) : ProgressMeasure L where
  size T := Module.finrank P (tableSubmodule L T.rows T.cols)
  bounded := ⟨Module.finrank P (hankelSubmodule L), fun T ↦
    (pid_tableSubmodule_free_and_rank_le hRec T.rows T.cols).2.2⟩
  strict_mono R E₁ E₂ s₁ s₂ hsub heq hne := by
    have h1 := pid_tableSubmodule_free_and_rank_le (P := P) hRec R E₁
    have h2 := pid_tableSubmodule_free_and_rank_le (P := P) hRec R E₂
    have : Module.Finite P (tableSubmodule L R E₁) := h1.1
    have : Module.Free P (tableSubmodule L R E₁) := h1.2.1
    have : Module.Finite P (tableSubmodule L R E₂) := h2.1
    have : Module.Free P (tableSubmodule L R E₂) := h2.2.1
    let π : tableSubmodule L R E₂ →ₗ[P] tableSubmodule L R E₁ :=
      ((restrictCols (Finset.coe_subset.mpr hsub)).comp (tableSubmodule L R E₂).subtype).codRestrict
        (tableSubmodule L R E₁) fun ⟨f, hf⟩ ↦ by
          obtain ⟨α, rfl⟩ := (mem_tableSubmodule_iff _ _ _ _).mp hf
          exact (mem_tableSubmodule_iff _ _ _ _).mpr ⟨α, by
            change rowLin L R E₁ α = restrictCols _ (rowLin L R E₂ α)
            rw [restrictCols_rowLin]⟩
    have hsurj : Function.Surjective π := by
      rintro ⟨g, hg⟩
      obtain ⟨α, rfl⟩ := (mem_tableSubmodule_iff _ _ _ _).mp hg
      refine ⟨⟨rowLin L R E₂ α, (mem_tableSubmodule_iff _ _ _ _).mpr ⟨α, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact restrictCols_rowLin L R _ α
    have hninj : ¬ Function.Injective π := by
      intro hinj
      have hEqπ : π ⟨rowLin L R E₂ s₁, (mem_tableSubmodule_iff _ _ _ _).mpr ⟨s₁, rfl⟩⟩ =
          π ⟨rowLin L R E₂ s₂, (mem_tableSubmodule_iff _ _ _ _).mpr ⟨s₂, rfl⟩⟩ := by
        apply Subtype.ext
        change restrictCols _ (rowLin L R E₂ s₁) = restrictCols _ (rowLin L R E₂ s₂)
        rw [restrictCols_rowLin, restrictCols_rowLin, heq]
      exact hne (congrArg Subtype.val (hinj hEqπ))
    exact pid_finrank_lt_of_surjective_not_injective π hsurj hninj

/-- **Proposition 2** (`prop:pidprogress`, `main.tex:1084-1086`), existential form: there exists a
progress measure for any language accepted by a WFA over a PID. -/
theorem pid_exists_progressMeasure {A : Type*} {L : List A → P} (hRec : IsRecognizable L) :
    Nonempty (ProgressMeasure L) :=
  ⟨pid_progressMeasure hRec⟩

/-- **Proposition 3** (`prop:pidacc`, `main.tex:1095-1112`): the Hankel matrix of a language
accepted by a WFA over a PID satisfies the ascending chain condition. -/
theorem pid_hankel_satisfiesACC {A : Type*} {L : List A → P} (hRec : IsRecognizable L) :
    SatisfiesACC P (hankelSubmodule L) := by
  have hFin : Module.Finite P (hankelSubmodule L) :=
    (pid_hankelSubmodule_free_finite (P := P) hRec).1
  have : IsNoetherian P (hankelSubmodule L) := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact (satisfiesACC_iff_isNoetherian P (hankelSubmodule L)).mpr this

end PIDAlgebra

/-! ### Section 6: PID Solvability via Smith Normal Form Certificates (`prop:pidsolvable`) -/

section PIDSolvability

variable {P : Type*} [CommRing P] [IsDomain P] [IsPrincipalIdealRing P]

/-- Tuple type for a finite unsolvability certificate `(y, d, q, g, s, t, d', c')` over a PID `P`.
-/
abbrev UnsolvableCert (P : Type*) := List P × P × List P × P × P × P × P × P

/-- Certificate predicate characterizing unsolvability of a finite linear system `(rows, b)` over
a PID `P`: `yᵀ · rows[j] = d * q[j]` for all `j`, `g = s * d + t * (yᵀ · b)`, `d = g * d'`,
`yᵀ · b = g * c'`, `g ≠ 0`, and `¬ IsUnit d'`. -/
def IsUnsolvableCert (rows : List (List P)) (b : List P) (cert : UnsolvableCert P) : Prop :=
  let y := cert.1
  let d := cert.2.1
  let q := cert.2.2.1
  let g := cert.2.2.2.1
  let s := cert.2.2.2.2.1
  let t := cert.2.2.2.2.2.1
  let d' := cert.2.2.2.2.2.2.1
  let c' := cert.2.2.2.2.2.2.2
  let yb := (List.zipWith (· * ·) y b).sum
  y.length = b.length ∧
  q.length = rows.length ∧
  (∀ (j : ℕ) (hj : j < rows.length),
    (List.zipWith (· * ·) y rows[j]).sum = d * q.getD j 0) ∧
  g = s * d + t * yb ∧
  d = g * d' ∧
  yb = g * c' ∧
  g ≠ 0 ∧
  ¬ IsUnit d'

private theorem list_zipWith_mul_sum_fin {R : Type*} [Semiring R] (u v : List R)
    (hlen : u.length = v.length) :
    (List.zipWith (· * ·) u v).sum = ∑ i : Fin v.length, u.getD i.1 0 * v[i.1] := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases u with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.zipWith_cons_cons, List.sum_cons, ih cs hlen]
      change _ = ∑ i : Fin (as.length + 1), (c :: cs).getD i.1 0 * (a :: as)[i.1]
      rw [Fin.sum_univ_succ]
      simp

private theorem zipWith_col_sum_fin {R : Type*} [Semiring R] (x : List R)
    (rows : List (List R)) (i : ℕ) (hlen : x.length = rows.length) :
    (List.zipWith (fun c r ↦ c * r.getD i 0) x rows).sum =
      ∑ j : Fin rows.length, x.getD j.1 0 * (rows[j.1]).getD i 0 := by
  induction rows generalizing x with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases x with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.zipWith_cons_cons, List.sum_cons, ih cs hlen]
      change _ = ∑ j : Fin (rs.length + 1), (c :: cs).getD j.1 0 * (r :: rs)[j.1].getD i 0
      rw [Fin.sum_univ_succ]
      simp

omit [IsPrincipalIdealRing P] in
/-- Soundness of `IsUnsolvableCert`: if a certificate exists for a rectangular linear system
`(rows, b)` over a domain `P`, then no solution exists. -/
theorem not_exists_sol_of_cert (rows : List (List P)) (b : List P)
    (hrect : ∀ r ∈ rows, r.length = b.length)
    (cert : UnsolvableCert P) (hcert : IsUnsolvableCert rows b cert) :
    ¬ ∃ x : List P, IsLinearSol rows b x := by
  rcases cert with ⟨y, d, q, g, s, t, d', c'⟩
  dsimp only [IsUnsolvableCert] at hcert
  rcases hcert with ⟨hylen, hqlen, hrowEq, hgEq, hdEq, hybEq, hgNe, hd'NotUnit⟩
  rintro ⟨x, hx⟩
  obtain ⟨hxlen, hxcol⟩ := (isLinearSol_iff _ _ _).mp hx
  -- Compute `yᵀ · b = d * (∑ j, x[j] * q[j])`.
  have hyb_eq : (List.zipWith (· * ·) y b).sum =
      d * ∑ j : Fin rows.length, x.getD j.1 0 * q.getD j.1 0 := by
    rw [list_zipWith_mul_sum_fin y b hylen]
    calc ∑ i : Fin b.length, y.getD i.1 0 * b[i.1]
        = ∑ i : Fin b.length,
            y.getD i.1 0 * (∑ j : Fin rows.length, x.getD j.1 0 * (rows[j.1]).getD i.1 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hxcol i.1 i.2, zipWith_col_sum_fin x rows i.1 hxlen]
      _ = ∑ i : Fin b.length, ∑ j : Fin rows.length,
            x.getD j.1 0 * (y.getD i.1 0 * (rows[j.1]).getD i.1 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin rows.length, ∑ i : Fin b.length,
            x.getD j.1 0 * (y.getD i.1 0 * (rows[j.1]).getD i.1 0) := Finset.sum_comm
      _ = ∑ j : Fin rows.length, x.getD j.1 0 * (d * q.getD j.1 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          have hlenj : rows[j.1].length = b.length := hrect rows[j.1] (List.getElem_mem j.2)
          have hyl : y.length = rows[j.1].length := hylen.trans hlenj.symm
          have hjEq := hrowEq j.1 j.2
          rw [list_zipWith_mul_sum_fin y rows[j.1] hyl] at hjEq
          rw [← hjEq]
          refine Fintype.sum_equiv (finCongr hlenj.symm) _ _ fun i ↦ ?_
          have hi : i.1 < rows[j.1].length := by rw [hlenj]; exact i.2
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      _ = d * ∑ j : Fin rows.length, x.getD j.1 0 * q.getD j.1 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  set w : P := ∑ j : Fin rows.length, x.getD j.1 0 * q.getD j.1 0
  have hmul : g * 1 = g * (d' * (s + t * w)) := by
    calc g * 1 = g := mul_one g
      _ = s * d + t * (d * w) := by rw [hgEq, hyb_eq]
      _ = d * (s + t * w) := by ring
      _ = g * (d' * (s + t * w)) := by rw [hdEq, mul_assoc]
  have h1 : 1 = d' * (s + t * w) := mul_left_cancel₀ hgNe hmul
  exact hd'NotUnit (isUnit_iff_exists_inv.mpr ⟨s + t * w, h1.symm⟩)

/-- Completeness of `IsUnsolvableCert`: over any PID `P`, every unsolvable rectangular linear
system `(rows, b)` admits a finite unsolvability certificate, constructed via Mathlib's
`Submodule.smithNormalForm`. -/
theorem exists_cert_of_not_exists_sol (rows : List (List P)) (b : List P)
    (hrect : ∀ r ∈ rows, r.length = b.length)
    (hnosol : ¬ ∃ x : List P, IsLinearSol rows b x) :
    ∃ cert : UnsolvableCert P, IsUnsolvableCert rows b cert := by
  classical
  let n := rows.length
  let m := b.length
  let T : (Fin n → P) →ₗ[P] (Fin m → P) :=
    { toFun := fun v i ↦ ∑ j : Fin n, v j * (rows[j.1]).getD i.1 0
      map_add' := fun v₁ v₂ ↦ by
        funext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let bVec : Fin m → P := fun i ↦ b[i.1]
  have hbNotMem : bVec ∉ LinearMap.range T := by
    rintro ⟨v, hv⟩
    refine hnosol ⟨List.ofFn v, (isLinearSol_iff _ _ _).mpr ⟨by simp [n], fun i hi ↦ ?_⟩⟩
    rw [zipWith_col_sum_fin (List.ofFn v) rows i (by simp [n])]
    have hvi := congrFun hv ⟨i, hi⟩
    change _ = bVec ⟨i, hi⟩
    rw [← hvi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < (List.ofFn v).length := by simp [n]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  -- Apply Mathlib's Smith normal form to `range T ≤ (Fin m → P)`.
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm (Pi.basisFun P (Fin m)) (LinearMap.range T)
  let c : Fin m → P := snf.bM.repr bVec
  -- Helper: represent any functional `φ : (Fin m → P) →ₗ[P] P` as a list `y` of length `m`.
  have hfunc : ∀ φ : (Fin m → P) →ₗ[P] P,
      let y : List P := List.ofFn fun l : Fin m ↦ φ (Pi.single l (1 : P))
      y.length = b.length ∧
      (∀ v : Fin m → P, ∑ l : Fin m, y.getD l.1 0 * v l = φ v) := by
    intro φ
    refine ⟨by simp [m], fun v ↦ ?_⟩
    have hv_sum : v = ∑ l : Fin m, v l • Pi.single l (1 : P) := by
      ext k
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    conv_rhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : l.1 < (List.ofFn fun l' : Fin m ↦ φ (Pi.single l' (1 : P))).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
      List.getElem_ofFn, map_smul, smul_eq_mul, mul_comm]
  -- Either some coordinate outside `range snf.f` is nonzero, or a diagonal entry fails to divide.
  have hcases : (∃ i : Fin m, i ∉ Set.range snf.f ∧ c i ≠ 0) ∨
      (∃ k : Fin r, ¬ snf.a k ∣ c (snf.f k)) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hzero_out, hdvd⟩
    choose w hw using hdvd
    have hb_in : bVec ∈ LinearMap.range T := by
      have hdecomp : bVec = ∑ k : Fin r, w k • (snf.bN k : Fin m → P) := by
        rw [← snf.bM.sum_repr bVec]
        have hsum_range : ∑ i : Fin m, c i • snf.bM i =
            ∑ i ∈ Finset.univ.image snf.f, c i • snf.bM i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hnot : i ∉ Set.range snf.f := by
            intro hmem
            obtain ⟨k, rfl⟩ := hmem
            exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
          simp [hzero_out i hnot]
        rw [show (∑ i : Fin m, (snf.bM.repr bVec) i • snf.bM i) =
            ∑ i : Fin m, c i • snf.bM i from rfl, hsum_range,
            Finset.sum_image (fun k₁ _ k₂ _ h ↦ snf.f.injective h)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [snf.snf k, hw k, mul_comm, mul_smul]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (w k) (snf.bN k).2
    exact hbNotMem hb_in
  -- Helper: evaluate `yᵀ · rows[j]` via `φ (T (Pi.single j 1))`.
  have hrow_dot : ∀ (φ : (Fin m → P) →ₗ[P] P) (j : ℕ) (hj : j < rows.length),
      let y := List.ofFn fun l : Fin m ↦ φ (Pi.single l (1 : P))
      (List.zipWith (· * ·) y rows[j]).sum = φ (T (Pi.single ⟨j, hj⟩ (1 : P))) := by
    intro φ j hj y
    have hlenj : rows[j].length = b.length := hrect rows[j] (List.getElem_mem hj)
    have hyl : y.length = rows[j].length := by simp [y, m, hlenj]
    rw [list_zipWith_mul_sum_fin y rows[j] hyl, ← (hfunc φ).2 (T (Pi.single ⟨j, hj⟩ (1 : P)))]
    refine Fintype.sum_equiv (finCongr hlenj) _ _ fun l ↦ ?_
    have hT : T (Pi.single ⟨j, hj⟩ (1 : P)) (finCongr hlenj l) = rows[j][l.1] := by
      change ∑ j' : Fin n, Pi.single (M := fun _ : Fin n ↦ P) (⟨j, hj⟩ : Fin n) (1 : P) j' *
        (rows[j'.1]).getD l.1 0 = rows[j][l.1]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
      · simp [List.getD_eq_getElem?_getD]
      · intro j' _ hj'
        simp [hj']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hT]
    rfl
  rcases hcases with ⟨i, hi_out, hci_ne⟩ | ⟨k, hndvd⟩
  · -- Case 1: `i ∉ range snf.f` and `c i ≠ 0`.
    let φ : (Fin m → P) →ₗ[P] P := snf.bM.coord i
    let y : List P := List.ofFn fun l : Fin m ↦ φ (Pi.single l (1 : P))
    have hyb : (List.zipWith (· * ·) y b).sum = c i := by
      rw [list_zipWith_mul_sum_fin y b (hfunc φ).1]
      exact (hfunc φ).2 bVec
    refine ⟨(y, 0, List.replicate n 0, c i, 0, 1, 0, 1), ?_⟩
    refine ⟨(hfunc φ).1, by simp [n], fun j hj ↦ ?_, ?_, ?_, ?_, hci_ne, not_isUnit_zero⟩
    · rw [hrow_dot φ j hj, zero_mul]
      exact snf.le_ker_coord_of_notMem_range hi_out ⟨Pi.single ⟨j, hj⟩ (1 : P), rfl⟩
    · simp [hyb]
    · simp
    · simp [hyb]
  · -- Case 2: `k : Fin r` with `¬ snf.a k ∣ c (snf.f k)`.
    let φ : (Fin m → P) →ₗ[P] P := snf.bM.coord (snf.f k)
    let y : List P := List.ofFn fun l : Fin m ↦ φ (Pi.single l (1 : P))
    let d : P := snf.a k
    let ybVal : P := c (snf.f k)
    let q : List P := List.ofFn fun j : Fin n ↦
      snf.bN.coord k ⟨T (Pi.single j (1 : P)), ⟨Pi.single j (1 : P), rfl⟩⟩
    have hyb : (List.zipWith (· * ·) y b).sum = ybVal := by
      rw [list_zipWith_mul_sum_fin y b (hfunc φ).1]
      exact (hfunc φ).2 bVec
    let I : Ideal P := Ideal.span ({d, ybVal} : Set P)
    let g : P := Submodule.IsPrincipal.generator I
    have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
    obtain ⟨s, r', hr', hs⟩ := Submodule.mem_span_insert.mp hg_mem
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hr'
    have hg_eq : g = s * d + t * ybVal := by simpa [smul_eq_mul] using hs
    have hd_dvd : g ∣ d :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (by simp))
    have hyb_dvd : g ∣ ybVal :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (by simp))
    obtain ⟨d', hd'⟩ := hd_dvd
    obtain ⟨c', hc'⟩ := hyb_dvd
    have hg_ne : g ≠ 0 := by
      intro hg0
      rw [hg0, zero_mul] at hd' hc'
      exact hndvd ⟨0, by simp [d, ybVal, hd', hc']⟩
    have hd'_notUnit : ¬ IsUnit d' := by
      intro hu
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
      refine hndvd ⟨u * c', ?_⟩
      change ybVal = d * (u * c')
      calc ybVal = g * c' := hc'
        _ = g * (d' * u) * c' := by rw [hu, mul_one]
        _ = (g * d') * (u * c') := by ring
        _ = d * (u * c') := by rw [← hd']
    refine ⟨(y, d, q, g, s, t, d', c'), ?_⟩
    refine ⟨(hfunc φ).1, by simp [q, n], fun j hj ↦ ?_, ?_, hd', ?_, hg_ne, hd'_notUnit⟩
    · rw [hrow_dot φ j hj]
      have hcoord := LinearMap.congr_fun (snf.coord_apply_embedding_eq_smul_coord (i := k))
        ⟨T (Pi.single ⟨j, hj⟩ (1 : P)), ⟨Pi.single ⟨j, hj⟩ (1 : P), rfl⟩⟩
      have hqj : q.getD j 0 =
          snf.bN.coord k ⟨T (Pi.single ⟨j, hj⟩ (1 : P)), ⟨Pi.single ⟨j, hj⟩ (1 : P), rfl⟩⟩ := by
        have hjq : j < q.length := by simp [q, n, hj]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjq]
        simp [q]
      rw [hqj]
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.smul_apply,
        smul_eq_mul] using hcoord
    · rw [hyb]; exact hg_eq
    · rw [hyb]; exact hc'

omit [IsDomain P] [IsPrincipalIdealRing P] in
private theorem computablePred_isUnsolvableCert [Primcodable P]
    (hOps : ComputableSemiringOps P) (hUnit : ComputablePred (IsUnit (M := P))) :
    ComputablePred (fun p : (List (List P) × List P) × UnsolvableCert P ↦
      IsUnsolvableCert p.1.1 p.1.2 p.2) := by
  classical
  -- Helper projections from `p : (List (List P) × List P) × UnsolvableCert P`.
  let pRows : (List (List P) × List P) × UnsolvableCert P → List (List P) := fun p ↦ p.1.1
  let pB : (List (List P) × List P) × UnsolvableCert P → List P := fun p ↦ p.1.2
  let pY : (List (List P) × List P) × UnsolvableCert P → List P := fun p ↦ p.2.1
  let pD : (List (List P) × List P) × UnsolvableCert P → P := fun p ↦ p.2.2.1
  let pQ : (List (List P) × List P) × UnsolvableCert P → List P := fun p ↦ p.2.2.2.1
  let pG : (List (List P) × List P) × UnsolvableCert P → P := fun p ↦ p.2.2.2.2.1
  let pS : (List (List P) × List P) × UnsolvableCert P → P := fun p ↦ p.2.2.2.2.2.1
  let pT : (List (List P) × List P) × UnsolvableCert P → P := fun p ↦ p.2.2.2.2.2.2.1
  let pD' : (List (List P) × List P) × UnsolvableCert P → P := fun p ↦ p.2.2.2.2.2.2.2.1
  let pC' : (List (List P) × List P) × UnsolvableCert P → P := fun p ↦ p.2.2.2.2.2.2.2.2
  have hRows : Computable pRows := Computable.fst.comp Computable.fst
  have hB : Computable pB := Computable.snd.comp Computable.fst
  have hY : Computable pY := Computable.fst.comp Computable.snd
  have hD : Computable pD := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hQ : Computable pQ :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hG : Computable pG :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hS : Computable pS :=
    Computable.fst.comp
      (Computable.snd.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hT : Computable pT :=
    Computable.fst.comp
      (Computable.snd.comp
        (Computable.snd.comp
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  have hD' : Computable pD' :=
    Computable.fst.comp
      (Computable.snd.comp
        (Computable.snd.comp
          (Computable.snd.comp
            (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))
  have hC' : Computable pC' :=
    Computable.snd.comp
      (Computable.snd.comp
        (Computable.snd.comp
          (Computable.snd.comp
            (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))
  have hDot : Computable₂ (fun u v : List P ↦ (List.zipWith (· * ·) u v).sum) := by
    refine Computable₂.mk ?_
    have hFst : Computable (fun p : List P × List P ↦ p.1) := Computable.fst
    have hSnd : Computable (fun p : List P × List P ↦ p.2) := Computable.snd
    have hL : Computable (fun z : (List P × List P) × (P × P) ↦ z.2.1) :=
      Computable.fst.comp Computable.snd
    have hR : Computable (fun z : (List P × List P) × (P × P) ↦ z.2.2) :=
      Computable.snd.comp Computable.snd
    have hMul : Computable₂ (fun (_ : List P × List P) (q : P × P) ↦ q.1 * q.2) :=
      Computable₂.mk (hOps.mul_computable.comp hL hR)
    have hZip := computable_list_zipWith hFst hSnd hMul
    exact ((computable_list_sum hOps).comp hZip).of_eq fun _ ↦ rfl
  have hYB : Computable fun p ↦ (List.zipWith (· * ·) (pY p) (pB p)).sum :=
    hDot.comp hY hB
  let rowCheck : ((List (List P) × List P) × UnsolvableCert P) → ℕ → Bool := fun p j ↦
    decide ((List.zipWith (· * ·) (pY p) ((pRows p).getD j [])).sum =
      pD p * (pQ p).getD j 0)
  have hRowCheck : Computable₂ rowCheck := by
    refine Computable₂.mk ?_
    exact computable_decide_eq.comp
      (hDot.comp (hY.comp Computable.fst)
        ((computable_list_getD ([] : List P)).comp (hRows.comp Computable.fst) Computable.snd))
      (hOps.mul_computable.comp (hD.comp Computable.fst)
        ((computable_list_getD (0 : P)).comp (hQ.comp Computable.fst) Computable.snd))
  let check : (List (List P) × List P) × UnsolvableCert P → Bool := fun p ↦
    decide ((pY p).length = (pB p).length) &&
    decide ((pQ p).length = (pRows p).length) &&
    (List.range (pRows p).length).all (rowCheck p) &&
    decide (pG p = pS p * pD p + pT p * (List.zipWith (· * ·) (pY p) (pB p)).sum) &&
    decide (pD p = pG p * pD' p) &&
    decide ((List.zipWith (· * ·) (pY p) (pB p)).sum = pG p * pC' p) &&
    !(decide (pG p = 0)) &&
    !(decide (IsUnit (pD' p)))
  have hcheck : Computable check := by
    have c1 := computable_decide_eq.comp (Computable.list_length.comp hY)
      (Computable.list_length.comp hB)
    have c2 := computable_decide_eq.comp (Computable.list_length.comp hQ)
      (Computable.list_length.comp hRows)
    have c3 := computable_list_all
      (Primrec.list_range.to_comp.comp (Computable.list_length.comp hRows)) hRowCheck
    have c4 := computable_decide_eq.comp hG
      (hOps.add_computable.comp (hOps.mul_computable.comp hS hD)
        (hOps.mul_computable.comp hT hYB))
    have c5 := computable_decide_eq.comp hD (hOps.mul_computable.comp hG hD')
    have c6 := computable_decide_eq.comp hYB (hOps.mul_computable.comp hG hC')
    have c7 := Primrec.not.to_comp.comp (computable_decide_eq.comp hG (Computable.const (0 : P)))
    have c8 := Primrec.not.to_comp.comp (hUnit.decide.comp hD')
    exact Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp
            (Primrec.and.to_comp.comp
              (Primrec.and.to_comp.comp
                (Primrec.and.to_comp.comp c1 c2) c3) c4) c5) c6) c7) c8
  refine ComputablePred.computable_iff.mpr ⟨check, hcheck, ?_⟩
  funext ⟨⟨rows, b⟩, ⟨y, d, q, g, s, t, d', c'⟩⟩
  apply propext
  simp only [check, rowCheck, pRows, pB, pY, pD, pQ, pG, pS, pT, pD', pC',
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true, List.mem_range, IsUnsolvableCert]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, fun j hj ↦ ?_⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    have h3j := h3 j hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h3j
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    refine ⟨h1, h2, fun j hj ↦ ?_, h4, h5, h6, h7, h8⟩
    have h3j := h3 j hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h3j

/-- Core PID solvability engine: any PID `P` with computable semiring operations and computable
unit predicate `IsUnit` is solvable (`def:solvability`). -/
theorem pid_isSolvable_of_computablePred_isUnit [Primcodable P]
    (hOps : ComputableSemiringOps P) (hUnit : ComputablePred (IsUnit (M := P))) :
    IsSolvable P := by
  classical
  let W := List P ⊕ UnsolvableCert P
  have hSolPred := computablePred_isLinearSol hOps
  have hCertPred := computablePred_isUnsolvableCert (P := P) hOps hUnit
  let isRect : List (List P) × List P → Bool := fun p ↦
    p.1.all fun r ↦ decide (r.length = p.2.length)
  have hRectComp : Computable isRect := by
    refine computable_list_all Computable.fst ?_
    refine Computable₂.mk ?_
    exact computable_decide_eq.comp (Computable.list_length.comp Computable.snd)
      (Computable.list_length.comp (Computable.snd.comp Computable.fst))
  let checkCode : (List (List P) × List P) × ℕ → Bool := fun pk ↦
    !(isRect pk.1) ||
    Option.casesOn (Encodable.decode (α := W) pk.2) false fun w ↦
      Sum.casesOn w (fun x ↦ decide (IsLinearSol pk.1.1 pk.1.2 x))
        (fun cert ↦ decide (IsUnsolvableCert pk.1.1 pk.1.2 cert))
  have hCheckComp : Computable checkCode := by
    let Q := (List (List P) × List P) × ℕ
    have hNotRect : Computable fun pk : Q ↦ !(isRect pk.1) :=
      Primrec.not.to_comp.comp (hRectComp.comp Computable.fst)
    have hDec : Computable fun pk : Q ↦ Encodable.decode (α := W) pk.2 :=
      Computable.decode.comp Computable.snd
    have hInl : Computable₂ (fun (pk : Q) (x : List P) ↦ decide (IsLinearSol pk.1.1 pk.1.2 x)) := by
      have h1 : Computable fun z : Q × List P ↦ z.1.1 :=
        Computable.fst.comp Computable.fst
      have h2 : Computable fun z : Q × List P ↦ z.2 := Computable.snd
      have hpair : Computable fun z : Q × List P ↦ (z.1.1, z.2) := Computable.pair h1 h2
      have hcomp := Computable.comp hSolPred.decide hpair
      exact Computable₂.mk (hcomp.of_eq fun _ ↦ rfl)
    have hInr : Computable₂ (fun (pk : Q) (cert : UnsolvableCert P) ↦
        decide (IsUnsolvableCert pk.1.1 pk.1.2 cert)) := by
      have h1 : Computable fun z : Q × UnsolvableCert P ↦ z.1.1 :=
        Computable.fst.comp Computable.fst
      have h2 : Computable fun z : Q × UnsolvableCert P ↦ z.2 := Computable.snd
      have hpair : Computable fun z : Q × UnsolvableCert P ↦ (z.1.1, z.2) :=
        Computable.pair h1 h2
      have hcomp := Computable.comp hCertPred.decide hpair
      exact Computable₂.mk (hcomp.of_eq fun _ ↦ rfl)
    have hSum : Computable₂ (fun (pk : Q) (w : W) ↦
        Sum.casesOn (motive := fun _ ↦ Bool) w
          (fun x ↦ decide (IsLinearSol pk.1.1 pk.1.2 x))
          (fun cert ↦ decide (IsUnsolvableCert pk.1.1 pk.1.2 cert))) := by
      have hG : Computable₂ (fun (z : Q × W) (x : List P) ↦
          decide (IsLinearSol z.1.1.1 z.1.1.2 x)) := by
        have h1 : Computable fun u : (Q × W) × List P ↦ u.1.1 :=
          Computable.fst.comp Computable.fst
        have h2 : Computable fun u : (Q × W) × List P ↦ u.2 := Computable.snd
        exact Computable₂.mk (hInl.comp h1 h2)
      have hH : Computable₂ (fun (z : Q × W) (cert : UnsolvableCert P) ↦
          decide (IsUnsolvableCert z.1.1.1 z.1.1.2 cert)) := by
        have h1 : Computable fun u : (Q × W) × UnsolvableCert P ↦ u.1.1 :=
          Computable.fst.comp Computable.fst
        have h2 : Computable fun u : (Q × W) × UnsolvableCert P ↦ u.2 := Computable.snd
        exact Computable₂.mk (hInr.comp h1 h2)
      have hSc : Computable (fun z : Q × W ↦
          Sum.casesOn (motive := fun _ ↦ Bool) z.2
            (fun x ↦ decide (IsLinearSol z.1.1.1 z.1.1.2 x))
            (fun cert ↦ decide (IsUnsolvableCert z.1.1.1 z.1.1.2 cert))) :=
        Computable.sumCasesOn (Computable.snd (α := Q) (β := W)) hG hH
      exact Computable₂.mk hSc
    have hOpt := Computable.option_casesOn hDec (Computable.const false) hSum
    exact (Primrec.or.to_comp.comp hNotRect hOpt).of_eq fun _ ↦ rfl
  let Pfind : (List (List P) × List P) → ℕ → Prop := fun p k ↦ checkCode (p, k) = true
  have hPfind_comp : ComputablePred (fun pk : (List (List P) × List P) × ℕ ↦ Pfind pk.1 pk.2) :=
    ComputablePred.computable_iff.mpr ⟨checkCode, hCheckComp, rfl⟩
  have hEx : ∀ p : List (List P) × List P, ∃ k : ℕ, Pfind p k := by
    intro ⟨rows, b⟩
    by_cases hr : ∀ r ∈ rows, r.length = b.length
    · by_cases hsol : ∃ x : List P, IsLinearSol rows b x
      · obtain ⟨x, hx⟩ := hsol
        refine ⟨Encodable.encode (Sum.inl x : W), ?_⟩
        dsimp only [Pfind, checkCode]
        rw [Encodable.encodek]
        simp [hx]
      · obtain ⟨cert, hcert⟩ := exists_cert_of_not_exists_sol rows b hr hsol
        refine ⟨Encodable.encode (Sum.inr cert : W), ?_⟩
        dsimp only [Pfind, checkCode]
        rw [Encodable.encodek]
        simp [hcert]
    · refine ⟨0, ?_⟩
      have hfalse : isRect (rows, b) = false := by
        rw [List.all_eq_false]
        push Not at hr
        obtain ⟨r, hrmem, hrne⟩ := hr
        exact ⟨r, hrmem, by simp [hrne]⟩
      simp [Pfind, checkCode, hfalse]
  let findK : List (List P) × List P → ℕ := fun p ↦ Nat.find (hEx p)
  have hFindK : Computable findK := Computable.find hPfind_comp hEx
  let solve : List (List P) × List P → Option (List P) := fun p ↦
    Option.casesOn (Encodable.decode (α := W) (findK p)) none fun w ↦
      Sum.casesOn w some (fun _ ↦ none)
  rw [isSolvable_iff]
  refine ⟨solve, ?_, ?_⟩
  · refine Computable.option_casesOn (Computable.decode.comp hFindK) (Computable.const none) ?_
    refine Computable₂.mk ?_
    refine Computable.sumCasesOn Computable.snd
      (Computable₂.mk (Computable.option_some.comp Computable.snd))
      (Computable₂.mk (Computable.const none))
  · intro rows b hrect
    have hrectTrue : isRect (rows, b) = true :=
      List.all_eq_true.mpr fun r hr ↦ decide_eq_true (hrect r hr)
    have hspec : Pfind (rows, b) (findK (rows, b)) := Nat.find_spec (hEx (rows, b))
    simp only [Pfind, checkCode, hrectTrue, Bool.not_true, Bool.false_or] at hspec
    dsimp only [solve]
    cases hdec : Encodable.decode (α := W) (findK (rows, b)) with
    | none => simp [hdec] at hspec
    | some w =>
      rw [hdec] at hspec
      cases w with
      | inl x =>
        simpa using hspec
      | inr cert =>
        have hcert : IsUnsolvableCert rows b cert := by simpa using hspec
        exact not_exists_sol_of_cert rows b hrect cert hcert

/-- **Proposition 4** (`prop:pidsolvable`, `main.tex:1116-1130`): a PID `P` is solvable if all of
its ring operations are computable and each nonzero element can be effectively factorised into
irreducible elements. -/
theorem pid_isSolvable [Primcodable P]
    (hRing : ComputableRingOps P) (hFac : EffectiveFactorization P) :
    IsSolvable P := by
  classical
  obtain ⟨factor, hfac_comp, hfac_spec⟩ := hFac.exists_factor
  have hUnit : ComputablePred (IsUnit (M := P)) := by
    let test : P → Bool := fun x ↦ !(decide (x = 0)) && decide ((factor x).length = 0)
    have htest : Computable test :=
      Primrec.and.to_comp.comp
        (Primrec.not.to_comp.comp (computable_decide_eq.comp Computable.id (Computable.const 0)))
        (computable_decide_eq.comp (Computable.list_length.comp hfac_comp) (Computable.const 0))
    refine ComputablePred.computable_iff.mpr ⟨test, htest, ?_⟩
    funext x
    apply propext
    simp only [test, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.length_eq_zero_iff]
    constructor
    · intro hx
      have hxne : x ≠ 0 := hx.ne_zero
      refine ⟨hxne, ?_⟩
      obtain ⟨hirr, hassoc⟩ := hfac_spec x hxne
      cases hf : factor x with
      | nil => rfl
      | cons p ps =>
        rw [hf, List.prod_cons] at hassoc
        have hp_irr : Irreducible p := hirr p (by simp [hf])
        have hprod_unit : IsUnit (p * ps.prod) := hassoc.isUnit_iff.mpr hx
        exact absurd (isUnit_of_mul_isUnit_left hprod_unit) hp_irr.not_isUnit
    · rintro ⟨hxne, hnil⟩
      obtain ⟨_, hassoc⟩ := hfac_spec x hxne
      rw [hnil, List.prod_nil] at hassoc
      exact hassoc.isUnit_iff.mp isUnit_one
  exact pid_isSolvable_of_computablePred_isUnit hRing.toComputableSemiringOps hUnit

/-- **Section 6 Remark** (`main.tex:1131-1134`): a Euclidean domain `E` is solvable whenever its
ring operations and Euclidean remainder `(· % ·)` are computable. -/
theorem euclideanDomain_isSolvable {E : Type*} [EuclideanDomain E] [Primcodable E]
    (hRing : ComputableRingOps E) (hMod : Computable₂ ((· % ·) : E → E → E)) :
    IsSolvable E := by
  classical
  have hUnit : ComputablePred (IsUnit (M := E)) := by
    let test : E → Bool := fun x ↦ !(decide (x = 0)) && decide ((1 : E) % x = 0)
    have htest : Computable test :=
      Primrec.and.to_comp.comp
        (Primrec.not.to_comp.comp (computable_decide_eq.comp Computable.id (Computable.const 0)))
        (computable_decide_eq.comp (hMod.comp (Computable.const (1 : E)) Computable.id)
          (Computable.const (0 : E)))
    refine ComputablePred.computable_iff.mpr ⟨test, htest, ?_⟩
    funext x
    apply propext
    simp only [test, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, EuclideanDomain.mod_eq_zero, isUnit_iff_dvd_one]
    exact ⟨fun hdvd ↦ ⟨fun hx0 ↦ one_ne_zero (zero_dvd_iff.mp (hx0 ▸ hdvd)), hdvd⟩, fun h ↦ h.2⟩
  exact pid_isSolvable_of_computablePred_isUnit hRing.toComputableSemiringOps hUnit

/-- **Section 4, Example 1, solvability** (`main.tex:828-831`): every field with computable ring
operations is solvable. -/
theorem field_isSolvable {F : Type*} [Field F] [Primcodable F]
    (hOps : ComputableSemiringOps F) :
    IsSolvable F := by
  classical
  have hUnit : ComputablePred (IsUnit (M := F)) := by
    let test : F → Bool := fun x ↦ !(decide (x = 0))
    have htest : Computable test :=
      Primrec.not.to_comp.comp (computable_decide_eq.comp Computable.id (Computable.const (0 : F)))
    refine ComputablePred.computable_iff.mpr ⟨test, htest, ?_⟩
    funext x
    apply propext
    simp [test, isUnit_iff_ne_zero]
  exact pid_isSolvable_of_computablePred_isUnit hOps hUnit

/-- **Section 4, Example 1, termination** (`main.tex:828-848`): Algorithm 1 can be instantiated and
terminates for any language accepted by a WFA over a field with computable operations. -/
theorem field_termination {F A : Type*} [Field F] [Primcodable F] [DecidableEq A]
    (hOps : ComputableSemiringOps F) {L : List A → F} (hRec : IsRecognizable L) :
    HasUniformClosednessStrategy F ∧
      ∀ cs : ClosednessStrategy L, AlgTerminates L cs := by
  have hSolv : IsSolvable F := field_isSolvable hOps
  have hUCS : HasUniformClosednessStrategy F :=
    (uniformClosednessStrategy_iff_isSolvable hOps).mpr hSolv
  exact ⟨hUCS, fun cs ↦
    termination_acc L cs (pid_progressMeasure hRec) (pid_hankel_satisfiesACC hRec)⟩

/-- **Theorem 3** (`thm:pids`, `main.tex:1138-1146`): Algorithm 1 can be instantiated (with a
uniform computable closedness strategy) and terminates for any language accepted by a WFA over a
PID whose ring operations are computable and whose nonzero elements can be effectively factorised
into irreducible elements. -/
theorem pid_algorithm_termination {A : Type*} [Primcodable P] [DecidableEq A]
    (hRing : ComputableRingOps P) (hFac : EffectiveFactorization P)
    {L : List A → P} (hRec : IsRecognizable L) :
    HasUniformClosednessStrategy P ∧
      ∀ cs : ClosednessStrategy L, AlgTerminates L cs := by
  have hSolv : IsSolvable P := pid_isSolvable hRing hFac
  have hUCS : HasUniformClosednessStrategy P :=
    (uniformClosednessStrategy_iff_isSolvable hRing.toComputableSemiringOps).mpr hSolv
  exact ⟨hUCS, fun cs ↦
    termination_acc L cs (pid_progressMeasure hRec) (pid_hankel_satisfiesACC hRec)⟩

end PIDSolvability

/-! ### Unconditional Intended-Domain Witnesses over `ℤ` (`main.tex:1148`) and `ZMod 2` -/

section ConcreteWitnesses

private theorem encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  have h1 : Equiv.intEquivNatSumNat (Int.ofNat n) = Sum.inl n := rfl
  have h2 : Equiv.intEquivNat (Int.ofNat n) = Equiv.natSumNatEquivNat (Sum.inl n) :=
    congrArg Equiv.natSumNatEquivNat h1
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  rw [h2]
  simp [Equiv.natSumNatEquivNat, Equiv.boolProdNatEquivNat, Equiv.boolProdEquivSum, Nat.bit_val]

private theorem encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat,
    Equiv.boolProdNatEquivNat, Equiv.boolProdEquivSum, Nat.bit_val]

private theorem bodd_two_mul (n : ℕ) : (2 * n).bodd = false := by
  rw [Nat.bodd_mul]
  rfl

private theorem encode_int_bodd (z : ℤ) : (Encodable.encode z).bodd = decide (z < 0) := by
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat, bodd_two_mul]
    simp
  | negSucc n =>
    rw [encode_int_negSucc, Nat.bodd_succ, bodd_two_mul]
    simp [Int.negSucc_lt_zero]

private theorem primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) := by
  rw [← Primrec.encode_iff]
  exact Primrec.nat_double.of_eq fun n ↦ (encode_int_ofNat n).symm

private theorem primrec_int_negSucc : Primrec (Int.negSucc : ℕ → ℤ) := by
  rw [← Primrec.encode_iff]
  exact Primrec.nat_double_succ.of_eq fun n ↦ (encode_int_negSucc n).symm

private theorem primrec_int_natAbs : Primrec (Int.natAbs : ℤ → ℕ) := by
  have h : Primrec fun z : ℤ ↦
      cond (Encodable.encode z).bodd ((Encodable.encode z).div2 + 1)
        (Encodable.encode z).div2 :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
      (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode))
      (Primrec.nat_div2.comp Primrec.encode)
  refine h.of_eq fun z ↦ ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat, bodd_two_mul]
    simp [Nat.div2_val]
  | negSucc n =>
    rw [encode_int_negSucc, Nat.bodd_succ, bodd_two_mul]
    simp [Nat.div2_val]

private theorem primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : Primrec fun z : ℤ ↦
      cond (Encodable.encode z).bodd
        (Int.ofNat ((Encodable.encode z).div2 + 1))
        (Nat.casesOn (Encodable.encode z).div2 (0 : ℤ) Int.negSucc) :=
    Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
      (primrec_int_ofNat.comp (Primrec.succ.comp (Primrec.nat_div2.comp Primrec.encode)))
      (Primrec.nat_casesOn (Primrec.nat_div2.comp Primrec.encode) (Primrec.const (0 : ℤ))
        (primrec_int_negSucc.comp Primrec.snd).to₂)
  refine h.of_eq fun z ↦ ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat, bodd_two_mul]
    cases n with
    | zero => simp [Nat.div2_val]
    | succ k =>
      simp only [Bool.cond_false, Nat.div2_val, Nat.mul_div_right _ (by omega : 0 < 2)]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      omega
  | negSucc n =>
    rw [encode_int_negSucc, Nat.bodd_succ, bodd_two_mul]
    simp [Nat.div2_val]

private theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  -- Express `z₁ + z₂` via signs (`bodd`) and magnitudes (`natAbs`).
  let signedAdd : (Bool × ℕ) × (Bool × ℕ) → ℤ := fun p ↦
    let b₁ := p.1.1; let a₁ := p.1.2
    let b₂ := p.2.1; let a₂ := p.2.2
    cond b₁
      (cond b₂ (-Int.ofNat (a₁ + a₂))
        (cond (decide (a₁ ≤ a₂)) (Int.ofNat (a₂ - a₁)) (-Int.ofNat (a₁ - a₂))))
      (cond b₂
        (cond (decide (a₂ ≤ a₁)) (Int.ofNat (a₁ - a₂)) (-Int.ofNat (a₂ - a₁)))
        (Int.ofNat (a₁ + a₂)))
  have hSigned : Primrec signedAdd := by
    let b₁ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.1.1) := Primrec.fst.comp Primrec.fst
    let a₁ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.1.2) := Primrec.snd.comp Primrec.fst
    let b₂ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
    let a₂ : Primrec (fun p : (Bool × ℕ) × (Bool × ℕ) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
    have hLe12 : Primrec fun p : (Bool × ℕ) × (Bool × ℕ) ↦ decide (p.1.2 ≤ p.2.2) :=
      (PrimrecRel.decide Primrec.nat_le).comp a₁ a₂
    have hLe21 : Primrec fun p : (Bool × ℕ) × (Bool × ℕ) ↦ decide (p.2.2 ≤ p.1.2) :=
      (PrimrecRel.decide Primrec.nat_le).comp a₂ a₁
    exact Primrec.cond b₁
      (Primrec.cond b₂
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp a₁ a₂)))
        (Primrec.cond hLe12
          (primrec_int_ofNat.comp (Primrec.nat_sub.comp a₂ a₁))
          (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp a₁ a₂)))))
      (Primrec.cond b₂
        (Primrec.cond hLe21
          (primrec_int_ofNat.comp (Primrec.nat_sub.comp a₁ a₂))
          (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp a₂ a₁))))
        (primrec_int_ofNat.comp (Primrec.nat_add.comp a₁ a₂)))
  have hPair : Primrec fun p : ℤ × ℤ ↦
      (((Encodable.encode p.1).bodd, p.1.natAbs),
        ((Encodable.encode p.2).bodd, p.2.natAbs)) :=
    ((Primrec.nat_bodd.comp (Primrec.encode.comp Primrec.fst)).pair
      (primrec_int_natAbs.comp Primrec.fst)).pair
    ((Primrec.nat_bodd.comp (Primrec.encode.comp Primrec.snd)).pair
      (primrec_int_natAbs.comp Primrec.snd))
  refine (hSigned.comp hPair).of_eq fun ⟨z₁, z₂⟩ ↦ ?_
  simp only [signedAdd, encode_int_bodd]
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n =>
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : ¬ ((n : ℤ) < 0) := by omega
      simp [hm, hn]
    | negSucc n =>
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : -((n : ℤ) + 1) < 0 := by omega
      have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natAbs_natCast,
        hm, hn, habs, decide_false, decide_true, Bool.cond_false, Bool.cond_true]
      by_cases h : n + 1 ≤ m <;> simp [h] <;> omega
  | negSucc m =>
    cases z₂ with
    | ofNat n =>
      have hm : -((m : ℤ) + 1) < 0 := by omega
      have hn : ¬ ((n : ℤ) < 0) := by omega
      have habs : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natAbs_natCast,
        hm, hn, habs, decide_false, decide_true, Bool.cond_false, Bool.cond_true]
      by_cases h : m + 1 ≤ n <;> simp [h] <;> omega
    | negSucc n =>
      have hm : -((m : ℤ) + 1) < 0 := by omega
      have hn : -((n : ℤ) + 1) < 0 := by omega
      have ham : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
      have han : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq,
        hm, hn, ham, han, decide_true, Bool.cond_true]
      omega

private theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec fun p : ℤ × ℤ ↦
      cond (xor (Encodable.encode p.1).bodd (Encodable.encode p.2).bodd)
        (-Int.ofNat (p.1.natAbs * p.2.natAbs))
        (Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    Primrec.cond
      ((Primrec.dom_bool₂ xor).comp
        (Primrec.nat_bodd.comp (Primrec.encode.comp Primrec.fst))
        (Primrec.nat_bodd.comp (Primrec.encode.comp Primrec.snd)))
      (primrec_int_neg.comp (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd))))
      (primrec_int_ofNat.comp
        (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd)))
  refine h.of_eq fun ⟨z₁, z₂⟩ ↦ ?_
  simp only [encode_int_bodd]
  cases z₁ with
  | ofNat m =>
    cases z₂ with
    | ofNat n =>
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : ¬ ((n : ℤ) < 0) := by omega
      simp [hm, hn]
    | negSucc n =>
      have hm : ¬ ((m : ℤ) < 0) := by omega
      have hn : -((n : ℤ) + 1) < 0 := by omega
      have han : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natAbs_natCast,
        hm, hn, han, decide_false, decide_true, Bool.xor_true, Bool.not_false, Bool.cond_true]
      push_cast
      ring
  | negSucc m =>
    cases z₂ with
    | ofNat n =>
      have hm : -((m : ℤ) + 1) < 0 := by omega
      have hn : ¬ ((n : ℤ) < 0) := by omega
      have ham : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.natAbs_natCast,
        hm, hn, ham, decide_false, decide_true, Bool.xor_false, Bool.cond_true]
      push_cast
      ring
    | negSucc n =>
      have hm : -((m : ℤ) + 1) < 0 := by omega
      have hn : -((n : ℤ) + 1) < 0 := by omega
      have ham : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
      have han : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq,
        hm, hn, ham, han, decide_true, Bool.xor_self, Bool.cond_false]
      push_cast
      ring

/-- Concrete witness: all ring operations on `ℤ` are computable. -/
theorem int_computableRingOps : ComputableRingOps ℤ where
  add_computable := primrec_int_add.to_comp
  mul_computable := primrec_int_mul.to_comp
  neg_computable := primrec_int_neg.to_comp

private theorem computable_nat_minFac : Computable Nat.minFac := by
  classical
  let Pdiv : ℕ → ℕ → Prop := fun n d ↦ n < 2 ∨ (2 ≤ d ∧ n % d = 0)
  have hPdiv_comp : ComputablePred (fun p : ℕ × ℕ ↦ Pdiv p.1 p.2) := by
    let b : ℕ × ℕ → Bool := fun p ↦
      decide (p.1 < 2) || (decide (2 ≤ p.2) && decide (p.1 % p.2 = 0))
    have hb : Computable b :=
      Primrec.or.to_comp.comp
        (computable_decide_lt.comp Computable.fst (Computable.const 2))
        (Primrec.and.to_comp.comp
          (computable_decide_le.comp (Computable.const 2) Computable.snd)
          (computable_decide_eq.comp
            (Primrec.nat_mod.to_comp.comp Computable.fst Computable.snd)
            (Computable.const 0)))
    refine ComputablePred.computable_iff.mpr ⟨b, hb, ?_⟩
    funext ⟨n, d⟩
    apply propext
    simp [b, Pdiv]
  have hEx : ∀ n : ℕ, ∃ d : ℕ, Pdiv n d := fun n ↦
    if h : n < 2 then ⟨0, Or.inl h⟩ else ⟨n, Or.inr ⟨by omega, Nat.mod_self n⟩⟩
  have hFind : Computable (fun n : ℕ ↦ Nat.find (hEx n)) := Computable.find hPdiv_comp hEx
  have hmf : Computable fun n : ℕ ↦
      cond (decide (n = 0)) 2 (cond (decide (n = 1)) 1 (Nat.find (hEx n))) :=
    Computable.cond (computable_decide_eq.comp Computable.id (Computable.const 0))
      (Computable.const 2)
      (Computable.cond (computable_decide_eq.comp Computable.id (Computable.const 1))
        (Computable.const 1) hFind)
  refine hmf.of_eq fun n ↦ ?_
  by_cases h0 : n = 0
  · subst h0; simp [Nat.minFac_zero]
  · by_cases h1 : n = 1
    · subst h1; simp [Nat.minFac_one]
    · have hge2 : 2 ≤ n := by omega
      simp only [h0, h1, decide_false, Bool.cond_false]
      have hspec : Pdiv n (Nat.find (hEx n)) := Nat.find_spec (hEx n)
      have hspec' : 2 ≤ Nat.find (hEx n) ∧ n % Nat.find (hEx n) = 0 :=
        hspec.resolve_left (by omega)
      have hdvd : Nat.find (hEx n) ∣ n := Nat.dvd_of_mod_eq_zero hspec'.2
      have hmin_ge2 : 2 ≤ Nat.minFac n := (Nat.minFac_prime (by omega)).two_le
      have hmin_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
      have hle1 : Nat.find (hEx n) ≤ Nat.minFac n :=
        Nat.find_min' (hEx n) (Or.inr ⟨hmin_ge2, Nat.mod_eq_zero_of_dvd hmin_dvd⟩)
      have hle2 : Nat.minFac n ≤ Nat.find (hEx n) :=
        Nat.minFac_le_of_dvd hspec'.1 hdvd
      exact le_antisymm hle1 hle2

private theorem computable_nat_primeFactorsList : Computable Nat.primeFactorsList := by
  let step : Unit → List (List ℕ) → Option (List ℕ) := fun _ prev ↦
    let n := prev.length
    if n < 2 then some []
    else
      let d := Nat.minFac n
      (prev[n / d]?).map (d :: ·)
  have hStep : Computable₂ step := by
    let Q := Unit × List (List ℕ)
    have hLen : Computable (fun p : Q ↦ p.2.length) :=
      Computable.list_length.comp Computable.snd
    have hD : Computable (fun p : Q ↦ Nat.minFac p.2.length) :=
      computable_nat_minFac.comp hLen
    have hDiv : Computable (fun p : Q ↦ p.2.length / Nat.minFac p.2.length) :=
      Primrec.nat_div.to_comp.comp hLen hD
    have hGet : Computable (fun p : Q ↦ p.2[p.2.length / Nat.minFac p.2.length]?) :=
      Computable.list_getElem?.comp (Computable.snd (α := Unit) (β := List (List ℕ))) hDiv
    have hCons : Computable₂ (fun (p : Q) (l : List ℕ) ↦ Nat.minFac p.2.length :: l) := by
      have h1 : Computable fun z : Q × List ℕ ↦ Nat.minFac z.1.2.length :=
        hD.comp Computable.fst
      have h2 : Computable fun z : Q × List ℕ ↦ z.2 := Computable.snd
      exact Computable₂.mk (Computable.list_cons.comp h1 h2)
    have hMap := Computable.option_map hGet hCons
    have hCond := Computable.cond (computable_decide_lt.comp hLen (Computable.const 2))
      (Computable.const (some ([] : List ℕ))) hMap
    exact Computable₂.mk (hCond.of_eq fun p ↦ by
      simp only [step, Bool.cond_eq_ite, decide_eq_true_eq])
  have hRec : Computable₂ (fun (_ : Unit) (n : ℕ) ↦ Nat.primeFactorsList n) := by
    refine Computable.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ Nat.primeFactorsList n) hStep ?_
    intro _ n
    simp only [step, List.length_map, List.length_range]
    by_cases hlt : n < 2
    · simp only [hlt, ↓reduceIte]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · have hn1 : n = 1 := by omega
        subst hn1
        simp
    · simp only [hlt, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hdiv_lt : (k + 2) / Nat.minFac (k + 2) < k + 2 :=
        Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt
      have hlen : (k + 2) / Nat.minFac (k + 2) <
          ((List.range (k + 2)).map Nat.primeFactorsList).length := by
        simpa using hdiv_lt
      rw [List.getElem?_eq_getElem hlen, Option.map_some]
      simp only [List.getElem_map, List.getElem_range]
      rw [Nat.primeFactorsList_add_two]
  exact hRec.comp (Computable.const ()) Computable.id

/-- Concrete witness: `ℤ` admits effective factorisation into irreducible elements
(`prop:pidsolvable`, `thm:pids`, `main.tex:1116-1148`). -/
theorem int_effectiveFactorization : EffectiveFactorization ℤ := by
  let factor : ℤ → List ℤ := fun z ↦ (Nat.primeFactorsList z.natAbs).map Int.ofNat
  refine ⟨⟨factor, ?_, ?_⟩⟩
  · refine computable_list_map
      (computable_nat_primeFactorsList.comp primrec_int_natAbs.to_comp) ?_
    exact Computable₂.mk (primrec_int_ofNat.to_comp.comp Computable.snd)
  · intro z hz
    have habs_ne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [factor, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hqPrime : Prime (Int.ofNat q) :=
        Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_of_mem_primeFactorsList hq)
      exact hqPrime.irreducible
    · have hprod : (factor z).prod = (z.natAbs : ℤ) := by
        change (z.natAbs.primeFactorsList.map (Nat.cast : ℕ → ℤ)).prod = (z.natAbs : ℤ)
        rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList habs_ne]
      rw [hprod]
      exact Int.associated_natAbs z |>.symm

/-- Concrete witness: `ℤ` is a solvable PID (`prop:pidsolvable`). -/
theorem int_isSolvable : IsSolvable ℤ :=
  pid_isSolvable int_computableRingOps int_effectiveFactorization

/-- Flagship 2-state WFA over `ℤ` accepting `a^j ↦ 2^j - 1` (`main.tex:1148`). -/
def intExampleWFA : WFA ℤ Unit (Fin 2) where
  delta q _ q' :=
    match q.1, q'.1 with
    | 0, 1 => 1
    | 1, 0 => -2
    | 1, 1 => 3
    | _, _ => 0
  init q := if q = 0 then 1 else 0
  out q := if q = 0 then 0 else 1

theorem intExampleWFA_language (j : ℕ) :
    intExampleWFA.language (List.replicate j ()) = (2 : ℤ) ^ j - 1 := by
  have hq0 : intExampleWFA.deltaStep () (Finsupp.single (0 : Fin 2) (1 : ℤ)) =
      Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [intExampleWFA, WFA.deltaStep_single]
  have hq1 : intExampleWFA.deltaStep () (Finsupp.single (1 : Fin 2) (1 : ℤ)) =
      (-2 : ℤ) • Finsupp.single (0 : Fin 2) 1 + (3 : ℤ) • Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [intExampleWFA, WFA.deltaStep_single]
  have hboth : ∀ n : ℕ,
      intExampleWFA.obs (Finsupp.single (0 : Fin 2) 1) (List.replicate n ()) = (2 : ℤ) ^ n - 1 ∧
      intExampleWFA.obs (Finsupp.single (1 : Fin 2) 1) (List.replicate n ()) =
        (2 : ℤ) ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero =>
      simp [intExampleWFA]
    | succ n ih =>
      constructor
      · rw [List.replicate_succ, WFA.obs_cons, hq0]
        exact ih.2
      · rw [List.replicate_succ, WFA.obs_cons, hq1, map_add, Pi.add_apply,
          map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ih.1, ih.2]
        ring
  have hinit : WFA.vecToFinsupp intExampleWFA.init = Finsupp.single (0 : Fin 2) (1 : ℤ) := by
    ext q
    fin_cases q <;> simp [intExampleWFA]
  rw [WFA.language_apply, hinit]
  exact (hboth j).1

/-- Unconditional intended-domain joint-hypothesis witness for **Theorem 3** (`thm:pids`) over `ℤ`
on the nontrivial 2-state automaton `intExampleWFA` (`main.tex:1148`). -/
theorem int_theorem3_witness :
    HasUniformClosednessStrategy ℤ ∧
      ∀ cs : ClosednessStrategy intExampleWFA.language,
        AlgTerminates intExampleWFA.language cs :=
  pid_algorithm_termination int_computableRingOps int_effectiveFactorization
    (IsRecognizable.of_wfa intExampleWFA)

/-- Unconditional intended-domain witness for **Example 1** (fields) and **Example 2** (finite
semirings) on `ZMod 2` with a 2-state WFA counting parity of word length. -/
def zmod2ParityWFA : WFA (ZMod 2) Unit (Fin 2) where
  delta q _ q' := if q ≠ q' then 1 else 0
  init q := if q = 0 then 1 else 0
  out q := if q = 1 then 1 else 0

theorem zmod2ParityWFA_language (w : List Unit) :
    zmod2ParityWFA.language w = if w.length % 2 = 1 then (1 : ZMod 2) else 0 := by
  have hq0 : zmod2ParityWFA.deltaStep () (Finsupp.single (0 : Fin 2) (1 : ZMod 2)) =
      Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [zmod2ParityWFA, WFA.deltaStep_single]
  have hq1 : zmod2ParityWFA.deltaStep () (Finsupp.single (1 : Fin 2) (1 : ZMod 2)) =
      Finsupp.single (0 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [zmod2ParityWFA, WFA.deltaStep_single]
  have hboth : ∀ u : List Unit,
      zmod2ParityWFA.obs (Finsupp.single (0 : Fin 2) 1) u =
        (if u.length % 2 = 1 then (1 : ZMod 2) else 0) ∧
      zmod2ParityWFA.obs (Finsupp.single (1 : Fin 2) 1) u =
        (if u.length % 2 = 0 then (1 : ZMod 2) else 0) := by
    intro u
    induction u with
    | nil => simp [zmod2ParityWFA]
    | cons _ u ih =>
      constructor
      · rw [WFA.obs_cons, hq0, ih.2]
        simp only [List.length_cons]
        have hmod : (u.length + 1) % 2 = 1 ↔ u.length % 2 = 0 := by omega
        simp [hmod]
      · rw [WFA.obs_cons, hq1, ih.1]
        simp only [List.length_cons]
        have hmod : (u.length + 1) % 2 = 0 ↔ u.length % 2 = 1 := by omega
        simp [hmod]
  have hinit : WFA.vecToFinsupp zmod2ParityWFA.init = Finsupp.single (0 : Fin 2) (1 : ZMod 2) := by
    ext q
    fin_cases q <;> simp [zmod2ParityWFA]
  rw [WFA.language_apply, hinit]
  exact (hboth w).1

theorem zmod2_example_witness :
    @HasUniformClosednessStrategy (ZMod 2) _ (Primcodable.fin (n := 2)) ∧
      ∀ cs : ClosednessStrategy zmod2ParityWFA.language,
        AlgTerminates zmod2ParityWFA.language cs :=
  @finiteSemiring_termination (ZMod 2) Unit _ _ (Primcodable.fin (n := 2)) _ _
    (IsRecognizable.of_wfa zmod2ParityWFA)

/-- Unconditional intended-domain witness for **Example 1** (`main.tex:828-848`) instantiating
`field_termination` over the finite field `ZMod 2` on `zmod2ParityWFA`. -/
theorem zmod2_field_witness :
    @HasUniformClosednessStrategy (ZMod 2) _ (Primcodable.fin (n := 2)) ∧
      ∀ cs : ClosednessStrategy zmod2ParityWFA.language,
        AlgTerminates zmod2ParityWFA.language cs := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact @field_termination (ZMod 2) Unit _ (Primcodable.fin (n := 2)) _
    (@finiteSemiring_computableOps (ZMod 2) _ _ (Primcodable.fin (n := 2)))
    zmod2ParityWFA.language (IsRecognizable.of_wfa zmod2ParityWFA)

end ConcreteWitnesses

end Papers.arxiv_1911_04404
