module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Burcroff, Eric Winsor, "Generalized
   Lyndon Factorizations of Infinite Words", arXiv:1905.04746 (v2),
   https://arxiv.org/abs/1905.04746v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.GeneralizedLyndon
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Primitivity

/-!
# Core Operations and Prefix Relations for Generalized Lyndon Factorizations

This module builds on the canonical generalized lexicographic orders, generalized Lyndon words,
and nonincreasing factorization types in `PaperLib.Combinatorics.Words.GeneralizedLyndon`,
`PaperLib.Combinatorics.Words.InfiniteWord`, and `PaperLib.Combinatorics.Words.Primitivity`
to provide the paper-specific right-infinite sequence operations
(`infCons`, `infDrop`, `infPrepend`),
aperiodicity/primitivity predicates (`IsAperiodicInf`, `IsPrimitiveInf`), and finite/infinite prefix
compatibility and truncated prefix comparison relations (`PrefixCompat`, `ChainPrefixCompat`,
`PrefixLe`, `InfPrefixCompat`, `InfPrefixLe`, `FinPrefixLeInf`).

## Source correspondence

Corresponds to `main.tex` Section 2 (, `main.tex:75–86`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

section InfWordOps

variable {α : Type*}

/-- Prepend a single letter `a` to the front of a right-infinite word `w : ℕ → α`. -/
@[expose] def infCons (a : α) (w : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => w n

@[simp, grind =] theorem infCons_zero (a : α) (w : ℕ → α) : infCons a w 0 = a := rfl

@[simp, grind =] theorem infCons_succ (a : α) (w : ℕ → α) (n : ℕ) :
    infCons a w (n + 1) = w n := rfl

/-- Drop the first `k` letters of `w : ℕ → α` (representing $w[k+1, \infty)$). -/
@[expose] def infDrop (w : ℕ → α) (k : ℕ) : ℕ → α := fun i ↦ w (k + i)

theorem infDrop_def (w : ℕ → α) (k : ℕ) : infDrop w k = fun i ↦ w (k + i) := rfl

@[simp, grind =] theorem infDrop_apply (w : ℕ → α) (k i : ℕ) : infDrop w k i = w (k + i) := rfl

@[simp, grind =] theorem infDrop_zero (w : ℕ → α) : infDrop w 0 = w :=
  funext fun _ ↦ by simp

@[simp, grind =] theorem infDrop_add (w : ℕ → α) (j k : ℕ) :
    infDrop (infDrop w j) k = infDrop w (j + k) :=
  funext fun _ ↦ by simp [Nat.add_assoc]

@[simp, grind =] theorem infDrop_infCons_succ (a : α) (w : ℕ → α) (k : ℕ) :
    infDrop (infCons a w) (k + 1) = infDrop w k :=
  funext fun i ↦ by
    change infCons a w (k + 1 + i) = w (k + i)
    rw [show k + 1 + i = (k + i) + 1 by omega]
    rfl

@[simp, grind =] theorem infPrefix_infDrop (w : ℕ → α) (k n : ℕ) :
    List.infPrefix (infDrop w k) n = List.infSlice w k n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Prepend a finite word `u : List α` onto a right-infinite word `w : ℕ → α`. -/
@[expose] def infPrepend (u : List α) (w : ℕ → α) : ℕ → α :=
  fun i ↦ if _ : i < u.length then u[i] else w (i - u.length)

theorem infPrepend_def (u : List α) (w : ℕ → α) :
    infPrepend u w = fun i ↦ if _ : i < u.length then u[i] else w (i - u.length) := rfl

@[simp, grind =] theorem infPrepend_nil (w : ℕ → α) : infPrepend [] w = w :=
  funext fun _ ↦ by simp [infPrepend]

@[simp, grind =] theorem infPrepend_cons (a : α) (u : List α) (w : ℕ → α) :
    infPrepend (a :: u) w = infCons a (infPrepend u w) := by
  funext i; cases i <;> simp [infPrepend]

@[grind =] theorem infPrepend_singleton (a : α) (w : ℕ → α) :
    infPrepend [a] w = infCons a w := by
  rw [infPrepend_cons, infPrepend_nil]

@[simp, grind =] theorem infPrepend_append (u v : List α) (w : ℕ → α) :
    infPrepend (u ++ v) w = infPrepend u (infPrepend v w) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

theorem infPrepend_apply_lt (u : List α) (w : ℕ → α) {i : ℕ} (hi : i < u.length) :
    infPrepend u w i = u[i] := by
  simp [infPrepend, hi]

theorem infPrepend_apply_ge (u : List α) (w : ℕ → α) {i : ℕ} (hi : u.length ≤ i) :
    infPrepend u w i = w (i - u.length) := by
  simp [infPrepend, Nat.not_lt.mpr hi]

@[simp, grind =] theorem infPrepend_add_length (u : List α) (w : ℕ → α) (i : ℕ) :
    infPrepend u w (u.length + i) = w i := by
  rw [infPrepend_apply_ge u w (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

@[simp, grind =] theorem infPrefix_infPrepend_self (u : List α) (w : ℕ → α) :
    List.infPrefix (infPrepend u w) u.length = u :=
  List.ext_getElem (by simp) fun _ _ hi₂ ↦ by
    rw [List.getElem_infPrefix, infPrepend_apply_lt u w hi₂]

@[simp, grind =] theorem infDrop_infPrepend_self (u : List α) (w : ℕ → α) :
    infDrop (infPrepend u w) u.length = w :=
  funext fun _ ↦ by simp [infPrepend_add_length]

end InfWordOps

section InfPeriodicity

variable {α : Type*}

/-- A right-infinite word `w : ℕ → α` is aperiodic if it is not eventually periodic. -/
def IsAperiodicInf (w : ℕ → α) : Prop :=
  ¬ InfiniteWord.IsEventuallyPeriodicOneSided w

theorem isAperiodicInf_def (w : ℕ → α) :
    IsAperiodicInf w = ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by rfl

@[simp, grind =] theorem isAperiodicInf_iff {w : ℕ → α} :
    IsAperiodicInf w ↔ ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := Iff.rfl

/-- A right-infinite word `w : ℕ → α` is primitive if it is not periodic. -/
def IsPrimitiveInf (w : ℕ → α) : Prop :=
  ¬ InfiniteWord.IsPeriodicOneSided w

theorem isPrimitiveInf_def (w : ℕ → α) :
    IsPrimitiveInf w = ¬ InfiniteWord.IsPeriodicOneSided w := by rfl

@[simp, grind =] theorem isPrimitiveInf_iff {w : ℕ → α} :
    IsPrimitiveInf w ↔ ¬ InfiniteWord.IsPeriodicOneSided w := Iff.rfl

end InfPeriodicity

section PrefixRelations

variable {α : Type*}

/-- Prefix compatibility $u \sim v$ of two finite words `u, v : List α`. -/
def PrefixCompat (u v : List α) : Prop := u <+: v ∨ v <+: u

theorem prefixCompat_def (u v : List α) : PrefixCompat u v = (u <+: v ∨ v <+: u) := by rfl

@[simp, grind =] theorem prefixCompat_iff {u v : List α} :
    PrefixCompat u v ↔ u <+: v ∨ v <+: u := Iff.rfl

/-- Multi-word prefix-compatibility chain $w_1 \sim w_2 \sim \cdots \sim w_n$: any shortest word
in `ws` is a prefix of every word in `ws`. -/
def ChainPrefixCompat (ws : List (List α)) : Prop :=
  ∀ u ∈ ws, ∀ v ∈ ws, (∀ z ∈ ws, u.length ≤ z.length) → u <+: v

theorem chainPrefixCompat_def (ws : List (List α)) :
    ChainPrefixCompat ws =
      ∀ u ∈ ws, ∀ v ∈ ws, (∀ z ∈ ws, u.length ≤ z.length) → u <+: v := by rfl

@[simp, grind =] theorem chainPrefixCompat_iff {ws : List (List α)} :
    ChainPrefixCompat ws ↔
      ∀ u ∈ ws, ∀ v ∈ ws, (∀ z ∈ ws, u.length ≤ z.length) → u <+: v := Iff.rfl

/-- Truncated prefix inequality $u \lesssim v$ on finite words `List α` under `ord`. -/
def PrefixLe (ord : ℕ → LinearOrder α) (u v : List α) : Prop :=
  List.GenLexLe ord (u.take (min u.length v.length)) (v.take (min u.length v.length))

theorem prefixLe_def (ord : ℕ → LinearOrder α) (u v : List α) :
    PrefixLe ord u v =
      List.GenLexLe ord (u.take (min u.length v.length)) (v.take (min u.length v.length)) := by rfl

@[simp, grind =] theorem prefixLe_iff {ord : ℕ → LinearOrder α} {u v : List α} :
    PrefixLe ord u v ↔
      List.GenLexLe ord (u.take (min u.length v.length)) (v.take (min u.length v.length)) :=
  Iff.rfl

/-- Finite-infinite prefix compatibility $u \sim w$: `List.infPrefix w u.length = u`. -/
def InfPrefixCompat (u : List α) (w : ℕ → α) : Prop :=
  List.infPrefix w u.length = u

theorem infPrefixCompat_def (u : List α) (w : ℕ → α) :
    InfPrefixCompat u w = (List.infPrefix w u.length = u) := by rfl

@[simp, grind =] theorem infPrefixCompat_iff {u : List α} {w : ℕ → α} :
    InfPrefixCompat u w ↔ List.infPrefix w u.length = u := Iff.rfl

/-- Truncated prefix comparison $w \lesssim v$ (`w : ℕ → α`, `v : List α`). -/
def InfPrefixLe (ord : ℕ → LinearOrder α) (w : ℕ → α) (v : List α) : Prop :=
  List.GenLexLe ord (List.infPrefix w v.length) v

theorem infPrefixLe_def (ord : ℕ → LinearOrder α) (w : ℕ → α) (v : List α) :
    InfPrefixLe ord w v = List.GenLexLe ord (List.infPrefix w v.length) v := by rfl

@[simp, grind =] theorem infPrefixLe_iff {ord : ℕ → LinearOrder α} {w : ℕ → α} {v : List α} :
    InfPrefixLe ord w v ↔ List.GenLexLe ord (List.infPrefix w v.length) v := Iff.rfl

/-- Truncated prefix comparison $v \lesssim w$ (`v : List α`, `w : ℕ → α`). -/
def FinPrefixLeInf (ord : ℕ → LinearOrder α) (v : List α) (w : ℕ → α) : Prop :=
  List.GenLexLe ord v (List.infPrefix w v.length)

theorem finPrefixLeInf_def (ord : ℕ → LinearOrder α) (v : List α) (w : ℕ → α) :
    FinPrefixLeInf ord v w = List.GenLexLe ord v (List.infPrefix w v.length) := by rfl

@[simp, grind =] theorem finPrefixLeInf_iff {ord : ℕ → LinearOrder α} {v : List α} {w : ℕ → α} :
    FinPrefixLeInf ord v w ↔ List.GenLexLe ord v (List.infPrefix w v.length) := Iff.rfl

end PrefixRelations

end Papers.arxiv_1905_04746
