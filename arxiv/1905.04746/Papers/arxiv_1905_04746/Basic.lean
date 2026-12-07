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

public import Papers.arxiv_1905_04746.Defs

/-!
# Basic Bridge Lemmas for Generalized Lexicographic Orders and Lyndon Factorizations

Bridge lemmas connecting `Papers.arxiv_1905_04746.Defs` (`infCons`, `infDrop`, `infPrepend`,
`IsAperiodicInf`, `IsPrimitiveInf`, `PrefixCompat`, `ChainPrefixCompat`, `PrefixLe`,
`InfPrefixCompat`, `InfPrefixLe`, `FinPrefixLeInf`) with `PaperLib.Combinatorics.Words`
(`GeneralizedLyndon`, `InfiniteWord`, `Primitivity`) using standard Lean axioms.
-/

public section

namespace Papers.arxiv_1905_04746

section InfWordOps
variable {α : Type*}

theorem infPrefix_infPrepend_of_le (u : List α) (w : ℕ → α) {n : ℕ} (hn : n ≤ u.length) :
    List.infPrefix (infPrepend u w) n = u.take n :=
  List.ext_getElem (by simp [hn]) fun _ h _ ↦ by
    rw [List.getElem_infPrefix, List.getElem_take,
      infPrepend_apply_lt u w (lt_of_lt_of_le (by simpa using h) hn)]
theorem infPrefix_infPrepend_add (u : List α) (w : ℕ → α) (n : ℕ) :
    List.infPrefix (infPrepend u w) (u.length + n) = u ++ List.infPrefix w n := by
  rw [List.infPrefix_add, infPrefix_infPrepend_self]
  exact congrArg (u ++ ·) (List.ext_getElem (by simp) fun _ _ _ ↦ by simp [infPrepend_add_length])
theorem infDrop_infPrepend_add (u : List α) (w : ℕ → α) (k : ℕ) :
    infDrop (infPrepend u w) (u.length + k) = infDrop w k := by
  rw [← infDrop_add, infDrop_infPrepend_self]
theorem infDrop_infPrepend_of_le (u : List α) (w : ℕ → α) {k : ℕ} (hk : k ≤ u.length) :
    infDrop (infPrepend u w) k = infPrepend (u.drop k) w := by
  have h : infDrop (infPrepend (u.take k ++ u.drop k) w) (u.take k).length =
      infPrepend (u.drop k) w := by rw [infPrepend_append, infDrop_infPrepend_self]
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
/-- Every right-infinite word `w` decomposes as `infPrepend (List.infPrefix w k) (infDrop w k)`. -/
theorem eq_infPrepend_infPrefix_infDrop (w : ℕ → α) (k : ℕ) :
    w = infPrepend (List.infPrefix w k) (infDrop w k) := by
  funext i; by_cases hi : i < k
  · rw [infPrepend_apply_lt _ _ (by simpa using hi), List.getElem_infPrefix]
  · have hge : (List.infPrefix w k).length ≤ i := by
      rw [List.length_infPrefix]; exact Nat.not_lt.mp hi
    rw [infPrepend_apply_ge _ _ hge, List.length_infPrefix, infDrop_apply,
      Nat.add_sub_of_le (Nat.not_lt.mp hi)]
/-- Left cancellation for `infPrepend` by the same finite prefix `u`. -/
theorem infPrepend_right_inj (u : List α) {w₁ w₂ : ℕ → α} :
    infPrepend u w₁ = infPrepend u w₂ ↔ w₁ = w₂ :=
  ⟨fun h ↦ by simpa only [infDrop_infPrepend_self] using congrArg (infDrop · u.length) h, (· ▸ rfl)⟩

end InfWordOps

section PeriodicWordBridge
variable {α : Type*}

/-- Proof-irrelevance congruence for `List.periodicWord`. -/
theorem periodicWord_congr {u v : List α} (h : u = v) (hu : u ≠ []) (hv : v ≠ []) :
    List.periodicWord u hu = List.periodicWord v hv := by subst h; rfl
/-- Prepending `u` onto `List.periodicWord u hu` leaves `List.periodicWord u hu` unchanged. -/
@[simp, grind =] theorem infPrepend_self_periodicWord (u : List α) (hu : u ≠ []) :
    infPrepend u (List.periodicWord u hu) = List.periodicWord u hu := by
  funext i; by_cases hi : i < u.length
  · rw [infPrepend_apply_lt _ _ hi, List.periodicWord_of_lt u hu hi]
  · rw [infPrepend_apply_ge _ _ (Nat.not_lt.mp hi)]
    simpa only [Nat.sub_add_cancel (Nat.not_lt.mp hi)] using
      (List.periodicWord_add_length u hu (i - u.length)).symm
theorem infPrefix_periodicWord_of_le (u : List α) (hu : u ≠ []) {n : ℕ} (hn : n ≤ u.length) :
    List.infPrefix (List.periodicWord u hu) n = u.take n := by
  rw [← infPrepend_self_periodicWord u hu, infPrefix_infPrepend_of_le u _ hn]
@[simp, grind =] theorem infDrop_periodicWord_mul (u : List α) (hu : u ≠ []) (m : ℕ) :
    infDrop (List.periodicWord u hu) (m * u.length) = List.periodicWord u hu :=
  funext fun i ↦ by rw [infDrop_apply, Nat.add_comm, List.periodicWord_add_mul_length]
@[simp, grind =] theorem infDrop_periodicWord_length (u : List α) (hu : u ≠ []) :
    infDrop (List.periodicWord u hu) u.length = List.periodicWord u hu := by
  simpa only [Nat.one_mul] using infDrop_periodicWord_mul u hu 1
theorem infDrop_periodicWord_eq_rotate (u : List α) (hu : u ≠ []) (k : ℕ) :
    infDrop (List.periodicWord u hu) k =
      List.periodicWord (u.rotate k) (List.rotate_eq_nil_iff.not.mpr hu) := by
  funext i; rw [infDrop_apply, List.periodicWord_rotate, Nat.add_comm]

end PeriodicWordBridge

section InfPeriodicityBridge
variable {α : Type*}

private lemma eq_periodicWord_infPrefix_of_period {w : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ i : ℕ, w (i + p) = w i) :
    w = List.periodicWord (List.infPrefix w p) (List.infPrefix_eq_nil.not.mpr hp.ne') := by
  have hmul : ∀ m i : ℕ, w (i + m * p) = w i := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  funext i; rw [List.periodicWord_def]; simp only [List.length_infPrefix, List.getElem_infPrefix]
  have hdiv : i % p + (i / p) * p = i := by rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  simpa only [hdiv] using hmul (i / p) (i % p)
/-- Characterization of `InfiniteWord.IsPeriodicOneSided` as an $\omega$-power. -/
theorem isPeriodicOneSided_iff_exists_periodicWord {w : ℕ → α} :
    InfiniteWord.IsPeriodicOneSided w ↔
      ∃ (u : List α) (hu : u ≠ []), w = List.periodicWord u hu :=
  InfiniteWord.isPeriodicOneSided_iff.trans
    ⟨fun ⟨p, hp, hper⟩ ↦ ⟨List.infPrefix w p, List.infPrefix_eq_nil.not.mpr hp.ne',
        eq_periodicWord_infPrefix_of_period hp hper⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u.length, List.length_pos_of_ne_nil hu,
        h ▸ List.periodicWord_add_length u hu⟩⟩
theorem isPeriodicOneSided_periodicWord (u : List α) (hu : u ≠ []) :
    InfiniteWord.IsPeriodicOneSided (List.periodicWord u hu) :=
  isPeriodicOneSided_iff_exists_periodicWord.mpr ⟨u, hu, rfl⟩
theorem isPeriodicOneSided_infDrop {w : ℕ → α} (hw : InfiniteWord.IsPeriodicOneSided w) (k : ℕ) :
    InfiniteWord.IsPeriodicOneSided (infDrop w k) := by
  rcases isPeriodicOneSided_iff_exists_periodicWord.mp hw with ⟨u, hu, rfl⟩
  rw [infDrop_periodicWord_eq_rotate u hu k]; exact isPeriodicOneSided_periodicWord _ _
/-- Characterization of eventual periodicity via a periodic suffix `infDrop w k`. -/
theorem isEventuallyPeriodicOneSided_iff_exists_infDrop_periodicWord {w : ℕ → α} :
    InfiniteWord.IsEventuallyPeriodicOneSided w ↔
      ∃ (k : ℕ) (u : List α) (hu : u ≠ []), infDrop w k = List.periodicWord u hu := by
  rw [InfiniteWord.isEventuallyPeriodicOneSided_iff]
  refine ⟨fun ⟨p, hp, N, hN⟩ ↦ ⟨N, isPeriodicOneSided_iff_exists_periodicWord.mp
      (InfiniteWord.isPeriodicOneSided_iff.mpr ⟨p, hp, fun i ↦ by
        simpa only [infDrop_apply, Nat.add_assoc] using hN (N + i) (Nat.le_add_right N i)⟩)⟩,
    fun ⟨N, u, hu, heq⟩ ↦ ?_⟩
  obtain ⟨p, hp, hpN⟩ :=
    InfiniteWord.isPeriodicOneSided_iff.mp (heq ▸ isPeriodicOneSided_periodicWord u hu)
  refine ⟨p, hp, N, fun i hi ↦ ?_⟩
  simpa only [infDrop_apply, show N + (i - N + p) = i + p by omega,
    show N + (i - N) = i by omega] using hpN (i - N)
theorem isEventuallyPeriodicOneSided_infDrop {w : ℕ → α}
    (hw : InfiniteWord.IsEventuallyPeriodicOneSided w) (m : ℕ) :
    InfiniteWord.IsEventuallyPeriodicOneSided (infDrop w m) := by
  rcases InfiniteWord.isEventuallyPeriodicOneSided_iff.mp hw with ⟨p, hp, N, hN⟩
  exact InfiniteWord.isEventuallyPeriodicOneSided_iff.mpr ⟨p, hp, N, fun i hi ↦ by
    simpa only [infDrop_apply, show m + (i + p) = (m + i) + p by omega] using hN (m + i) (by omega)⟩
theorem IsAperiodicInf.infDrop {w : ℕ → α} (hw : IsAperiodicInf w) (k : ℕ) :
    IsAperiodicInf (infDrop w k) := by
  rw [isAperiodicInf_iff] at hw ⊢; intro hev
  obtain ⟨p, hp, N, hN⟩ := InfiniteWord.isEventuallyPeriodicOneSided_iff.mp hev
  exact hw (InfiniteWord.isEventuallyPeriodicOneSided_iff.mpr ⟨p, hp, k + N, fun i hi ↦ by
    simpa only [infDrop_apply, show k + (i - k + p) = i + p by omega,
      show k + (i - k) = i by omega] using hN (i - k) (by omega)⟩)
theorem IsAperiodicInf.isPrimitiveInf {w : ℕ → α} (hw : IsAperiodicInf w) : IsPrimitiveInf w :=
  isPrimitiveInf_iff.mpr fun hp ↦ (isAperiodicInf_iff.mp hw) hp.isEventuallyPeriodicOneSided
/-- Shift characterization of infinite-word primitivity: `w` is primitive iff `infDrop w k ≠ w`
for all `0 < k`. -/
theorem isPrimitiveInf_iff_forall_infDrop_ne {w : ℕ → α} :
    IsPrimitiveInf w ↔ ∀ k : ℕ, 0 < k → infDrop w k ≠ w := by
  rw [isPrimitiveInf_iff, InfiniteWord.isPeriodicOneSided_iff]; push Not
  refine ⟨fun h k hk heq ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h k hk
    exact hi (by simpa only [infDrop_apply, Nat.add_comm] using congrFun heq i)
  · by_contra hno; push Not at hno
    exact h k hk (funext fun i ↦ by simpa only [infDrop_apply, Nat.add_comm] using hno i)

end InfPeriodicityBridge

section GenLexBridge
variable {α : Type*}

theorem genLexLt_genLexLe {ord : ℕ → LinearOrder α} {x y : List α}
    (h : List.GenLexLt ord x y) : List.GenLexLe ord x y := List.genLexLe_iff.mpr (Or.inr h)
theorem genLexLt_of_strictPrefix (ord : ℕ → LinearOrder α) {x y : List α}
    (h : List.StrictPrefix x y) : List.GenLexLt ord x y := List.genLexLt_def ord x y ▸ Or.inl h
theorem genLexLe_of_isPrefix (ord : ℕ → LinearOrder α) {x y : List α} (h : x <+: y) :
    List.GenLexLe ord x y :=
  List.genLexLe_iff.mpr
    ((List.isPrefix_iff_eq_or_strictPrefix.mp h).imp id (genLexLt_of_strictPrefix ord))
theorem genLexLt_of_genLexLe_of_ne {ord : ℕ → LinearOrder α} {x y : List α}
    (hle : List.GenLexLe ord x y) (hne : x ≠ y) : List.GenLexLt ord x y :=
  (List.genLexLe_iff.mp hle).resolve_left hne
theorem genLexLt_of_genLexLt_of_genLexLe {ord : ℕ → LinearOrder α} {x y z : List α}
    (hxy : List.GenLexLt ord x y) (hyz : List.GenLexLe ord y z) : List.GenLexLt ord x z :=
  (List.genLexLe_iff.mp hyz).elim (· ▸ hxy) (List.genLexLt_trans hxy)
theorem genLexLt_of_genLexLe_of_genLexLt {ord : ℕ → LinearOrder α} {x y z : List α}
    (hxy : List.GenLexLe ord x y) (hyz : List.GenLexLt ord y z) : List.GenLexLt ord x z :=
  (List.genLexLe_iff.mp hxy).elim (· ▸ hyz) (fun h' ↦ List.genLexLt_trans h' hyz)
theorem genLexLt_append_right_of_length_eq {ord : ℕ → LinearOrder α} {x y : List α}
    (hlen : x.length = y.length) (hxy : List.GenLexLt ord x y) (s s' : List α) :
    List.GenLexLt ord (x ++ s) (y ++ s') := by
  obtain ⟨k, hx, hy, htk, hlt⟩ := (List.genLexLt_iff_exists_index_of_length_eq hlen).mp hxy
  exact List.genLexLt_iff_strictPrefix_or_exists_index.mpr (Or.inr ⟨k,
    lt_of_lt_of_le hx (List.length_append ▸ Nat.le_add_right _ _),
    lt_of_lt_of_le hy (List.length_append ▸ Nat.le_add_right _ _),
    by rw [List.take_append_of_le_length hx.le, List.take_append_of_le_length hy.le, htk],
    by rwa [List.getElem_append_left hx, List.getElem_append_left hy]⟩)
theorem infGenLexLt_infGenLexLe {ord : ℕ → LinearOrder α} {x y : ℕ → α}
    (h : InfiniteWord.InfGenLexLt ord x y) : InfiniteWord.InfGenLexLe ord x y :=
  InfiniteWord.infGenLexLe_iff.mpr (Or.inr h)
private lemma eq_infPrepend_infPrefix_infCons_infDrop (w : ℕ → α) (k : ℕ) :
    w = infPrepend (List.infPrefix w k) (infCons (w k) (infDrop w (k + 1))) := by
  have h1 := eq_infPrepend_infPrefix_infDrop w (k + 1)
  rw [List.infPrefix_succ, infPrepend_append, infPrepend_singleton] at h1
  refine h1.trans (congrArg (infPrepend (List.infPrefix w k)) (funext fun i ↦ ?_))
  cases i <;> simp [infDrop, Nat.add_assoc]
/-- Decomposition characterization of `InfiniteWord.InfGenLexLt`. -/
theorem infGenLexLt_iff_exists_prepend {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    InfiniteWord.InfGenLexLt ord x y ↔
      ∃ (p : List α) (a b : α) (s s' : ℕ → α),
        x = infPrepend p (infCons a s) ∧ y = infPrepend p (infCons b s') ∧
          List.posLt ord p.length a b := by
  rw [InfiniteWord.infGenLexLt_iff]
  refine ⟨fun ⟨k, hpref, hlt⟩ ↦ ⟨List.infPrefix x k, x k, y k, infDrop x (k + 1),
      infDrop y (k + 1), eq_infPrepend_infPrefix_infCons_infDrop x k,
      hpref ▸ eq_infPrepend_infPrefix_infCons_infDrop y k, by simpa using hlt⟩, ?_⟩
  rintro ⟨p, a, b, s, s', rfl, rfl, hlt⟩
  refine ⟨p.length, by rw [infPrefix_infPrepend_self, infPrefix_infPrepend_self], ?_⟩
  have ha : infPrepend p (infCons a s) p.length = a := by
    simpa only [Nat.add_zero, infCons_zero] using infPrepend_add_length p (infCons a s) 0
  have hb : infPrepend p (infCons b s') p.length = b := by
    simpa only [Nat.add_zero, infCons_zero] using infPrepend_add_length p (infCons b s') 0
  rwa [ha, hb]
theorem infGenLexLt_of_infGenLexLe_of_ne {ord : ℕ → LinearOrder α} {x y : ℕ → α}
    (hle : InfiniteWord.InfGenLexLe ord x y) (hne : x ≠ y) : InfiniteWord.InfGenLexLt ord x y :=
  (InfiniteWord.infGenLexLe_iff.mp hle).resolve_left hne
theorem infGenLexLt_of_infGenLexLt_of_infGenLexLe {ord : ℕ → LinearOrder α} {x y z : ℕ → α}
    (hxy : InfiniteWord.InfGenLexLt ord x y) (hyz : InfiniteWord.InfGenLexLe ord y z) :
    InfiniteWord.InfGenLexLt ord x z :=
  (InfiniteWord.infGenLexLe_iff.mp hyz).elim (· ▸ hxy) (InfiniteWord.infGenLexLt_trans hxy)
theorem infGenLexLt_of_infGenLexLe_of_infGenLexLt {ord : ℕ → LinearOrder α} {x y z : ℕ → α}
    (hxy : InfiniteWord.InfGenLexLe ord x y) (hyz : InfiniteWord.InfGenLexLt ord y z) :
    InfiniteWord.InfGenLexLt ord x z :=
  (InfiniteWord.infGenLexLe_iff.mp hxy).elim (· ▸ hyz)
    (fun h' ↦ InfiniteWord.infGenLexLt_trans h' hyz)
theorem infGenLexLt_of_genLexLt_infPrefix {ord : ℕ → LinearOrder α} {w₁ w₂ : ℕ → α} {n : ℕ}
    (h : List.GenLexLt ord (List.infPrefix w₁ n) (List.infPrefix w₂ n)) :
    InfiniteWord.InfGenLexLt ord w₁ w₂ := by
  obtain ⟨k, hk₁, _, htk, hlt⟩ := (List.genLexLt_iff_exists_index_of_length_eq (by simp)).mp h
  have hkn : k < n := by simpa using hk₁
  exact InfiniteWord.infGenLexLt_iff.mpr
    ⟨k, by simpa only [List.infPrefix_take, Nat.min_eq_left hkn.le] using htk,
      by simpa only [List.getElem_infPrefix] using hlt⟩
theorem genLexLt_infPrepend_of_length_eq {ord : ℕ → LinearOrder α} {u v : List α}
    (hlen : u.length = v.length) (huv : List.GenLexLt ord u v) (s s' : ℕ → α) :
    InfiniteWord.InfGenLexLt ord (infPrepend u s) (infPrepend v s') :=
  infGenLexLt_of_genLexLt_infPrefix (n := u.length)
    (by rwa [infPrefix_infPrepend_self, hlen, infPrefix_infPrepend_self])
/-- Equal-length `List.periodicWord` bridge for `List.GenLexLt` and `InfiniteWord.InfGenLexLt`. -/
theorem genLexLt_iff_infGenLexLt_periodicWord_of_length_eq {ord : ℕ → LinearOrder α}
    {u v : List α} (hu : u ≠ []) (hv : v ≠ []) (hlen : u.length = v.length) :
    List.GenLexLt ord u v ↔
      InfiniteWord.InfGenLexLt ord (List.periodicWord u hu) (List.periodicWord v hv) := by
  refine ⟨fun huv ↦ ?_, fun hlt ↦ ?_⟩
  · rw [← infPrepend_self_periodicWord u hu, ← infPrepend_self_periodicWord v hv]
    exact genLexLt_infPrepend_of_length_eq hlen huv _ _
  · obtain ⟨k, hpref, hlt⟩ := InfiniteWord.infGenLexLt_iff.mp hlt
    have hk : k < u.length := by_contra fun hge ↦ by
      have ht := congrArg (List.take u.length) hpref
      rw [List.infPrefix_take, List.infPrefix_take, Nat.min_eq_left (Nat.not_lt.mp hge),
        ← infPrepend_self_periodicWord u hu, infPrefix_infPrepend_self,
        hlen, ← infPrepend_self_periodicWord v hv, infPrefix_infPrepend_self] at ht
      subst ht; exact List.posLt_irrefl ord k _ hlt
    exact (List.genLexLt_iff_exists_index_of_length_eq hlen).mpr ⟨k, hk, hlen ▸ hk,
      by rwa [← infPrefix_periodicWord_of_le u hu hk.le,
        ← infPrefix_periodicWord_of_le v hv (hlen ▸ hk.le)],
      by rwa [← List.periodicWord_of_lt u hu hk, ← List.periodicWord_of_lt v hv (hlen ▸ hk)]⟩
theorem genLexLe_iff_infGenLexLe_periodicWord_of_length_eq {ord : ℕ → LinearOrder α}
    {u v : List α} (hu : u ≠ []) (hv : v ≠ []) (hlen : u.length = v.length) :
    List.GenLexLe ord u v ↔
      InfiniteWord.InfGenLexLe ord (List.periodicWord u hu) (List.periodicWord v hv) := by
  rw [← List.not_genLexLt_iff, ← InfiniteWord.not_infGenLexLt_iff,
    genLexLt_iff_infGenLexLt_periodicWord_of_length_eq hv hu hlen.symm]
theorem infGenLexLt_dualGenOrder_iff {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    InfiniteWord.InfGenLexLt (List.dualGenOrder ord) x y ↔ InfiniteWord.InfGenLexLt ord y x := by
  simp only [InfiniteWord.infGenLexLt_iff, List.posLt_dualGenOrder_iff]
  exact exists_congr fun _ ↦ and_congr_left' eq_comm
theorem infGenLexLe_dualGenOrder_iff {ord : ℕ → LinearOrder α} {x y : ℕ → α} :
    InfiniteWord.InfGenLexLe (List.dualGenOrder ord) x y ↔ InfiniteWord.InfGenLexLe ord y x := by
  simp only [InfiniteWord.infGenLexLe_iff, infGenLexLt_dualGenOrder_iff, eq_comm]
theorem genLexLt_dualGenOrder_iff_of_length_eq {ord : ℕ → LinearOrder α} {x y : List α}
    (hlen : x.length = y.length) :
    List.GenLexLt (List.dualGenOrder ord) x y ↔ List.GenLexLt ord y x := by
  rw [List.genLexLt_iff_exists_index_of_length_eq hlen,
    List.genLexLt_iff_exists_index_of_length_eq hlen.symm]
  exact ⟨fun ⟨k, hx, hy, htk, hlt⟩ ↦ ⟨k, hy, hx, htk.symm, List.posLt_dualGenOrder_iff.mp hlt⟩,
    fun ⟨k, hy, hx, htk, hlt⟩ ↦ ⟨k, hx, hy, htk.symm, List.posLt_dualGenOrder_iff.mpr hlt⟩⟩
theorem genLexLe_dualGenOrder_iff_of_length_eq {ord : ℕ → LinearOrder α} {x y : List α}
    (hlen : x.length = y.length) :
    List.GenLexLe (List.dualGenOrder ord) x y ↔ List.GenLexLe ord y x := by
  rw [List.genLexLe_iff, List.genLexLe_iff, genLexLt_dualGenOrder_iff_of_length_eq hlen, eq_comm]
theorem infGenLexLe_genLexLe_infPrefix {ord : ℕ → LinearOrder α} {w₁ w₂ : ℕ → α}
    (h : InfiniteWord.InfGenLexLe ord w₁ w₂) (n : ℕ) :
    List.GenLexLe ord (List.infPrefix w₁ n) (List.infPrefix w₂ n) := by
  rcases InfiniteWord.infGenLexLe_iff.mp h with rfl | hlt
  · exact List.genLexLe_refl ord _
  · obtain ⟨k, hpref, hlt⟩ := InfiniteWord.infGenLexLt_iff.mp hlt
    by_cases hkn : k < n
    · exact List.genLexLe_iff.mpr (Or.inr ((List.genLexLt_iff_exists_index_of_length_eq
        (by simp)).mpr ⟨k, by simpa using hkn, by simpa using hkn,
        by rw [List.infPrefix_take, List.infPrefix_take, Nat.min_eq_left hkn.le, hpref],
        by simpa using hlt⟩))
    · have ht := congrArg (List.take n) hpref
      exact List.genLexLe_iff.mpr (Or.inl (by rwa [List.infPrefix_take, List.infPrefix_take,
        Nat.min_eq_left (Nat.not_lt.mp hkn)] at ht))

end GenLexBridge

section PrefixRelationsBridge
variable {α : Type*}

theorem PrefixCompat.refl (u : List α) : PrefixCompat u u :=
  prefixCompat_iff.mpr (Or.inl List.prefix_rfl)
theorem PrefixCompat.symm {u v : List α} (h : PrefixCompat u v) : PrefixCompat v u :=
  prefixCompat_iff.mpr (Or.symm (prefixCompat_iff.mp h))
/-- `PrefixCompat u v` holds iff `u` and `v` agree up to `min u.length v.length`. -/
theorem prefixCompat_iff_take_min {u v : List α} :
    PrefixCompat u v ↔ u.take (min u.length v.length) = v.take (min u.length v.length) := by
  rw [prefixCompat_iff]; rcases le_total u.length v.length with hle | hge
  · rw [Nat.min_eq_left hle, List.take_length, ← List.prefix_iff_eq_take]
    exact ⟨(·.elim id fun h ↦
      (h.eq_of_length (le_antisymm h.length_le hle)) ▸ List.prefix_rfl), Or.inl⟩
  · rw [Nat.min_eq_right hge, List.take_length, eq_comm, ← List.prefix_iff_eq_take]
    exact ⟨(·.elim (fun h ↦
      (h.eq_of_length (le_antisymm h.length_le hge)) ▸ List.prefix_rfl) id), Or.inr⟩
theorem PrefixCompat.eq_of_length_eq {u v : List α} (h : PrefixCompat u v)
    (hlen : u.length = v.length) : u = v := by
  have ht := prefixCompat_iff_take_min.mp h
  rwa [hlen, Nat.min_self, List.take_length, ← hlen, List.take_length] at ht
theorem PrefixCompat.isPrefix_of_length_le {u v : List α} (h : PrefixCompat u v)
    (hle : u.length ≤ v.length) : u <+: v := by
  have ht := prefixCompat_iff_take_min.mp h
  rw [Nat.min_eq_left hle, List.take_length] at ht; exact List.prefix_iff_eq_take.mpr ht
/-- Two-word `ChainPrefixCompat [u, v]` coincides with `PrefixCompat u v`. -/
@[grind =] theorem chainPrefixCompat_pair_iff {u v : List α} :
    ChainPrefixCompat [u, v] ↔ PrefixCompat u v := by
  rw [chainPrefixCompat_iff]
  refine ⟨fun h ↦ prefixCompat_iff.mpr ?_, fun h w hw x hx hmin ↦ ?_⟩
  · rcases le_total u.length v.length with hle | hge
    · exact Or.inl (h u (by simp) v (by simp) fun z hz ↦ by
        rcases List.mem_pair.mp hz with rfl | rfl <;> [exact le_rfl; exact hle])
    · exact Or.inr (h v (by simp) u (by simp) fun z hz ↦ by
        rcases List.mem_pair.mp hz with rfl | rfl <;> [exact hge; exact le_rfl])
  · have hpair : PrefixCompat w x := by
      rcases List.mem_pair.mp hw with rfl | rfl <;> rcases List.mem_pair.mp hx with rfl | rfl <;>
        first | exact PrefixCompat.refl _ | exact h | exact h.symm
    exact hpair.isPrefix_of_length_le (hmin x hx)
/-- Three-word `ChainPrefixCompat [u, v, w]` holds iff `u`, `v`, and `w` agree up to
`min u.length (min v.length w.length)`. -/
theorem chainPrefixCompat_triple_iff {u v w : List α} :
    ChainPrefixCompat [u, v, w] ↔
      let m := min u.length (min v.length w.length)
      u.take m = v.take m ∧ v.take m = w.take m := by
  rw [chainPrefixCompat_iff]; set m := min u.length (min v.length w.length)
  have hmu : m ≤ u.length := Nat.min_le_left _ _
  have hmv : m ≤ v.length := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
  have hmw : m ≤ w.length := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
  refine ⟨fun h ↦ ?_, fun ⟨huv, hvw⟩ x hx y hy hmin ↦ ?_⟩
  · obtain ⟨z₀, hz₀, hlen⟩ : ∃ z ∈ ([u, v, w] : List (List α)), z.length = m := by
      by_cases hu : u.length = m; · exact ⟨u, by simp, hu⟩
      by_cases hv : v.length = m; · exact ⟨v, by simp, hv⟩
      exact ⟨w, by simp, by omega⟩
    have hp : ∀ z ∈ ([u, v, w] : List (List α)), z₀ = z.take m := fun z hz ↦
      hlen ▸ List.prefix_iff_eq_take.mp (h z₀ hz₀ z hz fun z' hz' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
        rcases hz' with rfl | rfl | rfl <;> omega)
    exact ⟨(hp u (by simp)).symm.trans (hp v (by simp)),
      (hp v (by simp)).symm.trans (hp w (by simp))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    have hxm : x.length = m := by
      have := hmin u (by simp); have := hmin v (by simp); have := hmin w (by simp)
      rcases hx with rfl | rfl | rfl <;> omega
    have hux : u.take m = x.take m := by
      rcases hx with rfl | rfl | rfl <;> [rfl; exact huv; exact huv.trans hvw]
    have huy : u.take m = y.take m := by
      rcases hy with rfl | rfl | rfl <;> [rfl; exact huv; exact huv.trans hvw]
    rw [List.prefix_iff_eq_take, hxm, ← hux.symm.trans huy, ← hxm, List.take_length]
theorem PrefixLe.refl (ord : ℕ → LinearOrder α) (u : List α) : PrefixLe ord u u :=
  prefixLe_iff.mpr (List.genLexLe_refl ord _)
theorem PrefixCompat.prefixLe (ord : ℕ → LinearOrder α) {u v : List α}
    (h : PrefixCompat u v) : PrefixLe ord u v :=
  prefixLe_iff.mpr (List.genLexLe_iff.mpr (Or.inl (prefixCompat_iff_take_min.mp h)))
theorem prefixCompat_iff_prefixLe_and_prefixLe {ord : ℕ → LinearOrder α} {u v : List α} :
    PrefixCompat u v ↔ PrefixLe ord u v ∧ PrefixLe ord v u := by
  rw [prefixCompat_iff_take_min, prefixLe_iff, prefixLe_iff, Nat.min_comm v.length u.length]
  exact ⟨fun h ↦ ⟨List.genLexLe_iff.mpr (Or.inl h), List.genLexLe_iff.mpr (Or.inl h.symm)⟩,
    fun ⟨h₁, h₂⟩ ↦ List.genLexLe_antisymm h₁ h₂⟩
@[grind =] theorem prefixLe_dualGenOrder_iff {ord : ℕ → LinearOrder α} {u v : List α} :
    PrefixLe (List.dualGenOrder ord) u v ↔ PrefixLe ord v u := by
  rw [prefixLe_iff, prefixLe_iff, Nat.min_comm v.length u.length]
  exact genLexLe_dualGenOrder_iff_of_length_eq (by simp)
theorem prefixLe_of_genLexLe {ord : ℕ → LinearOrder α} {u v : List α}
    (h : List.GenLexLe ord u v) : PrefixLe ord u v := by
  rcases List.genLexLe_iff.mp h with rfl | hlt
  · exact PrefixLe.refl ord u
  · rcases List.genLexLt_iff_strictPrefix_or_exists_index.mp hlt with hsp | ⟨k, hu, hv, htk, hab⟩
    · exact PrefixCompat.prefixLe ord (prefixCompat_iff.mpr (Or.inl hsp.isPrefix))
    · have hkm : k < min u.length v.length := lt_min hu hv
      exact prefixLe_iff.mpr (List.genLexLe_iff.mpr (Or.inr
        ((List.genLexLt_iff_exists_index_of_length_eq (by simp)).mpr ⟨k, by simp [hkm],
          by simp [hkm], by rw [List.take_take, List.take_take, Nat.min_eq_left hkm.le]; exact htk,
          by simpa only [List.getElem_take] using hab⟩)))
theorem infPrefixCompat_nil (w : ℕ → α) : InfPrefixCompat [] w := by simp
theorem infPrefixCompat_infPrefix (w : ℕ → α) (n : ℕ) :
    InfPrefixCompat (List.infPrefix w n) w := by simp
theorem infPrefixCompat_infPrepend_self (u : List α) (w : ℕ → α) :
    InfPrefixCompat u (infPrepend u w) := infPrefixCompat_iff.mpr (infPrefix_infPrepend_self u w)
theorem infPrefixCompat_self_periodicWord (u : List α) (hu : u ≠ []) :
    InfPrefixCompat u (List.periodicWord u hu) := by
  rw [infPrefixCompat_iff, ← infPrepend_self_periodicWord u hu, infPrefix_infPrepend_self]
theorem infPrefixCompat_iff_infPrefixLe_and_finPrefixLeInf {ord : ℕ → LinearOrder α}
    {v : List α} {w : ℕ → α} :
    InfPrefixCompat v w ↔ InfPrefixLe ord w v ∧ FinPrefixLeInf ord v w := by
  rw [infPrefixCompat_iff, infPrefixLe_iff, finPrefixLeInf_iff]
  exact ⟨fun h ↦ ⟨List.genLexLe_iff.mpr (Or.inl h), List.genLexLe_iff.mpr (Or.inl h.symm)⟩,
    fun ⟨h₁, h₂⟩ ↦ List.genLexLe_antisymm h₁ h₂⟩
@[grind =] theorem infPrefixLe_dualGenOrder_iff {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {v : List α} :
    InfPrefixLe (List.dualGenOrder ord) w v ↔ FinPrefixLeInf ord v w := by
  rw [infPrefixLe_iff, finPrefixLeInf_iff]
  exact genLexLe_dualGenOrder_iff_of_length_eq (List.length_infPrefix w v.length)
@[grind =] theorem finPrefixLeInf_dualGenOrder_iff {ord : ℕ → LinearOrder α}
    {v : List α} {w : ℕ → α} :
    FinPrefixLeInf (List.dualGenOrder ord) v w ↔ InfPrefixLe ord w v := by
  rw [finPrefixLeInf_iff, infPrefixLe_iff]
  exact genLexLe_dualGenOrder_iff_of_length_eq (List.length_infPrefix w v.length).symm

end PrefixRelationsBridge

section GenLyndonFactBridge
variable {α : Type*}

theorem isGenLyndon_iff_forall_lt {ord : ℕ → LinearOrder α} {w : List α} :
    List.IsGenLyndon ord w ↔
      w ≠ [] ∧ ∀ k < w.length, 0 < k → List.GenLexLt ord w (w.rotate k) := by
  rw [List.isGenLyndon_iff_lt_rotate]
  exact and_congr_right fun _ ↦ ⟨fun h k hk h0 ↦ h k h0 hk, fun h k h0 hk ↦ h k hk h0⟩
private lemma exists_min_genLexLe_of_ne_nil (ord : ℕ → LinearOrder α) :
    ∀ {xs : List (List α)}, xs ≠ [] → ∃ m ∈ xs, ∀ u ∈ xs, List.GenLexLe ord m u
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun u hu ↦ by
      rcases List.mem_singleton.mp hu with rfl; exact List.genLexLe_refl ord u⟩
  | a :: b :: xs, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := exists_min_genLexLe_of_ne_nil ord (List.cons_ne_nil b xs)
    rcases List.genLexLe_total ord a m with ham | hma
    · exact ⟨a, List.mem_cons_self, fun u hu ↦ (List.mem_cons.mp hu).elim
        (· ▸ List.genLexLe_refl ord u) (List.genLexLe_trans ham ∘ hm_le u)⟩
    · exact ⟨m, List.mem_cons_of_mem a hm_mem, fun u hu ↦
        (List.mem_cons.mp hu).elim (· ▸ hma) (hm_le u)⟩
private lemma rotate_ne_self_of_isPrimitive {w : List α} (hw : List.IsPrimitive w)
    {k j : ℕ} (hk : k < w.length) (hj0 : 0 < j) (hj : j < w.length) :
    (w.rotate k).rotate j ≠ w.rotate k := fun heq ↦ hw.2 j hj0 hj <| by
  have hback : ((w.rotate k).rotate j).rotate (w.length - k) = w.rotate j := by
    rw [List.rotate_rotate, List.rotate_rotate, show k + (j + (w.length - k)) = j + w.length
      by omega, ← List.rotate_rotate, show w.length =
        (w.rotate j).length by rw [List.length_rotate],
      List.rotate_length]
  rw [← hback, heq, List.rotate_rotate, Nat.add_sub_of_le hk.le, List.rotate_length]
/-- Every primitive finite word `w` has a rotation `w.rotate k` (`k < w.length`) satisfying
`List.IsGenLyndon ord (w.rotate k)`. -/
theorem exists_rotate_isGenLyndon_of_isPrimitive (ord : ℕ → LinearOrder α) {w : List α}
    (hw : List.IsPrimitive w) : ∃ k < w.length, List.IsGenLyndon ord (w.rotate k) := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.1
  obtain ⟨m, hm_mem, hm_min⟩ :=
    exists_min_genLexLe_of_ne_nil ord (by simp [hw.1] : (List.range w.length).map w.rotate ≠ [])
  rcases List.mem_map.mp hm_mem with ⟨k, hk_mem, rfl⟩
  have hk : k < w.length := List.mem_range.mp hk_mem
  refine ⟨k, hk, List.isGenLyndon_iff_lt_rotate.mpr ⟨by simpa using hw.1, fun j hj0 hj ↦ ?_⟩⟩
  rw [List.length_rotate] at hj
  have hrot : (w.rotate k).rotate j = w.rotate ((k + j) % w.length) := by
    rw [List.rotate_rotate, ← List.rotate_mod]
  exact genLexLt_of_genLexLe_of_ne (hrot ▸ hm_min _ (List.mem_map.mpr
    ⟨(k + j) % w.length, List.mem_range.mpr (Nat.mod_lt _ hpos), rfl⟩))
    (rotate_ne_self_of_isPrimitive hw hk hj0 hj).symm
/-- Prepend characterization of `InfiniteWord.IsInfGenLyndon`. -/
theorem isInfGenLyndon_iff_forall_prepend {ord : ℕ → LinearOrder α} {w : ℕ → α} :
    InfiniteWord.IsInfGenLyndon ord w ↔
      ∀ (u : List α) (s : ℕ → α), u ≠ [] → w = infPrepend u s →
        InfiniteWord.InfGenLexLt ord w s := by
  rw [InfiniteWord.isInfGenLyndon_iff]
  refine ⟨fun hw u s hu hsplit ↦ ?_, fun h k hk ↦ ?_⟩
  · exact (by rw [hsplit, infDrop_infPrepend_self] : s = infDrop w u.length) ▸
      hw u.length (List.length_pos_of_ne_nil hu)
  · exact h (List.infPrefix w k) (infDrop w k)
      (List.infPrefix_eq_nil.not.mpr hk.ne') (eq_infPrepend_infPrefix_infDrop w k)
theorem isPrimitiveInf_of_isInfGenLyndon {ord : ℕ → LinearOrder α} {w : ℕ → α}
    (hw : InfiniteWord.IsInfGenLyndon ord w) : IsPrimitiveInf w :=
  isPrimitiveInf_iff_forall_infDrop_ne.mpr fun k hk heq ↦ by
    have hlt := InfiniteWord.isInfGenLyndon_iff.mp hw k hk
    change InfiniteWord.InfGenLexLt ord w (infDrop w k) at hlt
    rw [heq] at hlt; exact InfiniteWord.infGenLexLt_irrefl ord w hlt
/-- Cons characterization of `List.IsFinGenLyndonFact ord w (l :: ls)`. -/
theorem isFinGenLyndonFact_cons_iff {ord : ℕ → LinearOrder α} {w l : List α}
    {ls : List (List α)} :
    List.IsFinGenLyndonFact ord w (l :: ls) ↔
      l ++ ls.flatten = w ∧ List.IsGenLyndon ord l ∧
        List.IsFinGenLyndonFact ord ls.flatten ls ∧
        ∀ (hls : ls ≠ []) (hl : l ≠ [])
          (h0 : ls[0]'(List.length_pos_of_ne_nil hls) ≠ []),
          InfiniteWord.InfGenLexLe ord
            (List.periodicWord (ls[0]'(List.length_pos_of_ne_nil hls)) h0)
            (List.periodicWord l hl) := by
  rw [List.isFinGenLyndonFact_def, List.isFinGenLyndonFact_def]
  refine ⟨fun ⟨hflat, hall, hmono⟩ ↦ ?_, fun ⟨hflat, hl, ⟨_, hall, hmono⟩, hhead⟩ ↦ ?_⟩
  · simp only [List.flatten_cons] at hflat
    refine ⟨hflat, hall l List.mem_cons_self, ⟨rfl, fun x hx ↦ hall x (List.mem_cons_of_mem l hx),
      fun i hi h0 h1 ↦ ?_⟩, fun hls hl h0 ↦ ?_⟩
    · have hi' : (i + 1) + 1 < (l :: ls).length := by simp; omega
      simpa only [List.getElem_cons_succ] using hmono (i + 1) hi' h0 h1
    · have hpos : 0 + 1 < (l :: ls).length := by simp [List.length_pos_of_ne_nil hls]
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hmono 0 hpos hl h0
  · refine ⟨by simpa only [List.flatten_cons] using hflat, fun x hx ↦
      (List.mem_cons.mp hx).elim (· ▸ hl) (hall x), fun i hi h0 h1 ↦ ?_⟩
    cases i with
    | zero =>
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using
        hhead (List.ne_nil_of_length_pos (by simp only [List.length_cons] at hi; omega)) h0 h1
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa only [List.getElem_cons_succ] using hmono i hi h0 h1
/-- Transitive nonincreasing $\omega$-power comparison for `i ≤ j < ls.length`. -/
theorem periodicWord_ge_of_isFinGenLyndonFact_le {ord : ℕ → LinearOrder α} {w : List α}
    {ls : List (List α)} (hf : List.IsFinGenLyndonFact ord w ls) {i j : ℕ}
    (hij : i ≤ j) (hj : j < ls.length) (hi0 : ls[i]'(lt_of_le_of_lt hij hj) ≠ [])
    (hj0 : ls[j] ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord ls[j] hj0)
      (List.periodicWord (ls[i]'(lt_of_le_of_lt hij hj)) hi0) := by
  rw [List.isFinGenLyndonFact_def] at hf
  induction j, hij using Nat.le_induction with
  | base => exact InfiniteWord.infGenLexLe_refl ord _
  | succ k _ ih =>
    have hk_lt : k < ls.length := Nat.lt_of_succ_lt hj
    have hk_ne : ls[k] ≠ [] := (hf.2.1 ls[k] (List.getElem_mem hk_lt)).ne_nil
    exact InfiniteWord.infGenLexLe_trans (hf.2.2 k hj hk_ne hj0) (ih hk_lt hi0 hk_ne)
/-- Transitive nonincreasing $\omega$-power comparison for `i ≤ j` in `.infinite factors`. -/
theorem periodicWord_ge_of_isNonincreasingGenLyndonFact_le {ord : ℕ → LinearOrder α}
    {w : ℕ → α} {factors : ℕ → List α}
    (hf : InfiniteWord.IsNonincreasingGenLyndonFact ord w (.infinite factors))
    {i j : ℕ} (hij : i ≤ j) (hi : factors i ≠ []) (hj : factors j ≠ []) :
    InfiniteWord.InfGenLexLe ord (List.periodicWord (factors j) hj)
      (List.periodicWord (factors i) hi) := by
  rw [InfiniteWord.isNonincreasingGenLyndonFact_infinite_iff] at hf
  induction j, hij using Nat.le_induction with
  | base => exact InfiniteWord.infGenLexLe_refl ord _
  | succ k _ ih =>
    have hk_ne : factors k ≠ [] := (hf.2.1 k).ne_nil
    exact InfiniteWord.infGenLexLe_trans (hf.2.2 k hk_ne hj) (ih hk_ne)

end GenLyndonFactBridge

end Papers.arxiv_1905_04746
