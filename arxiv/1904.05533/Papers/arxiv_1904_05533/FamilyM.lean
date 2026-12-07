module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Tannock, Michael Albert, "Prolific
   Compositions", arXiv:1904.05533 (v4), https://arxiv.org/abs/1904.05533v4, DOI:
   https://doi.org/10.23638/DMTCS-21-2-10. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_05533.MinimalProlificAutomaton

/-!
# Section 4 (Part 3): The Multiplicity Family `M_k` and Albert–Tannock Conjecture

Formalization under standard Lean axioms of the parametric family `M_k = 122 1^k 221`
(`0 ≤ k ≤ 8`) and Conjecture 1 (`minimalprolific.tex:260-274`) of
Michael Albert and Murray Tannock, *Prolific Compositions* (`arXiv:1904.05533v4`,
`DMTCS 21(2):10, 2019`).

## Main declarations

- `familyM`: parametric composition `122 1^k 221`.
- `card_minProlific_familyM_zero` through `card_minProlific_familyM_eight`: exact basis
  cardinalities `|(minProlific (familyM k))| = k + 1` for all `0 ≤ k ≤ 8`.
- `albertTannockProlificConjecture_iff`: bridge to the open `Prop`
  `Combinatorics.AlbertTannockProlificConjecture`.
- `exists_card_minProlific_eq_le_nine`: realization of multiplicities `0 ≤ r ≤ 9` under standard
  Lean axioms.
-/

public section

namespace Papers.arxiv_1904_05533

open Combinatorics
open scoped Finset

/-! ### 1. Reflected Pruned-Automaton Basis Verifier -/
section FastBasisVerifier

private def fastLastOneAux (p : ℕ) : List ℕ+ → ℕ → ℕ → ℕ
  | [], _, best => best
  | x :: xs, idx, best =>
    fastLastOneAux p xs (idx + 1) (if idx ≤ p ∧ x = 1 then idx else best)

private lemma fastLastOneAux_eq {u : Comp} (hu₁ : u.first = 1) (p : ℕ) :
    ∀ (xs : List ℕ+) (k best : ℕ), u.blocks.drop k = xs →
      ∀ (hbest : best < u.length), best ≤ p → u.part ⟨best, hbest⟩ = 1 →
      (∀ j : Fin u.length, j.1 < k → j.1 ≤ p → u.part j = 1 → j.1 ≤ best) →
      fastLastOneAux p xs k best = (lastOneIdx u hu₁ p).1 := by
  intro xs; induction xs with
  | nil =>
    intro k best hdrop hbest hbp hb1 hmax
    have hk_ge : u.length ≤ k := by
      rw [PosComposition.length_def]; exact List.drop_eq_nil_iff.mp hdrop
    have hle₁ : (lastOneIdx u hu₁ p).1 ≤ best :=
      hmax _ (lt_of_lt_of_le (lastOneIdx u hu₁ p).isLt hk_ge) (lastOneIdx_val_le u hu₁ p)
        (part_lastOneIdx u hu₁ p)
    have hle₂ : best ≤ (lastOneIdx u hu₁ p).1 := le_lastOneIdx hu₁ hbp hb1
    dsimp only [fastLastOneAux]; omega
  | cons x xs ih =>
    intro k best hdrop hbest hbp hb1 hmax
    have hk_lt_blocks : k < u.blocks.length := by
      by_contra hge
      have hnil := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
      rw [hnil] at hdrop; cases hdrop
    have hk_lt : k < u.length := by rwa [PosComposition.length_def]
    have hdrop_eq : u.blocks[k]'hk_lt_blocks :: u.blocks.drop (k + 1) = x :: xs :=
      (List.drop_eq_getElem_cons hk_lt_blocks).symm.trans hdrop
    rcases List.cons.inj hdrop_eq with ⟨hx_eq, hdrop'⟩
    dsimp only [fastLastOneAux]
    by_cases hc : k ≤ p ∧ x = 1
    · rw [ite_eq_left hc]
      refine ih (k + 1) k hdrop' hk_lt hc.1 ?_ fun j hjk _ _ ↦ by omega
      rw [PosComposition.part_def]; exact hx_eq.trans hc.2
    · rw [ite_eq_right hc]
      refine ih (k + 1) best hdrop' hbest hbp hb1 fun j hjk hjp hj1 ↦ ?_
      by_cases hjk_eq : j.1 = k
      · exfalso; refine hc ⟨hjk_eq ▸ hjp, ?_⟩
        have hk_part : u.part ⟨k, hk_lt⟩ = x := by rw [PosComposition.part_def]; exact hx_eq
        have hj_eq : (⟨k, hk_lt⟩ : Fin u.length) = j := Fin.ext hjk_eq.symm
        exact hk_part.symm.trans (hj_eq ▸ hj1)
      · exact hmax j (by omega) hjp hj1

private def fastPrefixStep (l : List ℕ+) (p : ℕ) (x : ℕ+) : ℕ :=
  match l[p]? with
  | some a => if a ≤ x then p + 1 else p
  | none => p

private lemma fastPrefixStep_eq (u : Comp) (p : ℕ) (x : ℕ+) :
    fastPrefixStep u.blocks p x = prefixStep u p x := by
  rw [prefixStep_def]; dsimp only [fastPrefixStep]
  by_cases hp : p < u.length
  · have hp' : p < u.blocks.length := by rwa [← PosComposition.length_def]
    rw [List.getElem?_eq_getElem hp', dite_eq_left hp, PosComposition.part_def]; rfl
  · have hp' : u.blocks.length ≤ p := by rw [← PosComposition.length_def]; omega
    rw [List.getElem?_eq_none hp', dite_eq_right hp]

private def fastStep (l : List ℕ+) (st : ℕ × ℕ) (x : ℕ+) : ℕ × ℕ :=
  let L := l.length
  let p' := fastPrefixStep l st.1 x
  let loc := L - 1 - fastLastOneAux p' l 0 0
  let s_prev := if 0 < st.2 ∧ st.2 ≤ L then
    match l[L - st.2]? with
    | some a => if a ≤ x then st.2 - 1 else st.2
    | none => st.2
    else st.2
  (p', max s_prev loc)

private lemma fastStep_eq {u : Comp} (hu₁ : u.first = 1) (st : ℕ × ℕ) (x : ℕ+) :
    fastStep u.blocks st x = automatonStep u hu₁ st x := by
  rw [automatonStep_def]; dsimp only [fastStep]
  have hlast : fastLastOneAux (fastPrefixStep u.blocks st.1 x) u.blocks 0 0 =
      (lastOneIdx u hu₁ (prefixStep u st.1 x)).1 := by
    rw [fastPrefixStep_eq]
    exact fastLastOneAux_eq hu₁ (prefixStep u st.1 x) u.blocks 0 0 rfl u.length_pos
      (Nat.zero_le _) (u.first_eq_part_zero.symm.trans hu₁)
      fun j h _ _ ↦ absurd h (Nat.not_lt_zero _)
  have hloc : u.blocks.length - 1 - fastLastOneAux (fastPrefixStep u.blocks st.1 x) u.blocks 0 0 =
      localSuffixLen u hu₁ (prefixStep u st.1 x) := by
    rw [← PosComposition.length_def, localSuffixLen_def, hlast]
  have hs_eq : (if 0 < st.2 ∧ st.2 ≤ u.blocks.length then
        match u.blocks[u.blocks.length - st.2]? with
        | some a => if a ≤ x then st.2 - 1 else st.2
        | none => st.2
        else st.2) =
      if h : 0 < st.2 ∧ st.2 ≤ u.length then
        if u.part ⟨u.length - st.2, by omega⟩ ≤ x then st.2 - 1 else st.2
      else st.2 := by
    by_cases hs : 0 < st.2 ∧ st.2 ≤ u.length
    · have hs' : 0 < st.2 ∧ st.2 ≤ u.blocks.length := by rwa [← PosComposition.length_def]
      have hidx : u.blocks.length - st.2 < u.blocks.length := by
        rw [← PosComposition.length_def]; omega
      rw [ite_eq_left hs', dite_eq_left hs, List.getElem?_eq_getElem hidx]
      have hpart : u.blocks[u.blocks.length - st.2]'hidx =
          u.part ⟨u.length - st.2, by omega⟩ := by
        rw [PosComposition.part_def]; simp [PosComposition.length_def]
      dsimp only; rw [hpart]
    · have hs' : ¬ (0 < st.2 ∧ st.2 ≤ u.blocks.length) := by rwa [← PosComposition.length_def]
      rw [ite_eq_right hs', dite_eq_right hs]
  rw [hloc, fastPrefixStep_eq, hs_eq]

private def fastMinStep (l crit : List ℕ+) (st : ℕ × ℕ) (x : ℕ+) : Option (ℕ × ℕ) :=
  let st' := fastStep l st x
  if st' == st then none
  else if x ∈ crit && crit.all (fun y ↦ decide (¬ y < x) || fastStep l st y != st') then
    some st'
  else none

private lemma fastMinStep_eq {u : Comp} (hu₁ : u.first = 1) {crit : List ℕ+}
    (hcrit : ∀ y : ℕ+, y ∈ crit ↔ y ∈ criticalEndpoints u) (st : ℕ × ℕ) (x : ℕ+) :
    fastMinStep u.blocks crit st x = minAutomatonStep u hu₁ st x := by
  rw [minAutomatonStep_def]; dsimp only [fastMinStep]
  rw [fastStep_eq hu₁]
  by_cases hloop : automatonStep u hu₁ st x = st
  · simp [hloop]
  · have hbeq : (automatonStep u hu₁ st x == st) = false := beq_false_of_ne hloop
    rw [ite_eq_right hloop, hbeq, ite_eq_right Bool.false_ne_true]
    have hcond : (x ∈ crit &&
          crit.all (fun y ↦
            decide (¬ y < x) || fastStep u.blocks st y != automatonStep u hu₁ st x)) = true ↔
        x ∈ criticalEndpoints u ∧
          ∀ y ∈ criticalEndpoints u, y < x →
            automatonStep u hu₁ st y ≠ automatonStep u hu₁ st x := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
        ne_eq, hcrit, fastStep_eq hu₁, ← imp_iff_not_or]
    by_cases hc : x ∈ criticalEndpoints u ∧
        ∀ y ∈ criticalEndpoints u, y < x → automatonStep u hu₁ st y ≠ automatonStep u hu₁ st x
    · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
    · have hfalse : (x ∈ crit &&
            crit.all (fun y ↦
              decide (¬ y < x) || fastStep u.blocks st y != automatonStep u hu₁ st x)) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hc (hcond.mp h)
      rw [ite_eq_right hc, hfalse, ite_eq_right Bool.false_ne_true]

private def fastAccepts (l crit : List ℕ+) (w : List ℕ+) : Bool :=
  match w.foldlM (fastMinStep l crit) (0, l.length) with
  | some st => st.2 == 0
  | none => false

private lemma fastAccepts_eq {u : Comp} (hu₁ : u.first = 1) {crit : List ℕ+}
    (hcrit : ∀ y : ℕ+, y ∈ crit ↔ y ∈ criticalEndpoints u) (w : Comp) :
    fastAccepts u.blocks crit w.blocks = minAutomatonAccepts u hu₁ w := by
  dsimp only [fastAccepts]
  rw [minAutomatonAccepts_def, minAutomatonRun_def, ← PosComposition.length_def,
    ← automatonInit_def]
  have hfun : fastMinStep u.blocks crit = minAutomatonStep u hu₁ := by
    funext st x; exact fastMinStep_eq hu₁ hcrit st x
  rw [hfun]
  cases w.blocks.foldlM (minAutomatonStep u hu₁) (automatonInit u) with
  | none => rfl
  | some st => by_cases h : st.2 = 0 <;> simp [h]

private def fastDomSub : List ℕ+ → List ℕ+ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a ≤ b then fastDomSub as bs else fastDomSub (a :: as) bs

private lemma fastDomSub_eq_true_iff : ∀ (a b : List ℕ+),
    fastDomSub a b = true ↔ Order.DominatedSubword (· ≤ ·) a b
  | [], b => by simp [fastDomSub]
  | a :: as, [] => by dsimp only [fastDomSub]; rw [Order.dominatedSubword_nil_right_iff]; simp
  | a :: as, b :: bs => by
    dsimp only [fastDomSub]
    rw [Order.dominatedSubword_cons_cons_iff]
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab, fastDomSub_eq_true_iff as bs]
      exact ⟨fun h ↦ Or.inl ⟨hab, h⟩, fun h ↦ h.elim And.right fun h2 ↦
        (List.sublist_cons_self a as).dominatedSubword.trans h2⟩
    · rw [ite_eq_right hab, fastDomSub_eq_true_iff (a :: as) bs]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hab) id⟩

private def fastPathsAvoid (l crit : List ℕ+) (mins : List (List ℕ+)) :
    ℕ → ℕ × ℕ → List ℕ+ → Bool
  | 0, _, _ => false
  | fuel + 1, st, accRev =>
    if st.2 == 0 then
      mins.any fun w ↦ fastDomSub w accRev.reverse
    else crit.all fun x ↦
      match fastMinStep l crit st x with
      | some st' => fastPathsAvoid l crit mins fuel st' (x :: accRev)
      | none => true

private lemma fastPathsAvoid_spec {u : Comp} (hu₁ : u.first = 1) {crit : List ℕ+}
    (hcrit : ∀ y : ℕ+, y ∈ crit ↔ y ∈ criticalEndpoints u) (mins : List (List ℕ+)) :
    ∀ (fuel : ℕ) (st : ℕ × ℕ) (accRev : List ℕ+),
      fastPathsAvoid u.blocks crit mins fuel st accRev = true →
      ∀ tail ∈ minAutomatonPaths u hu₁ fuel st,
        ∃ w ∈ mins, Order.DominatedSubword (· ≤ ·) w (accRev.reverse ++ tail) := by
  intro fuel; induction fuel with
  | zero =>
    intro st _ _ tail htail
    rw [minAutomatonPaths_zero] at htail; cases htail
  | succ fuel ih =>
    intro st accRev h tail htail
    dsimp only [fastPathsAvoid] at h
    rw [minAutomatonPaths_succ] at htail
    by_cases hs0 : st.2 = 0
    · rw [ite_eq_left hs0, List.mem_singleton] at htail; subst htail
      rw [ite_eq_left (beq_iff_eq.mpr hs0), List.any_eq_true] at h
      rcases h with ⟨w, hw, hdom⟩
      exact ⟨w, hw, by rw [List.append_nil]; exact (fastDomSub_eq_true_iff w _).mp hdom⟩
    · have hbeq : (st.2 == 0) = false := beq_false_of_ne hs0
      rw [ite_eq_right hs0, List.mem_flatMap] at htail
      rw [hbeq, ite_eq_right Bool.false_ne_true, List.all_eq_true] at h
      rcases htail with ⟨x, _, hx_mem⟩
      cases hm : minAutomatonStep u hu₁ st x with
      | none => rw [hm] at hx_mem; cases hx_mem
      | some st' =>
        rw [hm, List.mem_map] at hx_mem
        rcases hx_mem with ⟨tl, htl, rfl⟩
        have hm_fast : fastMinStep u.blocks crit st x = some st' :=
          (fastMinStep_eq hu₁ hcrit st x).trans hm
        have hx_crit : x ∈ crit := by
          dsimp only [fastMinStep] at hm_fast
          split_ifs at hm_fast with h1 h2
          exact ((Bool.and_eq_true _ _).mp h2).1 |> decide_eq_true_eq.mp
        have hsub := h x hx_crit
        rw [hm_fast] at hsub
        simpa [List.reverse_cons, List.append_assoc] using ih st' (x :: accRev) hsub tl htl

private lemma eq_minProlific_of_finset_antichain_avoiding {u : Comp} (hu₁ : u.first = 1)
    (K : Finset Comp)
    (hacc : ∀ w ∈ K, minAutomatonAccepts u hu₁ w = true)
    (hanti : ∀ w₁ ∈ K, ∀ w₂ ∈ K, w₁ ≠ w₂ → ¬ compLe w₁ w₂)
    (havoid : ∀ z ∈ minAutomatonWords u hu₁, ∃ w ∈ K, compLe w z) :
    K = minProlific u := by
  refine eq_minProlific_of_avoiding_empty hu₁ K (fun w hw ↦ ?_) havoid
  have hw_pro := isProlific_of_minAutomatonAccepts hu₁ (hacc w hw)
  obtain ⟨m, hm, hmw⟩ := exists_mem_minProlific_le hw_pro
  have hm_acc := minAutomatonAccepts_of_isMinimalProlific (mem_minProlific_iff.mp hm)
  obtain ⟨w', hw', hw'm⟩ := havoid m ((mem_minAutomatonWords_iff hu₁ m).mpr hm_acc)
  have hw'_eq : w' = w := by
    by_contra hne
    exact hanti w' hw' w hw hne (hw'm.trans hmw)
  exact (le_antisymm (hw'_eq ▸ hw'm) hmw) ▸ hm

private def fastCheck (l crit : List ℕ+) (mins : List (List ℕ+)) (k : ℕ) : Bool :=
  mins.length == k + 1 &&
  mins.Nodup &&
  mins.all (fastAccepts l crit) &&
  mins.all (fun w₁ ↦ mins.all (fun w₂ ↦ w₁ == w₂ || !fastDomSub w₁ w₂)) &&
  fastPathsAvoid l crit mins (2 * l.length + 1) (0, l.length) []

private lemma card_minProlific_of_fastCheck {u : Comp} (hu₁ : u.first = 1) {crit : List ℕ+}
    (hcrit : ∀ y : ℕ+, y ∈ crit ↔ y ∈ criticalEndpoints u) (mins : List (List ℕ+))
    (hne : ∀ w ∈ mins, w ≠ []) (k : ℕ) (hcheck : fastCheck u.blocks crit mins k = true) :
    (minProlific u).card = k + 1 := by
  dsimp only [fastCheck] at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hlen, hnodup⟩, hacc_l⟩, hanti_l⟩, havoid_l⟩
  let comps : List Comp := mins.pmap (fun l hl ↦ ⟨l, hne l hl⟩) fun _ h ↦ h
  have hcomps_nodup : comps.Nodup :=
    hnodup.pmap fun a _ b _ h ↦ congrArg PosComposition.blocks h
  let K : Finset Comp := comps.toFinset
  have hmem_K : ∀ w : Comp, w ∈ K ↔ w.blocks ∈ mins := fun w ↦ by
    simp only [K, List.mem_toFinset, comps, List.mem_pmap]
    exact ⟨fun ⟨l, hl, hlw⟩ ↦ hlw ▸ hl,
      fun hw ↦ ⟨w.blocks, hw, PosComposition.ext rfl⟩⟩
  have hK_eq : K = minProlific u := by
    refine eq_minProlific_of_finset_antichain_avoiding hu₁ K (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ hne₁₂ hle ↦ ?_) (fun z hz ↦ ?_)
    · rw [← fastAccepts_eq hu₁ hcrit]
      exact hacc_l w.blocks ((hmem_K w).mp hw)
    · have h := hanti_l w₁.blocks ((hmem_K w₁).mp hw₁) w₂.blocks ((hmem_K w₂).mp hw₂)
      rcases h with heq | hndom
      · exact hne₁₂ (PosComposition.ext heq)
      · rw [compLe_def, PosComposition.le_iff] at hle
        exact Bool.false_ne_true (hndom.symm.trans ((fastDomSub_eq_true_iff _ _).mpr hle))
    · have hz_path := mem_minAutomatonPaths_of_mem_minAutomatonWords hz
      rw [← PosComposition.length_def] at havoid_l
      obtain ⟨w, hw_mem, hdom⟩ :=
        fastPathsAvoid_spec hu₁ hcrit mins (2 * u.length + 1) (automatonInit u) [] havoid_l
          z.blocks hz_path
      refine ⟨⟨w, hne w hw_mem⟩, (hmem_K _).mpr hw_mem, ?_⟩
      rw [compLe_def, PosComposition.le_iff]
      simpa using hdom
  rw [← hK_eq, List.toFinset_card_of_nodup hcomps_nodup]
  simp [comps, hlen]

end FastBasisVerifier

/-! ### 2. The Family `M_k` (`0 ≤ k ≤ 8`) and Albert–Tannock Conjecture
(`minimalprolific.tex:260-274`) -/
section FamilyMAndConjecture

/-- The parametric composition family `M_k = 122 1^k 221` (`minimalprolific.tex:265`). -/
@[expose] def familyM (k : ℕ) : Comp :=
  ⟨[1, 2, 2] ++ List.replicate k 1 ++ [2, 2, 1],
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil 2 _)⟩

@[simp, grind =] theorem blocks_familyM (k : ℕ) :
    (familyM k).blocks = [1, 2, 2] ++ List.replicate k 1 ++ [2, 2, 1] := rfl

@[simp, grind =] theorem first_familyM (k : ℕ) : (familyM k).first = 1 := rfl

private lemma mem_criticalEndpoints_familyM (k : ℕ) (y : ℕ+) :
    y ∈ ([1, 2] : List ℕ+) ↔ y ∈ criticalEndpoints (familyM k) := by
  rw [criticalEndpoints_def, blocks_familyM]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, List.mem_toFinset,
    List.mem_append, List.mem_replicate]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  · rintro (rfl | ((h | ⟨_, rfl⟩) | h))
    · exact Or.inl rfl
    · rcases h with rfl | rfl | rfl <;> tauto
    · exact Or.inl rfl
    · rcases h with rfl | rfl | rfl <;> tauto

private def familyMMins (k : ℕ) : List (List ℕ+) :=
  ([1, 2, 2, 2] ++ List.replicate (k - 1) 1 ++ [2, 2, 2, 1]) ::
  (List.range k).map fun j ↦
    let i := j + 1
    if i == k then
      [1, 2, 2] ++ List.replicate k 1 ++ [2] ++ List.replicate k 1 ++ [2, 2, 1]
    else
      [1, 2, 2] ++ List.replicate i 1 ++ [2] ++ List.replicate (k - 1 - i) 1 ++ [2] ++
        List.replicate i 1 ++ [2, 2, 1]

private lemma familyMMins_ne_nil (k : ℕ) : ∀ w ∈ familyMMins k, w ≠ [] := by
  intro w hw
  dsimp only [familyMMins] at hw
  rcases List.mem_cons.mp hw with rfl | hw'
  · simp
  · rcases List.mem_map.mp hw' with ⟨j, _, rfl⟩
    split_ifs <;> simp

/-- Multiplicity `k + 1 = 1` for `M_0 = 122221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_zero : (minProlific (familyM 0)).card = 1 := by
  have heq : familyM 0 = allGtOneComp 4 ![2, 2, 2, 2] := by decide
  rw [heq, minProlific_allGtOneComp 4 (by decide) ![2, 2, 2, 2] fun i ↦ by fin_cases i <;> decide,
    Finset.card_singleton]

/-- Multiplicity `k + 1 = 2` for `M_1 = 1221221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_one : (minProlific (familyM 1)).card = 2 := by
  rw [minProlific_eq_filter_minAutomatonWords (first_familyM 1)]; decide

/-- Multiplicity `k + 1 = 3` for `M_2 = 12211221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_two : (minProlific (familyM 2)).card = 3 := by
  rw [minProlific_eq_filter_minAutomatonWords (first_familyM 2)]; decide

/-- Multiplicity `k + 1 = 4` for `M_3 = 122111221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_three : (minProlific (familyM 3)).card = 4 :=
  card_minProlific_of_fastCheck (first_familyM 3) (mem_criticalEndpoints_familyM 3)
    (familyMMins 3) (familyMMins_ne_nil 3) 3 (by decide)

/-- Multiplicity `k + 1 = 5` for `M_4 = 1221111221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_four : (minProlific (familyM 4)).card = 5 :=
  card_minProlific_of_fastCheck (first_familyM 4) (mem_criticalEndpoints_familyM 4)
    (familyMMins 4) (familyMMins_ne_nil 4) 4 (by decide)

/-- Multiplicity `k + 1 = 6` for `M_5 = 12211111221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_five : (minProlific (familyM 5)).card = 6 :=
  card_minProlific_of_fastCheck (first_familyM 5) (mem_criticalEndpoints_familyM 5)
    (familyMMins 5) (familyMMins_ne_nil 5) 5 (by decide)

/-- Multiplicity `k + 1 = 7` for `M_6 = 122111111221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_six : (minProlific (familyM 6)).card = 7 :=
  card_minProlific_of_fastCheck (first_familyM 6) (mem_criticalEndpoints_familyM 6)
    (familyMMins 6) (familyMMins_ne_nil 6) 6 (by decide)

/-- Multiplicity `k + 1 = 8` for `M_7 = 1221111111221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_seven : (minProlific (familyM 7)).card = 8 :=
  card_minProlific_of_fastCheck (first_familyM 7) (mem_criticalEndpoints_familyM 7)
    (familyMMins 7) (familyMMins_ne_nil 7) 7 (by decide)

/-- Multiplicity `k + 1 = 9` for `M_8 = 12211111111221` (`minimalprolific.tex:269`). -/
theorem card_minProlific_familyM_eight : (minProlific (familyM 8)).card = 9 :=
  card_minProlific_of_fastCheck (first_familyM 8) (mem_criticalEndpoints_familyM 8)
    (familyMMins 8) (familyMMins_ne_nil 8) 8 (by decide)

/-- **Albert–Tannock Conjecture** (`minimalprolific.tex:271-273`): bridge to
`Combinatorics.AlbertTannockProlificConjecture`. -/
theorem albertTannockProlificConjecture_iff :
    AlbertTannockProlificConjecture ↔ ∀ r : ℕ, ∃ u : Comp, (minProlific u).card = r :=
  Combinatorics.albertTannockProlificConjecture_iff

/-- Realization of all multiplicities `0 ≤ r ≤ 9` under standard Lean axioms. -/
theorem exists_card_minProlific_eq_le_nine :
    ∀ r : ℕ, r ≤ 9 → ∃ u : Comp, (minProlific u).card = r := fun r hr ↦ by
  match r with
  | 0 => exact ⟨PosComposition.singleton 2, by
      rw [minProlific_def, PosComposition.minimalProlificFinset_singleton_two, Finset.card_empty]⟩
  | 1 => exact ⟨familyM 0, card_minProlific_familyM_zero⟩
  | 2 => exact ⟨familyM 1, card_minProlific_familyM_one⟩
  | 3 => exact ⟨familyM 2, card_minProlific_familyM_two⟩
  | 4 => exact ⟨familyM 3, card_minProlific_familyM_three⟩
  | 5 => exact ⟨familyM 4, card_minProlific_familyM_four⟩
  | 6 => exact ⟨familyM 5, card_minProlific_familyM_five⟩
  | 7 => exact ⟨familyM 6, card_minProlific_familyM_six⟩
  | 8 => exact ⟨familyM 7, card_minProlific_familyM_seven⟩
  | 9 => exact ⟨familyM 8, card_minProlific_familyM_eight⟩
  | _ + 10 => omega

end FamilyMAndConjecture

end Papers.arxiv_1904_05533
