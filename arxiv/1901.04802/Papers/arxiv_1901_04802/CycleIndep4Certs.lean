module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chula J. Jayawardene, "Star-critical Ramsey
   numbers for cycles versus the complete graph on 5 vertices", arXiv:1901.04802,
   https://arxiv.org/abs/1901.04802v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Finite Neighborhood Certificate Engine for Cycle–Complement I₄-Avoidance

Standalone `Init`-only finite-certificate verification engine and verified configuration lemmas
for `k ∈ {5, 6, 7, 8}` supporting Lemmas 7 and 8 of `arXiv:1901.04802`.
-/

namespace Papers.arxiv_1901_04802

public section

/--
Certificate refuting a 4-tuple of cycle neighborhoods outside `C_{m+3}` in a
`(C_{m+4}, I_5)`-free graph, either directly by an `(m + 4)`-cycle or by splitting on a
non-adjacent triangle `{u, v, w}` missed by two vertices `r₁, r₂`.
-/
inductive CertWitness where
  | cyc (c : List Nat)
  | split (u v w r₁ r₂ : Nat) (c₁ c₂ c₃ : List Nat)

/-- Lexicographic key on `List (Fin k)` ordering shorter lists first and tie-breaking by base-`k`
digit value. -/
def nbrKey (k : Nat) (l : List (Fin k)) : Nat :=
  l.length * (k * k) + l.foldl (fun acc x ↦ acc * k + x.val) 0

/-- Canonical list of candidate neighborhood lists of size `≤ 2` in `Fin (m + 3)` without
consecutive cycle neighbors. -/
def validNbrLists (m : Nat) : List (List (Fin (m + 3))) :=
  let k := m + 3
  let singles := (List.finRange k).map fun i ↦ [i]
  let pairs := (List.finRange k).flatMap fun i ↦
    (List.finRange k).filterMap fun j ↦
      if decide (i < j) && j != i + 1 && i != j + 1 then some [i, j] else none
  [] :: (singles ++ pairs)

/-- The empty neighborhood list lies in `validNbrLists m`. -/
theorem mem_validNbrLists_nil (m : Nat) :
    ([] : List (Fin (m + 3))) ∈ validNbrLists m :=
  List.mem_cons_self

/-- Every singleton neighborhood list `[a]` lies in `validNbrLists m`. -/
theorem mem_validNbrLists_singleton (m : Nat) (a : Fin (m + 3)) :
    [a] ∈ validNbrLists m :=
  List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))

/-- Every non-consecutive ordered pair `[a, b]` lies in `validNbrLists m`. -/
theorem mem_validNbrLists_pair {m : Nat} {a b : Fin (m + 3)} (hab : a < b)
    (hb1 : b ≠ a + 1) (ha1 : a ≠ b + 1) :
    [a, b] ∈ validNbrLists m := by
  refine List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩))
  refine List.mem_filterMap.mpr ⟨b, List.mem_finRange b, ?_⟩
  simp [hab, hb1, ha1]

/-- Normalized candidate neighborhood lists for the first vertex `y 0` in `Fin (m + 3)`,
containing `[0, d]` for `2 ≤ d ≤ (m + 3) / 2`. -/
def m0Lists (m : Nat) : List (List (Fin (m + 3))) :=
  ((List.range ((m + 3) / 2 + 1)).drop 2).filterMap fun d ↦
    if hd : d < m + 3 then some [0, ⟨d, hd⟩] else none

/-- Any `[0, ⟨d, hdlt⟩]` with `2 ≤ d ≤ (m + 3) / 2` lies in `m0Lists m`. -/
theorem mem_m0Lists_of_bounds {m d : Nat} (hd2 : 2 ≤ d) (hdle : d ≤ (m + 3) / 2)
    (hdlt : d < m + 3) :
    ([0, ⟨d, hdlt⟩] : List (Fin (m + 3))) ∈ m0Lists m := by
  refine List.mem_filterMap.mpr ⟨d, ?_, by simp [hdlt]⟩
  rw [List.mem_iff_getElem]
  exact ⟨d - 2, by simp; omega, by simp; omega⟩

/-- Boolean check encoding Lemma 5(c): for distinct vertices `u, v ∈ la`, neither `(u + 1, v + 2)`
nor `(u - 1, v - 2)` both lie in `lb`. -/
def pairOkBool (m : Nat) (la lb : List (Fin (m + 3))) : Bool :=
  la.all fun u ↦ la.all fun v ↦
    u == v || (!(decide ((u + 1) ∈ lb) && decide ((v + 2) ∈ lb)) &&
      !(decide ((u - 1) ∈ lb) && decide ((v - 2) ∈ lb)))

/-- Semantic characterization of `pairOkBool m la lb = true`. -/
theorem pairOkBool_eq_true_iff {m : Nat} {la lb : List (Fin (m + 3))} :
    pairOkBool m la lb = true ↔
      ∀ u ∈ la, ∀ v ∈ la, u ≠ v →
        ¬ (u + 1 ∈ lb ∧ v + 2 ∈ lb) ∧ ¬ (u - 1 ∈ lb ∧ v - 2 ∈ lb) := by
  unfold pairOkBool
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h u hu v hv huv
    rcases h u hu v hv with rfl | ⟨h1, h2⟩
    · exact False.elim (huv rfl)
    · exact ⟨fun ⟨ha, hb⟩ ↦ by simp [ha, hb] at h1, fun ⟨ha, hb⟩ ↦ by simp [ha, hb] at h2⟩
  · intro h u hu v hv
    by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases h1 : u + 1 ∈ lb <;> by_cases h2 : v + 2 ∈ lb
        · exact False.elim ((h u hu v hv huv).1 ⟨h1, h2⟩)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · by_cases h1 : u - 1 ∈ lb <;> by_cases h2 : v - 2 ∈ lb
        · exact False.elim ((h u hu v hv huv).2 ⟨h1, h2⟩)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]

/-- Boolean check that every vertex of `C_{m+3}` is adjacent to at least one of the four outside
vertices represented by `ls`. -/
def coversAllBool (m : Nat) (ls : Fin 4 → List (Fin (m + 3))) : Bool :=
  (List.finRange (m + 3)).all fun i ↦ (List.finRange 4).any fun r ↦ decide (i ∈ ls r)

/-- Semantic characterization of `coversAllBool m ls = true`. -/
theorem coversAllBool_eq_true_iff {m : Nat} {ls : Fin 4 → List (Fin (m + 3))} :
    coversAllBool m ls = true ↔ ∀ i : Fin (m + 3), ∃ r : Fin 4, i ∈ ls r := by
  unfold coversAllBool
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h i
    rcases h i (List.mem_finRange i) with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  · intro h i _
    rcases h i with ⟨r, hr⟩
    exact ⟨r, List.mem_finRange r, hr⟩

/-- Boolean check that `u` and `v` are missed by all three outside vertices `r₁, r₂, r₃`. -/
def missedTripleBool {k : Nat} (ls : Fin 4 → List (Fin k)) (u v : Fin k)
    (r₁ r₂ r₃ : Fin 4) : Bool :=
  !decide (u ∈ ls r₁) && !decide (v ∈ ls r₁) &&
  !decide (u ∈ ls r₂) && !decide (v ∈ ls r₂) &&
  !decide (u ∈ ls r₃) && !decide (v ∈ ls r₃)

/-- Elimination principle extracting the six non-membership facts from `missedTripleBool`. -/
theorem missedTripleBool_eq_true_elim {k : Nat} {ls : Fin 4 → List (Fin k)} {u v : Fin k}
    {r₁ r₂ r₃ : Fin 4} (h : missedTripleBool ls u v r₁ r₂ r₃ = true) :
    u ∉ ls r₁ ∧ v ∉ ls r₁ ∧ u ∉ ls r₂ ∧ v ∉ ls r₂ ∧ u ∉ ls r₃ ∧ v ∉ ls r₃ := by
  unfold missedTripleBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Boolean check that some triple among `{0, 1, 2, 3}` misses both `u` and `v`, forcing the
chord `u v` in any `I_5`-free graph. -/
def forcedChordBool {k : Nat} (ls : Fin 4 → List (Fin k)) (u v : Fin k) : Bool :=
  missedTripleBool ls u v 0 1 2 || missedTripleBool ls u v 0 1 3 ||
  missedTripleBool ls u v 0 2 3 || missedTripleBool ls u v 1 2 3

/-- Elimination principle extracting a pairwise-distinct triple `{r₁, r₂, r₃}` missing `u, v`
from `forcedChordBool ls u v = true`. -/
theorem forcedChordBool_eq_true_elim {k : Nat} {ls : Fin 4 → List (Fin k)} {u v : Fin k}
    (h : forcedChordBool ls u v = true) :
    ∃ r₁ r₂ r₃ : Fin 4, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      missedTripleBool ls u v r₁ r₂ r₃ = true := by
  unfold forcedChordBool at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h1⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, h2⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, h3⟩
  · exact ⟨1, 2, 3, by decide, by decide, by decide, h4⟩

/-- Boolean adjacency predicate on the `(m + 7)`-vertex union of `C_{m+3}` and `{y₀, y₁, y₂, y₃}`
combining cycle edges, forced chords, an optional split edge `extra`, and cross edges from `ls`. -/
def baseAdjBool (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (extra : Option (Fin (m + 3) × Fin (m + 3))) (a b : Fin (m + 7)) : Bool :=
  if ha : a.val < m + 3 then
    let u : Fin (m + 3) := ⟨a.val, ha⟩
    if hb : b.val < m + 3 then
      let v : Fin (m + 3) := ⟨b.val, hb⟩
      u != v && (v == u + 1 || u == v + 1 || forcedChordBool ls u v ||
        match extra with
        | some (p, q) => (u == p && v == q) || (u == q && v == p)
        | none => false)
    else
      decide (u ∈ ls ⟨b.val - (m + 3), by omega⟩)
  else if hb : b.val < m + 3 then
    decide (⟨b.val, hb⟩ ∈ ls ⟨a.val - (m + 3), by omega⟩)
  else
    false

/-- Elimination for `baseAdjBool m ls extra a b = true` when both `a` and `b` lie on the cycle. -/
theorem baseAdjBool_eq_true_of_lt_lt {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {extra : Option (Fin (m + 3) × Fin (m + 3))} {a b : Fin (m + 7)}
    (ha : a.val < m + 3) (hb : b.val < m + 3) (h : baseAdjBool m ls extra a b = true) :
    let u : Fin (m + 3) := ⟨a.val, ha⟩
    let v : Fin (m + 3) := ⟨b.val, hb⟩
    u ≠ v ∧ (v = u + 1 ∨ u = v + 1 ∨ forcedChordBool ls u v = true ∨
      ∃ p q, extra = some (p, q) ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p))) := by
  simp only [baseAdjBool, ha, hb, ↓reduceDIte, Bool.and_eq_true, bne_iff_ne,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨hne, ((hv1 | hu1) | hfc) | hex⟩
  · exact ⟨hne, Or.inl hv1⟩
  · exact ⟨hne, Or.inr (Or.inl hu1)⟩
  · exact ⟨hne, Or.inr (Or.inr (Or.inl hfc))⟩
  · refine ⟨hne, Or.inr (Or.inr (Or.inr ?_))⟩
    cases extra with
    | none => simp at hex
    | some pq =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
      exact ⟨pq.1, pq.2, rfl, hex⟩

/-- Elimination for `baseAdjBool m ls extra a b = true` when `a` lies on the cycle and `b` is
outside. -/
theorem baseAdjBool_eq_true_of_lt_ge {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {extra : Option (Fin (m + 3) × Fin (m + 3))} {a b : Fin (m + 7)}
    (ha : a.val < m + 3) (hb : m + 3 ≤ b.val) (h : baseAdjBool m ls extra a b = true) :
    (⟨a.val, ha⟩ : Fin (m + 3)) ∈ ls ⟨b.val - (m + 3), by omega⟩ := by
  have hnb : ¬ b.val < m + 3 := by omega
  simp only [baseAdjBool, ha, hnb, ↓reduceDIte] at h
  exact of_decide_eq_true h

/-- Elimination for `baseAdjBool m ls extra a b = true` when `a` is outside and `b` lies on the
cycle. -/
theorem baseAdjBool_eq_true_of_ge_lt {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {extra : Option (Fin (m + 3) × Fin (m + 3))} {a b : Fin (m + 7)}
    (ha : m + 3 ≤ a.val) (hb : b.val < m + 3) (h : baseAdjBool m ls extra a b = true) :
    (⟨b.val, hb⟩ : Fin (m + 3)) ∈ ls ⟨a.val - (m + 3), by omega⟩ := by
  have hna : ¬ a.val < m + 3 := by omega
  simp only [baseAdjBool, hna, hb, ↓reduceDIte] at h
  exact of_decide_eq_true h

/-- `baseAdjBool` evaluates to `false` whenever both endpoints lie outside the cycle. -/
theorem baseAdjBool_eq_false_of_ge_ge {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {extra : Option (Fin (m + 3) × Fin (m + 3))} {a b : Fin (m + 7)}
    (ha : m + 3 ≤ a.val) (hb : m + 3 ≤ b.val) :
    baseAdjBool m ls extra a b = false := by
  have hna : ¬ a.val < m + 3 := by omega
  have hnb : ¬ b.val < m + 3 := by omega
  simp only [baseAdjBool, hna, hnb, ↓reduceDIte]

/-- Unified three-case elimination principle for `baseAdjBool m ls extra a b = true`. -/
theorem baseAdjBool_eq_true_elim {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {extra : Option (Fin (m + 3) × Fin (m + 3))} {a b : Fin (m + 7)}
    (h : baseAdjBool m ls extra a b = true) :
    (∃ (ha : a.val < m + 3) (hb : b.val < m + 3),
      let u : Fin (m + 3) := ⟨a.val, ha⟩
      let v : Fin (m + 3) := ⟨b.val, hb⟩
      u ≠ v ∧ (v = u + 1 ∨ u = v + 1 ∨ forcedChordBool ls u v = true ∨
        ∃ p q, extra = some (p, q) ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))) ∨
    (∃ (ha : a.val < m + 3) (hb : m + 3 ≤ b.val),
      (⟨a.val, ha⟩ : Fin (m + 3)) ∈ ls ⟨b.val - (m + 3), by omega⟩) ∨
    (∃ (ha : m + 3 ≤ a.val) (hb : b.val < m + 3),
      (⟨b.val, hb⟩ : Fin (m + 3)) ∈ ls ⟨a.val - (m + 3), by omega⟩) := by
  by_cases ha : a.val < m + 3
  · by_cases hb : b.val < m + 3
    · exact Or.inl ⟨ha, hb, baseAdjBool_eq_true_of_lt_lt ha hb h⟩
    · have hb' : m + 3 ≤ b.val := by omega
      exact Or.inr (Or.inl ⟨ha, hb', baseAdjBool_eq_true_of_lt_ge ha hb' h⟩)
  · have ha' : m + 3 ≤ a.val := by omega
    by_cases hb : b.val < m + 3
    · exact Or.inr (Or.inr ⟨ha', hb, baseAdjBool_eq_true_of_ge_lt ha' hb h⟩)
    · have hf := baseAdjBool_eq_false_of_ge_ge (ls := ls) (extra := extra) (a := a) (b := b)
        ha' (by omega)
      rw [hf] at h
      cases h

/-- Boolean check that `cyc` encodes a nodup `(m + 4)`-cycle in the adjacency graph defined by
`baseAdjBool m ls extra`. -/
def isCycleWitnessBool (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (extra : Option (Fin (m + 3) × Fin (m + 3))) (cyc : List Nat) : Bool :=
  let c : List (Fin (m + 7)) := cyc.filterMap fun x ↦ if hx : x < m + 7 then some ⟨x, hx⟩ else none
  c.length == m + 4 && decide c.Nodup &&
    (List.finRange (m + 4)).all fun i ↦
      match c[i.val]?, c[(i.val + 1) % (m + 4)]? with
      | some a, some b => baseAdjBool m ls extra a b
      | _, _ => false

/-- Elimination principle extracting an injective cycle map `Fin (m + 4) → Fin (m + 7)` preserving
`baseAdjBool` from `isCycleWitnessBool m ls extra cyc = true`. -/
theorem isCycleWitnessBool_eq_true_elim {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {extra : Option (Fin (m + 3) × Fin (m + 3))} {cyc : List Nat}
    (h : isCycleWitnessBool m ls extra cyc = true) :
    ∃ c : Fin (m + 4) → Fin (m + 7), Function.Injective c ∧
      ∀ i : Fin (m + 4), baseAdjBool m ls extra (c i) (c (i + 1)) = true := by
  unfold isCycleWitnessBool at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hlen, hnd⟩, hall⟩
  let cl : List (Fin (m + 7)) :=
    cyc.filterMap fun x ↦ if hx : x < m + 7 then some ⟨x, hx⟩ else none
  change cl.length = m + 4 at hlen
  change cl.Nodup at hnd
  let c : Fin (m + 4) → Fin (m + 7) := fun i ↦ cl[i.val]'(by omega)
  refine ⟨c, ?_, ?_⟩
  · intro i j hij
    have hpw : ∀ p q, (hp : p < cl.length) → (hq : q < cl.length) → p < q → cl[p] ≠ cl[q] :=
      List.pairwise_iff_getElem.mp hnd
    by_cases hlt : i.val < j.val
    · exact False.elim (hpw i.val j.val (by omega) (by omega) hlt hij)
    · by_cases hgt : j.val < i.val
      · exact False.elim (hpw j.val i.val (by omega) (by omega) hgt hij.symm)
      · exact Fin.ext (by omega)
  · intro i
    have hi := hall i (List.mem_finRange i)
    have h1 : cl[i.val]? = some (cl[i.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hmod : (i.val + 1) % (m + 4) < cl.length := by
      rw [hlen]
      exact Nat.mod_lt _ (by omega)
    have h2 : cl[(i.val + 1) % (m + 4)]? = some (cl[(i.val + 1) % (m + 4)]'hmod) :=
      List.getElem?_eq_getElem hmod
    change (match cl[i.val]?, cl[(i.val + 1) % (m + 4)]? with
      | some a, some b => baseAdjBool m ls extra a b
      | _, _ => false) = true at hi
    rw [h1, h2] at hi
    have hidx : (i + 1).val = (i.val + 1) % (m + 4) := by
      rw [Fin.val_add]
      have hone : (1 : Fin (m + 4)).val = 1 := by
        change (Fin.ofNat (m + 4) 1).val = 1
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hone]
    change baseAdjBool m ls extra (cl[i.val]'(by omega)) (cl[(i + 1).val]'(by omega)) = true
    simp only [hidx]
    exact hi

/-- Boolean check that a `CertWitness` refutes a neighborhood configuration `ls`. -/
def certRefutesBool (m : Nat) (ls : Fin 4 → List (Fin (m + 3))) : CertWitness → Bool
  | .cyc c => isCycleWitnessBool m ls none c
  | .split u v w r₁ r₂ c₁ c₂ c₃ =>
    if h : u < m + 3 ∧ v < m + 3 ∧ w < m + 3 ∧ r₁ < 4 ∧ r₂ < 4 then
      let uf : Fin (m + 3) := ⟨u, h.1⟩
      let vf : Fin (m + 3) := ⟨v, h.2.1⟩
      let wf : Fin (m + 3) := ⟨w, h.2.2.1⟩
      let a : Fin 4 := ⟨r₁, h.2.2.2.1⟩
      let b : Fin 4 := ⟨r₂, h.2.2.2.2⟩
      uf != vf && uf != wf && vf != wf && a != b &&
      !decide (uf ∈ ls a) && !decide (vf ∈ ls a) && !decide (wf ∈ ls a) &&
      !decide (uf ∈ ls b) && !decide (vf ∈ ls b) && !decide (wf ∈ ls b) &&
      isCycleWitnessBool m ls (some (uf, vf)) c₁ &&
      isCycleWitnessBool m ls (some (uf, wf)) c₂ &&
      isCycleWitnessBool m ls (some (vf, wf)) c₃
    else false

/-- Elimination principle unpacking either a direct cycle certificate or a split-triangle witness
from `certRefutesBool m ls cert = true`. -/
theorem certRefutesBool_eq_true_elim {m : Nat} {ls : Fin 4 → List (Fin (m + 3))}
    {cert : CertWitness} (h : certRefutesBool m ls cert = true) :
    (∃ c, isCycleWitnessBool m ls none c = true) ∨
    (∃ (u v w : Fin (m + 3)) (a b : Fin 4) (c₁ c₂ c₃ : List Nat),
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ a ≠ b ∧
      u ∉ ls a ∧ v ∉ ls a ∧ w ∉ ls a ∧
      u ∉ ls b ∧ v ∉ ls b ∧ w ∉ ls b ∧
      isCycleWitnessBool m ls (some (u, v)) c₁ = true ∧
      isCycleWitnessBool m ls (some (u, w)) c₂ = true ∧
      isCycleWitnessBool m ls (some (v, w)) c₃ = true) := by
  cases cert with
  | cyc c =>
    exact Or.inl ⟨c, h⟩
  | split u v w r₁ r₂ c₁ c₂ c₃ =>
    unfold certRefutesBool at h
    by_cases hbd : u < m + 3 ∧ v < m + 3 ∧ w < m + 3 ∧ r₁ < 4 ∧ r₂ < 4
    · simp [hbd] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨huv, huw⟩, hvw⟩, hab⟩, nau⟩, nav⟩, naw⟩, nbu⟩, nbv⟩, nbw⟩,
        hc1⟩, hc2⟩, hc3⟩
      exact Or.inr ⟨⟨u, hbd.1⟩, ⟨v, hbd.2.1⟩, ⟨w, hbd.2.2.1⟩, ⟨r₁, hbd.2.2.2.1⟩, ⟨r₂, hbd.2.2.2.2⟩,
        c₁, c₂, c₃, fun e ↦ huv (congrArg Fin.val e), fun e ↦ huw (congrArg Fin.val e),
        fun e ↦ hvw (congrArg Fin.val e), fun e ↦ hab (congrArg Fin.val e),
        nau, nav, naw, nbu, nbv, nbw, hc1, hc2, hc3⟩
    · simp [hbd] at h

universe u

/-- Constructs a `Fin 4`-indexed tuple from four elements. -/
def tuple4 {α : Type u} (l₀ l₁ l₂ l₃ : α) : Fin 4 → α
  | 0 => l₀
  | 1 => l₁
  | 2 => l₂
  | 3 => l₃

/-- Evaluation of `tuple4` at index `0`. -/
@[simp] theorem tuple4_zero {α : Type u} (l₀ l₁ l₂ l₃ : α) :
    tuple4 l₀ l₁ l₂ l₃ 0 = l₀ := by unfold tuple4; rfl

/-- Evaluation of `tuple4` at index `1`. -/
@[simp] theorem tuple4_one {α : Type u} (l₀ l₁ l₂ l₃ : α) :
    tuple4 l₀ l₁ l₂ l₃ 1 = l₁ := by unfold tuple4; rfl

/-- Evaluation of `tuple4` at index `2`. -/
@[simp] theorem tuple4_two {α : Type u} (l₀ l₁ l₂ l₃ : α) :
    tuple4 l₀ l₁ l₂ l₃ 2 = l₂ := by unfold tuple4; rfl

/-- Evaluation of `tuple4` at index `3`. -/
@[simp] theorem tuple4_three {α : Type u} (l₀ l₁ l₂ l₃ : α) :
    tuple4 l₀ l₁ l₂ l₃ 3 = l₃ := by unfold tuple4; rfl

/-- Exhaustive verifier checking that every normalized `4`-tuple of valid neighborhood lists in
`C_{m+3}` satisfying pairwise Lemma 5(c) compatibility and full coverage is either refuted by a
certificate in `certs` or listed in `survivors`. -/
def verifyAllConfigsBool (m : Nat) (certs : List CertWitness)
    (survivors : List (List (Fin (m + 3)) × List (Fin (m + 3)) ×
      List (Fin (m + 3)) × List (Fin (m + 3)))) : Bool :=
  (m0Lists m).all fun l₀ ↦
    (validNbrLists m).all fun l₁ ↦
      !(pairOkBool m l₀ l₁ && pairOkBool m l₁ l₀) ||
      (validNbrLists m).all fun l₂ ↦
        !(decide (nbrKey (m + 3) l₁ ≤ nbrKey (m + 3) l₂) &&
          pairOkBool m l₀ l₂ && pairOkBool m l₂ l₀ &&
          pairOkBool m l₁ l₂ && pairOkBool m l₂ l₁) ||
        (validNbrLists m).all fun l₃ ↦
          !(decide (nbrKey (m + 3) l₂ ≤ nbrKey (m + 3) l₃) &&
            coversAllBool m (tuple4 l₀ l₁ l₂ l₃) &&
            pairOkBool m l₀ l₃ && pairOkBool m l₃ l₀ &&
            pairOkBool m l₁ l₃ && pairOkBool m l₃ l₁ &&
            pairOkBool m l₂ l₃ && pairOkBool m l₃ l₂) ||
          (certs.any (certRefutesBool m (tuple4 l₀ l₁ l₂ l₃)) ||
            survivors.any fun s ↦ s == (l₀, l₁, l₂, l₃))

/-- Elimination principle extracting either a refuting certificate in `certs` or survivor
membership from a passing `verifyAllConfigsBool` check and normalized neighborhood hypotheses. -/
theorem verifyAllConfigsBool_elim {m : Nat} {certs : List CertWitness}
    {survivors : List (List (Fin (m + 3)) × List (Fin (m + 3)) ×
      List (Fin (m + 3)) × List (Fin (m + 3)))}
    (hver : verifyAllConfigsBool m certs survivors = true)
    {l₀ l₁ l₂ l₃ : List (Fin (m + 3))}
    (hm0 : l₀ ∈ m0Lists m)
    (hl1 : l₁ ∈ validNbrLists m) (hl2 : l₂ ∈ validNbrLists m) (hl3 : l₃ ∈ validNbrLists m)
    (hk12 : nbrKey (m + 3) l₁ ≤ nbrKey (m + 3) l₂)
    (hk23 : nbrKey (m + 3) l₂ ≤ nbrKey (m + 3) l₃)
    (hcov : coversAllBool m (tuple4 l₀ l₁ l₂ l₃) = true)
    (hp : ∀ a b : Fin 4, a ≠ b →
      pairOkBool m (tuple4 l₀ l₁ l₂ l₃ a) (tuple4 l₀ l₁ l₂ l₃ b) = true) :
    (∃ cert ∈ certs, certRefutesBool m (tuple4 l₀ l₁ l₂ l₃) cert = true) ∨
      (l₀, l₁, l₂, l₃) ∈ survivors := by
  unfold verifyAllConfigsBool at hver
  have hstep0 := List.all_eq_true.mp hver l₀ hm0
  have hstep1 := List.all_eq_true.mp hstep0 l₁ hl1
  have hp01 : pairOkBool m l₀ l₁ = true := hp 0 1 (by decide)
  have hp10 : pairOkBool m l₁ l₀ = true := hp 1 0 (by decide)
  have hg1 : (pairOkBool m l₀ l₁ && pairOkBool m l₁ l₀) = true := by simp [hp01, hp10]
  rw [hg1, Bool.not_true, Bool.false_or] at hstep1
  have hstep2 := List.all_eq_true.mp hstep1 l₂ hl2
  have hp02 : pairOkBool m l₀ l₂ = true := hp 0 2 (by decide)
  have hp20 : pairOkBool m l₂ l₀ = true := hp 2 0 (by decide)
  have hp12 : pairOkBool m l₁ l₂ = true := hp 1 2 (by decide)
  have hp21 : pairOkBool m l₂ l₁ = true := hp 2 1 (by decide)
  have hg2 : (decide (nbrKey (m + 3) l₁ ≤ nbrKey (m + 3) l₂) &&
      pairOkBool m l₀ l₂ && pairOkBool m l₂ l₀ &&
      pairOkBool m l₁ l₂ && pairOkBool m l₂ l₁) = true := by
    simp [hk12, hp02, hp20, hp12, hp21]
  rw [hg2, Bool.not_true, Bool.false_or] at hstep2
  have hstep3 := List.all_eq_true.mp hstep2 l₃ hl3
  have hp03 : pairOkBool m l₀ l₃ = true := hp 0 3 (by decide)
  have hp30 : pairOkBool m l₃ l₀ = true := hp 3 0 (by decide)
  have hp13 : pairOkBool m l₁ l₃ = true := hp 1 3 (by decide)
  have hp31 : pairOkBool m l₃ l₁ = true := hp 3 1 (by decide)
  have hp23 : pairOkBool m l₂ l₃ = true := hp 2 3 (by decide)
  have hp32 : pairOkBool m l₃ l₂ = true := hp 3 2 (by decide)
  have hg3 : (decide (nbrKey (m + 3) l₂ ≤ nbrKey (m + 3) l₃) &&
      coversAllBool m (tuple4 l₀ l₁ l₂ l₃) &&
      pairOkBool m l₀ l₃ && pairOkBool m l₃ l₀ &&
      pairOkBool m l₁ l₃ && pairOkBool m l₃ l₁ &&
      pairOkBool m l₂ l₃ && pairOkBool m l₃ l₂) = true := by
    simp [hk23, hcov, hp03, hp30, hp13, hp31, hp23, hp32]
  rw [hg3, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hstep3
  rcases hstep3 with hcert | hsurv
  · rcases List.any_eq_true.mp hcert with ⟨cert, hmem, hrc⟩
    exact Or.inl ⟨cert, hmem, hrc⟩
  · rcases List.any_eq_true.mp hsurv with ⟨s, hs, hbeq⟩
    rw [beq_iff_eq] at hbeq
    exact Or.inr (hbeq ▸ hs)

private theorem elem_eq_true_iff_mem {α : Type u} [BEq α] [LawfulBEq α] (x : α) (l : List α) :
    l.elem x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [List.elem]
  | cons a as ih =>
    cases hxa : (x == a)
    · have hne : x ≠ a := fun h ↦ by rw [h, beq_self_eq_true] at hxa; cases hxa
      simp only [List.elem, hxa, ih, List.mem_cons]
      exact ⟨Or.inr, fun h ↦ h.resolve_left hne⟩
    · have heq : x = a := beq_iff_eq.mp hxa
      simp only [List.elem, hxa, List.mem_cons]
      exact ⟨fun _ ↦ Or.inl heq, fun _ ↦ trivial⟩

private theorem decide_mem_eq_elem {α : Type u} [BEq α] [LawfulBEq α]
    (x : α) (l : List α) [Decidable (x ∈ l)] :
    decide (x ∈ l) = l.elem x :=
  Bool.eq_iff_iff.mpr (Iff.trans (Eq.to_iff decide_eq_true_eq) (elem_eq_true_iff_mem x l).symm)

private theorem decide_le_eq_ble (a b : Nat) : decide (a ≤ b) = Nat.ble a b :=
  Bool.eq_iff_iff.mpr (Iff.trans (Eq.to_iff decide_eq_true_eq) (Eq.to_iff Nat.ble_eq).symm)

private theorem elem_map_fin_val {k : Nat} (x : Fin k) (l : List (Fin k)) :
    (l.map Fin.val).elem x.val = l.elem x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hbeq : (x.val == a.val) = (x == a) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Fin.ext_iff]
    simp only [List.map_cons, List.elem, hbeq]
    cases (x == a)
    · exact ih
    · rfl

private theorem fin_val_add_one {m : Nat} (u : Fin (m + 3)) :
    (u + 1).val = (u.val + 1) % (m + 3) := by
  rw [Fin.val_add]
  have h : (1 : Fin (m + 3)).val = 1 := by
    change (Fin.ofNat (m + 3) 1).val = 1
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h]

private theorem fin_val_add_two {m : Nat} (u : Fin (m + 3)) :
    (u + 2).val = (u.val + 2) % (m + 3) := by
  rw [Fin.val_add]
  have h : (2 : Fin (m + 3)).val = 2 := by
    change (Fin.ofNat (m + 3) 2).val = 2
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h]

private theorem fin_val_sub_one {m : Nat} (u : Fin (m + 3)) :
    (u - 1).val = (u.val + (m + 2)) % (m + 3) := by
  rw [Fin.val_sub]
  have h : (1 : Fin (m + 3)).val = 1 := by
    change (Fin.ofNat (m + 3) 1).val = 1
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h, show m + 3 - 1 = m + 2 from by omega, Nat.add_comm]

private theorem fin_val_sub_two {m : Nat} (u : Fin (m + 3)) :
    (u - 2).val = (u.val + (m + 1)) % (m + 3) := by
  rw [Fin.val_sub]
  have h : (2 : Fin (m + 3)).val = 2 := by
    change (Fin.ofNat (m + 3) 2).val = 2
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h, show m + 3 - 2 = m + 1 from by omega, Nat.add_comm]

private def nodupBool {α : Type u} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.elem x && nodupBool xs

private theorem nodupBool_eq_true_iff {α : Type u} [BEq α] [LawfulBEq α] (l : List α) :
    nodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupBool]
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hmem ↦ ?_, h2⟩
      rw [(elem_eq_true_iff_mem x xs).mpr hmem] at h1
      cases h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_cases he : xs.elem x = true
      · exact False.elim (h1 ((elem_eq_true_iff_mem x xs).mp he))
      · exact Bool.eq_false_iff.mpr he

private theorem decide_nodup_eq_nodupBool {α : Type u} [BEq α] [LawfulBEq α]
    (l : List α) [Decidable l.Nodup] :
    decide l.Nodup = nodupBool l :=
  Bool.eq_iff_iff.mpr (Iff.trans (Eq.to_iff decide_eq_true_eq) (nodupBool_eq_true_iff l).symm)

private def pairOkNat (m : Nat) (la lb : List Nat) : Bool :=
  let k := m + 3
  la.all fun u ↦ la.all fun v ↦
    u == v || (!(lb.elem ((u + 1) % k) && lb.elem ((v + 2) % k)) &&
      !(lb.elem ((u + (m + 2)) % k) && lb.elem ((v + (m + 1)) % k)))

private theorem pairOkBool_eq_nat (m : Nat) (la lb : List (Fin (m + 3))) :
    pairOkBool m la lb = pairOkNat m (la.map Fin.val) (lb.map Fin.val) := by
  unfold pairOkBool pairOkNat
  rw [List.all_map]
  congr 1
  funext u
  dsimp only [Function.comp_apply]
  rw [List.all_map]
  congr 1
  funext v
  dsimp only [Function.comp_apply]
  have hbeq : (u == v) = (u.val == v.val) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, Fin.ext_iff])
  rw [hbeq, decide_mem_eq_elem, decide_mem_eq_elem, decide_mem_eq_elem, decide_mem_eq_elem,
    ← elem_map_fin_val (u + 1) lb, ← elem_map_fin_val (v + 2) lb,
    ← elem_map_fin_val (u - 1) lb, ← elem_map_fin_val (v - 2) lb,
    fin_val_add_one, fin_val_add_two, fin_val_sub_one, fin_val_sub_two]

private def allRangeBool : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allRangeBool n f

private theorem allRangeBool_eq_true_iff (n : Nat) (f : Nat → Bool) :
    allRangeBool n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allRangeBool]
  | succ k ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      by_cases hik : i = k
      · subst hik; exact hk
      · exact hlt i (by omega)
    · intro h
      exact ⟨h k (by omega), fun i hi ↦ h i (by omega)⟩

private def coversAllNat (m : Nat) (n₀ n₁ n₂ n₃ : List Nat) : Bool :=
  allRangeBool (m + 3) fun i ↦ n₀.elem i || n₁.elem i || n₂.elem i || n₃.elem i

private theorem coversAllBool_eq_nat (m : Nat) (l₀ l₁ l₂ l₃ : List (Fin (m + 3))) :
    coversAllBool m (tuple4 l₀ l₁ l₂ l₃) =
      coversAllNat m (l₀.map Fin.val) (l₁.map Fin.val) (l₂.map Fin.val) (l₃.map Fin.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [coversAllBool_eq_true_iff, coversAllNat, allRangeBool_eq_true_iff]
  constructor
  · intro h i hi
    rcases h ⟨i, hi⟩ with ⟨r, hr⟩
    simp only [Bool.or_eq_true, elem_map_fin_val ⟨i, hi⟩, elem_eq_true_iff_mem]
    match r with
    | 0 => exact Or.inl (Or.inl (Or.inl (by simpa only [tuple4_zero] using hr)))
    | 1 => exact Or.inl (Or.inl (Or.inr (by simpa only [tuple4_one] using hr)))
    | 2 => exact Or.inl (Or.inr (by simpa only [tuple4_two] using hr))
    | 3 => exact Or.inr (by simpa only [tuple4_three] using hr)
  · intro h ⟨i, hi⟩
    have h1 := h i hi
    simp only [Bool.or_eq_true, elem_map_fin_val ⟨i, hi⟩, elem_eq_true_iff_mem] at h1
    rcases h1 with ((h0 | h1) | h2) | h3
    · exact ⟨0, by simpa only [tuple4_zero] using h0⟩
    · exact ⟨1, by simpa only [tuple4_one] using h1⟩
    · exact ⟨2, by simpa only [tuple4_two] using h2⟩
    · exact ⟨3, by simpa only [tuple4_three] using h3⟩

private def missedTripleFast {k : Nat} (ls : Fin 4 → List (Fin k)) (u v : Fin k)
    (r₁ r₂ r₃ : Fin 4) : Bool :=
  !(ls r₁).elem u && !(ls r₁).elem v &&
  !(ls r₂).elem u && !(ls r₂).elem v &&
  !(ls r₃).elem u && !(ls r₃).elem v

private theorem missedTripleBool_eq_fast {k : Nat} (ls : Fin 4 → List (Fin k)) (u v : Fin k)
    (r₁ r₂ r₃ : Fin 4) :
    missedTripleBool ls u v r₁ r₂ r₃ = missedTripleFast ls u v r₁ r₂ r₃ := by
  simp only [missedTripleBool, missedTripleFast, decide_mem_eq_elem]

private def forcedChordFast {k : Nat} (ls : Fin 4 → List (Fin k)) (u v : Fin k) : Bool :=
  missedTripleFast ls u v 0 1 2 || missedTripleFast ls u v 0 1 3 ||
  missedTripleFast ls u v 0 2 3 || missedTripleFast ls u v 1 2 3

private theorem forcedChordBool_eq_fast {k : Nat} (ls : Fin 4 → List (Fin k)) (u v : Fin k) :
    forcedChordBool ls u v = forcedChordFast ls u v := by
  simp only [forcedChordBool, forcedChordFast, missedTripleBool_eq_fast]

private def baseAdjFast (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (extra : Option (Fin (m + 3) × Fin (m + 3))) (a b : Fin (m + 7)) : Bool :=
  if ha : a.val < m + 3 then
    let u : Fin (m + 3) := ⟨a.val, ha⟩
    if hb : b.val < m + 3 then
      let v : Fin (m + 3) := ⟨b.val, hb⟩
      u != v && (v == u + 1 || u == v + 1 || forcedChordFast ls u v ||
        match extra with
        | some (p, q) => (u == p && v == q) || (u == q && v == p)
        | none => false)
    else
      (ls ⟨b.val - (m + 3), by omega⟩).elem u
  else if hb : b.val < m + 3 then
    (ls ⟨a.val - (m + 3), by omega⟩).elem ⟨b.val, hb⟩
  else
    false

private theorem baseAdjBool_eq_fast (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (extra : Option (Fin (m + 3) × Fin (m + 3))) (a b : Fin (m + 7)) :
    baseAdjBool m ls extra a b = baseAdjFast m ls extra a b := by
  by_cases ha : a.val < m + 3 <;> by_cases hb : b.val < m + 3 <;>
    simp only [baseAdjBool, baseAdjFast, ha, hb, ↓reduceDIte, forcedChordBool_eq_fast,
      decide_mem_eq_elem]

private def isCycleWitnessFast (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (extra : Option (Fin (m + 3) × Fin (m + 3))) (cyc : List Nat) : Bool :=
  let c : List (Fin (m + 7)) := cyc.filterMap fun x ↦ if hx : x < m + 7 then some ⟨x, hx⟩ else none
  c.length == m + 4 && nodupBool c &&
    (List.finRange (m + 4)).all fun i ↦
      match c[i.val]?, c[(i.val + 1) % (m + 4)]? with
      | some a, some b => baseAdjFast m ls extra a b
      | _, _ => false

private theorem isCycleWitnessBool_eq_fast (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (extra : Option (Fin (m + 3) × Fin (m + 3))) (cyc : List Nat) :
    isCycleWitnessBool m ls extra cyc = isCycleWitnessFast m ls extra cyc := by
  unfold isCycleWitnessBool isCycleWitnessFast
  simp only [decide_nodup_eq_nodupBool, baseAdjBool_eq_fast]

private def certRefutesFast (m : Nat) (ls : Fin 4 → List (Fin (m + 3))) : CertWitness → Bool
  | .cyc c => isCycleWitnessFast m ls none c
  | .split u v w r₁ r₂ c₁ c₂ c₃ =>
    if h : u < m + 3 ∧ v < m + 3 ∧ w < m + 3 ∧ r₁ < 4 ∧ r₂ < 4 then
      let uf : Fin (m + 3) := ⟨u, h.1⟩
      let vf : Fin (m + 3) := ⟨v, h.2.1⟩
      let wf : Fin (m + 3) := ⟨w, h.2.2.1⟩
      let a : Fin 4 := ⟨r₁, h.2.2.2.1⟩
      let b : Fin 4 := ⟨r₂, h.2.2.2.2⟩
      uf != vf && uf != wf && vf != wf && a != b &&
      !(ls a).elem uf && !(ls a).elem vf && !(ls a).elem wf &&
      !(ls b).elem uf && !(ls b).elem vf && !(ls b).elem wf &&
      isCycleWitnessFast m ls (some (uf, vf)) c₁ &&
      isCycleWitnessFast m ls (some (uf, wf)) c₂ &&
      isCycleWitnessFast m ls (some (vf, wf)) c₃
    else false

private theorem certRefutesBool_eq_fast (m : Nat) (ls : Fin 4 → List (Fin (m + 3)))
    (cert : CertWitness) :
    certRefutesBool m ls cert = certRefutesFast m ls cert := by
  cases cert with
  | cyc c => exact isCycleWitnessBool_eq_fast m ls none c
  | split u v w r₁ r₂ c₁ c₂ c₃ =>
    unfold certRefutesBool certRefutesFast
    by_cases hbd : u < m + 3 ∧ v < m + 3 ∧ w < m + 3 ∧ r₁ < 4 ∧ r₂ < 4
    · simp only [hbd, decide_mem_eq_elem, isCycleWitnessBool_eq_fast]
    · simp only [hbd, ↓reduceDIte]

private def verifyAllConfigsForM0Fast (m : Nat) (certs : List CertWitness)
    (survivors : List (List (Fin (m + 3)) × List (Fin (m + 3)) ×
      List (Fin (m + 3)) × List (Fin (m + 3))))
    (valids : List (List (Fin (m + 3)) × List Nat × Nat))
    (l₀ : List (Fin (m + 3))) : Bool :=
  let n₀ := l₀.map Fin.val
  let cands0 := valids.filter fun p ↦ pairOkNat m n₀ p.2.1 && pairOkNat m p.2.1 n₀
  cands0.all fun p₁ ↦
    let l₁ := p₁.1
    let n₁ := p₁.2.1
    let k₁ := p₁.2.2
    let cands1 := cands0.filter fun p ↦ pairOkNat m n₁ p.2.1 && pairOkNat m p.2.1 n₁
    cands1.all fun p₂ ↦
      let l₂ := p₂.1
      let n₂ := p₂.2.1
      let k₂ := p₂.2.2
      !Nat.ble k₁ k₂ ||
      cands1.all fun p₃ ↦
        let l₃ := p₃.1
        let n₃ := p₃.2.1
        let k₃ := p₃.2.2
        !(Nat.ble k₂ k₃ && coversAllNat m n₀ n₁ n₂ n₃ &&
          pairOkNat m n₂ n₃ && pairOkNat m n₃ n₂) ||
        (certs.any (certRefutesFast m (tuple4 l₀ l₁ l₂ l₃)) ||
          survivors.any fun s ↦ s == (l₀, l₁, l₂, l₃))

private def verifyAllConfigsFast (m : Nat) (certs : List CertWitness)
    (survivors : List (List (Fin (m + 3)) × List (Fin (m + 3)) ×
      List (Fin (m + 3)) × List (Fin (m + 3)))) : Bool :=
  let valids := (validNbrLists m).map fun l ↦ (l, l.map Fin.val, nbrKey (m + 3) l)
  (m0Lists m).all (verifyAllConfigsForM0Fast m certs survivors valids)

private theorem verifyAllConfigsBool_of_fast {m : Nat} {certs : List CertWitness}
    {survivors : List (List (Fin (m + 3)) × List (Fin (m + 3)) ×
      List (Fin (m + 3)) × List (Fin (m + 3)))}
    (h : verifyAllConfigsFast m certs survivors = true) :
    verifyAllConfigsBool m certs survivors = true := by
  unfold verifyAllConfigsFast at h
  unfold verifyAllConfigsBool
  rw [List.all_eq_true] at h ⊢
  intro l₀ hm0
  have hstep0 := h l₀ hm0
  unfold verifyAllConfigsForM0Fast at hstep0
  dsimp only at hstep0
  let valids := (validNbrLists m).map fun l ↦ (l, l.map Fin.val, nbrKey (m + 3) l)
  let cands0 := valids.filter fun p ↦
    pairOkNat m (l₀.map Fin.val) p.2.1 && pairOkNat m p.2.1 (l₀.map Fin.val)
  rw [List.all_eq_true]
  intro l₁ hl1
  by_cases hg1 : (pairOkBool m l₀ l₁ && pairOkBool m l₁ l₀) = true
  · rw [hg1, Bool.not_true, Bool.false_or]
    have hp01_nat : (pairOkNat m (l₀.map Fin.val) (l₁.map Fin.val) &&
        pairOkNat m (l₁.map Fin.val) (l₀.map Fin.val)) = true := by
      simpa only [pairOkBool_eq_nat] using hg1
    have hmem1_val : (l₁, l₁.map Fin.val, nbrKey (m + 3) l₁) ∈ valids :=
      List.mem_map.mpr ⟨l₁, hl1, rfl⟩
    have hmem1 : (l₁, l₁.map Fin.val, nbrKey (m + 3) l₁) ∈ cands0 :=
      List.mem_filter.mpr ⟨hmem1_val, hp01_nat⟩
    have hstep1 := List.all_eq_true.mp hstep0 _ hmem1
    dsimp only at hstep1
    let cands1 := cands0.filter fun p ↦
      pairOkNat m (l₁.map Fin.val) p.2.1 && pairOkNat m p.2.1 (l₁.map Fin.val)
    rw [List.all_eq_true]
    intro l₂ hl2
    by_cases hg2 : (decide (nbrKey (m + 3) l₁ ≤ nbrKey (m + 3) l₂) &&
        pairOkBool m l₀ l₂ && pairOkBool m l₂ l₀ &&
        pairOkBool m l₁ l₂ && pairOkBool m l₂ l₁) = true
    · rw [hg2, Bool.not_true, Bool.false_or]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg2
      rcases hg2 with ⟨⟨⟨⟨hk12, hp02⟩, hp20⟩, hp12⟩, hp21⟩
      have hp02_nat : (pairOkNat m (l₀.map Fin.val) (l₂.map Fin.val) &&
          pairOkNat m (l₂.map Fin.val) (l₀.map Fin.val)) = true := by
        simp [← pairOkBool_eq_nat, hp02, hp20]
      have hp12_nat : (pairOkNat m (l₁.map Fin.val) (l₂.map Fin.val) &&
          pairOkNat m (l₂.map Fin.val) (l₁.map Fin.val)) = true := by
        simp [← pairOkBool_eq_nat, hp12, hp21]
      have hmem2_val : (l₂, l₂.map Fin.val, nbrKey (m + 3) l₂) ∈ valids :=
        List.mem_map.mpr ⟨l₂, hl2, rfl⟩
      have hmem2_c0 : (l₂, l₂.map Fin.val, nbrKey (m + 3) l₂) ∈ cands0 :=
        List.mem_filter.mpr ⟨hmem2_val, hp02_nat⟩
      have hmem2 : (l₂, l₂.map Fin.val, nbrKey (m + 3) l₂) ∈ cands1 :=
        List.mem_filter.mpr ⟨hmem2_c0, hp12_nat⟩
      have hstep2 := List.all_eq_true.mp hstep1 _ hmem2
      dsimp only at hstep2
      have hble12 : Nat.ble (nbrKey (m + 3) l₁) (nbrKey (m + 3) l₂) = true :=
        Nat.ble_eq.mpr hk12
      rw [hble12, Bool.not_true, Bool.false_or] at hstep2
      rw [List.all_eq_true]
      intro l₃ hl3
      by_cases hg3 : (decide (nbrKey (m + 3) l₂ ≤ nbrKey (m + 3) l₃) &&
          coversAllBool m (tuple4 l₀ l₁ l₂ l₃) &&
          pairOkBool m l₀ l₃ && pairOkBool m l₃ l₀ &&
          pairOkBool m l₁ l₃ && pairOkBool m l₃ l₁ &&
          pairOkBool m l₂ l₃ && pairOkBool m l₃ l₂) = true
      · rw [hg3, Bool.not_true, Bool.false_or]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg3
        rcases hg3 with ⟨⟨⟨⟨⟨⟨⟨hk23, hcov⟩, hp03⟩, hp30⟩, hp13⟩, hp31⟩, hp23⟩, hp32⟩
        have hp03_nat : (pairOkNat m (l₀.map Fin.val) (l₃.map Fin.val) &&
            pairOkNat m (l₃.map Fin.val) (l₀.map Fin.val)) = true := by
          simp [← pairOkBool_eq_nat, hp03, hp30]
        have hp13_nat : (pairOkNat m (l₁.map Fin.val) (l₃.map Fin.val) &&
            pairOkNat m (l₃.map Fin.val) (l₁.map Fin.val)) = true := by
          simp [← pairOkBool_eq_nat, hp13, hp31]
        have hmem3_val : (l₃, l₃.map Fin.val, nbrKey (m + 3) l₃) ∈ valids :=
          List.mem_map.mpr ⟨l₃, hl3, rfl⟩
        have hmem3_c0 : (l₃, l₃.map Fin.val, nbrKey (m + 3) l₃) ∈ cands0 :=
          List.mem_filter.mpr ⟨hmem3_val, hp03_nat⟩
        have hmem3 : (l₃, l₃.map Fin.val, nbrKey (m + 3) l₃) ∈ cands1 :=
          List.mem_filter.mpr ⟨hmem3_c0, hp13_nat⟩
        have hstep3 := List.all_eq_true.mp hstep2 _ hmem3
        dsimp only at hstep3
        have hg3_fast : (Nat.ble (nbrKey (m + 3) l₂) (nbrKey (m + 3) l₃) &&
            coversAllNat m (l₀.map Fin.val) (l₁.map Fin.val) (l₂.map Fin.val)
              (l₃.map Fin.val) &&
            pairOkNat m (l₂.map Fin.val) (l₃.map Fin.val) &&
            pairOkNat m (l₃.map Fin.val) (l₂.map Fin.val)) = true := by
          simp [Nat.ble_eq.mpr hk23, ← coversAllBool_eq_nat, hcov,
            ← pairOkBool_eq_nat, hp23, hp32]
        rw [hg3_fast, Bool.not_true, Bool.false_or] at hstep3
        have hcr : certRefutesBool m (tuple4 l₀ l₁ l₂ l₃) =
            certRefutesFast m (tuple4 l₀ l₁ l₂ l₃) :=
          funext (certRefutesBool_eq_fast m (tuple4 l₀ l₁ l₂ l₃))
        simpa only [hcr] using hstep3
      · simp [Bool.eq_false_iff.mpr hg3]
    · simp [Bool.eq_false_iff.mpr hg2]
  · simp [Bool.eq_false_iff.mpr hg1]

/-- Surviving normalized 4-tuples of cycle neighborhoods outside `C_5` in `(C_6, I_5)`-free
graphs. -/
def survivorsK5 :
    List (List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5)) :=
  [([0, 2], [1], [3], [4]),
   ([0, 2], [1], [3], [2, 4]),
   ([0, 2], [1], [4], [0, 3])]

private theorem verify_k5_fast : verifyAllConfigsFast 2 [] survivorsK5 = true := by decide

/-- Exhaustive kernel-verified check classifying 4-element independent sets outside `C_5`. -/
theorem verify_k5 : verifyAllConfigsBool 2 [] survivorsK5 = true :=
  verifyAllConfigsBool_of_fast verify_k5_fast

/-- Elimination principle unpacking the three surviving `k = 5` configurations from
`survivorsK5`. -/
theorem survivorsK5_elim {l₀ l₁ l₂ l₃ : List (Fin 5)}
    (h : (l₀, l₁, l₂, l₃) ∈ survivorsK5) :
    l₀ = [0, 2] ∧ l₁ = [1] ∧
      ((l₂ = [3] ∧ l₃ = [4]) ∨ (l₂ = [3] ∧ l₃ = [2, 4]) ∨ (l₂ = [4] ∧ l₃ = [0, 3])) := by
  unfold survivorsK5 at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact ⟨h0, h1, Or.inl ⟨h2, h3⟩⟩
  · exact ⟨h0, h1, Or.inr (Or.inl ⟨h2, h3⟩)⟩
  · exact ⟨h0, h1, Or.inr (Or.inr ⟨h2, h3⟩)⟩

/-- Refutation certificates for normalized 4-element independent sets outside `C_6` with at most
2 cycle neighbors per vertex in `(C_7, I_5)`-free graphs. -/
def certsK6 : List CertWitness :=
  [.cyc [0, 8, 4, 5, 3, 2, 6],
   .cyc [0, 6, 2, 8, 4, 3, 5],
   .cyc [0, 6, 2, 3, 4, 5, 1],
   .cyc [0, 6, 2, 1, 3, 4, 5],
   .cyc [0, 5, 9, 1, 8, 3, 2],
   .cyc [0, 5, 9, 3, 8, 1, 2],
   .cyc [0, 2, 3, 9, 5, 8, 1],
   .cyc [0, 6, 3, 4, 5, 2, 1],
   .cyc [0, 6, 3, 2, 1, 4, 5],
   .split 0 2 4 2 3 [0, 7, 4, 5, 9, 1, 2] [0, 6, 2, 1, 9, 5, 4] [0, 7, 4, 2, 3, 8, 1],
   .split 0 2 4 2 3 [0, 7, 4, 5, 9, 3, 2] [0, 6, 2, 3, 9, 5, 4] [0, 7, 4, 2, 3, 9, 5],
   .split 0 2 4 1 2 [0, 5, 8, 1, 7, 3, 2] [0, 6, 2, 1, 8, 5, 4] [0, 6, 2, 4, 5, 8, 1],
   .split 0 2 4 1 3 [0, 5, 9, 3, 7, 1, 2] [0, 6, 2, 3, 9, 5, 4] [0, 6, 2, 4, 3, 9, 5],
   .split 0 2 4 1 3 [0, 5, 9, 3, 4, 8, 2] [0, 6, 2, 3, 9, 5, 4] [0, 6, 2, 4, 5, 7, 1]]

/-- Unique surviving normalized 4-tuple of cycle neighborhoods outside `C_6` with at most 2
cycle neighbors per vertex in `(C_7, I_5)`-free graphs. -/
def survivorsK6 :
    List (List (Fin 6) × List (Fin 6) × List (Fin 6) × List (Fin 6)) :=
  [([0, 2], [1], [4], [3, 5])]

/-- Explicit singleton equality for `survivorsK6`. -/
theorem survivorsK6_eq : survivorsK6 = [([0, 2], [1], [4], [3, 5])] := by
  unfold survivorsK6
  rfl

/-- Elimination principle unpacking the unique surviving `k = 6` configuration from
`survivorsK6`. -/
theorem survivorsK6_elim {l₀ l₁ l₂ l₃ : List (Fin 6)}
    (h : (l₀, l₁, l₂, l₃) ∈ survivorsK6) :
    l₀ = [0, 2] ∧ l₁ = [1] ∧ l₂ = [4] ∧ l₃ = [3, 5] := by
  unfold survivorsK6 at h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  exact h

private theorem verify_k6_fast : verifyAllConfigsFast 3 certsK6 survivorsK6 = true := by decide

/-- Exhaustive kernel-verified check classifying 4-element independent sets outside `C_6` with
at most 2 cycle neighbors per vertex. -/
theorem verify_k6 : verifyAllConfigsBool 3 certsK6 survivorsK6 = true :=
  verifyAllConfigsBool_of_fast verify_k6_fast

/-- Refutation certificates ruling out all 4-element independent sets outside `C_7` with at most
2 cycle neighbors per vertex in `(C_8, I_5)`-free graphs. -/
def certsK7 : List CertWitness :=
  [.cyc [0, 7, 2, 3, 9, 5, 4, 6],
   .cyc [0, 7, 2, 3, 10, 5, 6, 1],
   .cyc [0, 7, 2, 1, 9, 3, 4, 6],
   .cyc [0, 7, 2, 3, 5, 6, 8, 1]]

private theorem verify_k7_fast : verifyAllConfigsFast 4 certsK7 [] = true := by decide

/-- Exhaustive kernel-verified refutation check for `k = 7`. -/
theorem verify_k7 : verifyAllConfigsBool 4 certsK7 [] = true :=
  verifyAllConfigsBool_of_fast verify_k7_fast

/-- Refutation certificates ruling out all 4-element independent sets outside `C_8` with at most
2 cycle neighbors per vertex in `(C_9, I_5)`-free graphs. -/
def certsK8 : List CertWitness :=
  [.cyc [0, 8, 2, 3, 4, 10, 6, 5, 7],
   .cyc [0, 8, 2, 3, 10, 7, 6, 5, 1],
   .cyc [0, 8, 2, 3, 10, 5, 6, 7, 1],
   .cyc [0, 8, 3, 4, 11, 7, 6, 9, 1],
   .cyc [0, 8, 4, 5, 11, 7, 6, 2, 1],
   .cyc [0, 8, 4, 5, 9, 1, 2, 6, 7],
   .cyc [0, 8, 4, 5, 11, 3, 2, 6, 7]]

private theorem verify_k8_fast_02 :
    let valids := (validNbrLists 5).map fun l ↦ (l, l.map Fin.val, nbrKey 8 l)
    verifyAllConfigsForM0Fast 5 certsK8 [] valids [0, 2] = true := by decide

private theorem verify_k8_fast_03 :
    let valids := (validNbrLists 5).map fun l ↦ (l, l.map Fin.val, nbrKey 8 l)
    verifyAllConfigsForM0Fast 5 certsK8 [] valids [0, 3] = true := by decide

private theorem verify_k8_fast_04 :
    let valids := (validNbrLists 5).map fun l ↦ (l, l.map Fin.val, nbrKey 8 l)
    verifyAllConfigsForM0Fast 5 certsK8 [] valids [0, 4] = true := by decide

private theorem m0Lists_5_eq :
    m0Lists 5 = [[0, 2], [0, 3], [0, 4]] := by decide

private theorem verify_k8_fast : verifyAllConfigsFast 5 certsK8 [] = true := by
  unfold verifyAllConfigsFast
  rw [m0Lists_5_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨verify_k8_fast_02, verify_k8_fast_03, verify_k8_fast_04⟩

/-- Exhaustive kernel-verified refutation check for `k = 8`. -/
theorem verify_k8 : verifyAllConfigsBool 5 certsK8 [] = true :=
  verifyAllConfigsBool_of_fast verify_k8_fast

end

end Papers.arxiv_1901_04802
