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

public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5
public import Papers.arxiv_1901_04802.Lemma8
public import Papers.arxiv_1901_04802.Lemma9a
public import Papers.arxiv_1901_04802.R4n4Cycles

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lemma 9(b)–(e): Classification of All $r(C_n, K_5)$-Critical Graphs for $n \ge 5$

Completes Lemma 9 of Jayawardene (`arXiv:1901.04802v2`), characterizing up to
graph isomorphism all $r(C_n, K_5)$-critical graphs (`IsCycleK5Critical G n`) for every $n \ge 4$:
- **Part (b)** (`lemma9b`, $n = 5$): 30 pairwise non-isomorphic critical graphs `R4n4 5 k`
  (`k : Fin 30`).
- **Part (c)** (`lemma9c`, $n = 6$): 19 pairwise non-isomorphic critical graphs `R4n4 6 k`
  (`k.val < 19`).
- **Part (d)** (`lemma9d`, $n = 7$): 18 pairwise non-isomorphic critical graphs `R4n4 7 k`
  (`k.val < 18`).
- **Part (e)** (`lemma9e`, $n \ge 8$): 17 pairwise non-isomorphic critical graphs `R4n4 n k`
  (`k.val < 17`).
- **Unified statement** (`lemma9`, $n \ge 4$).
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-- Every surviving `R4n4 n k` (`5 ≤ n`) is an $r(C_n, K_5)$-critical graph. -/
theorem R4n4_isCycleK5Critical {n : ℕ} {k : Fin 30} (hn : 5 ≤ n)
    (hk : (n = 5) ∨ (n = 6 ∧ k.val < 19) ∨ (n = 7 ∧ k.val < 18) ∨ (8 ≤ n ∧ k.val < 17)) :
    IsCycleK5Critical (R4n4 n k) n := by
  rw [isCycleK5Critical_iff, edgeRamseyNumber₂_cycleGraph_top_five hn]
  exact ⟨by simp; omega, R4n4_cycleGraph_free hn hk, R4n4_indepSetFree_five k⟩


/-! ### 2. Parts (b)–(e): Complete $R_{4n-4, k}$ Classification ($n \ge 5$) -/

private def other3 (b : Fin 4) (j : Fin 3) : Fin 4 :=
  match b.val, j.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 3
  | _, 0 => 0 | _, 1 => 1 | _, _ => 2

private def idxInOther3 (b b' : Fin 4) : Fin 3 :=
  match b.val, b'.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, _ => 2
  | 1, 0 => 0 | 1, 2 => 1 | 1, _ => 2
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 2
  | _, 0 => 0 | _, 1 => 1 | _, _ => 2

private lemma other3_idx :
    ∀ a b : Fin 4, a ≠ b → other3 a (idxInOther3 a b) = b := by decide

private def getSlot3 (r : Option ℕ × Option ℕ × Option ℕ) (j : Fin 3) : Option ℕ :=
  match j.val with
  | 0 => r.1
  | 1 => r.2.1
  | _ => r.2.2

private def slotOf (r : Option ℕ × Option ℕ × Option ℕ) (b b' : Fin 4) : Option ℕ :=
  getSlot3 r (idxInOther3 b b')

private def pairs6 : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def mkCrossFromRgs
    (r₀ r₁ r₂ r₃ : Option ℕ × Option ℕ × Option ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let rs : Fin 4 → Option ℕ × Option ℕ × Option ℕ := ![r₀, r₁, r₂, r₃]
  pairs6.filterMap fun (a, b) ↦
    match slotOf (rs a) a b, slotOf (rs b) b a with
    | some sa, some sb => some ((a.val, sa), (b.val, sb))
    | _, _ => none

private def rgs15 : List (Option ℕ × Option ℕ × Option ℕ) :=
  [(none, none, none), (none, none, some 0), (none, some 0, none),
   (none, some 0, some 0), (none, some 0, some 1), (some 0, none, none),
   (some 0, none, some 0), (some 0, none, some 1), (some 0, some 0, none),
   (some 0, some 0, some 0), (some 0, some 0, some 1), (some 0, some 1, none),
   (some 0, some 1, some 0), (some 0, some 1, some 1), (some 0, some 1, some 2)]

private def allRgsForR0 (r₀ : Option ℕ × Option ℕ × Option ℕ) :
    List (List ((ℕ × ℕ) × (ℕ × ℕ))) :=
  rgs15.flatMap fun r₁ ↦
    if (slotOf r₀ 0 1).isNone != (slotOf r₁ 1 0).isNone then []
    else rgs15.flatMap fun r₂ ↦
      if (slotOf r₀ 0 2).isNone != (slotOf r₂ 2 0).isNone ||
         (slotOf r₁ 1 2).isNone != (slotOf r₂ 2 1).isNone then []
      else rgs15.filterMap fun r₃ ↦
        if (slotOf r₀ 0 3).isNone == (slotOf r₃ 3 0).isNone &&
           (slotOf r₁ 1 3).isNone == (slotOf r₃ 3 1).isNone &&
           (slotOf r₂ 2 3).isNone == (slotOf r₃ 3 2).isNone then
          some (mkCrossFromRgs r₀ r₁ r₂ r₃)
        else none

private def survForR0 (r₀ : Option ℕ × Option ℕ × Option ℕ) :
    List (List ((ℕ × ℕ) × (ℕ × ℕ))) :=
  (allRgsForR0 r₀).filter fun c ↦ !HasContractedCycleLe c 5

private lemma mem_allRgsForR0 {r₀ r₁ r₂ r₃ : Option ℕ × Option ℕ × Option ℕ}
    (h1 : r₁ ∈ rgs15) (h2 : r₂ ∈ rgs15) (h3 : r₃ ∈ rgs15)
    (hc01 : (slotOf r₀ 0 1).isNone = (slotOf r₁ 1 0).isNone)
    (hc02 : (slotOf r₀ 0 2).isNone = (slotOf r₂ 2 0).isNone)
    (hc12 : (slotOf r₁ 1 2).isNone = (slotOf r₂ 2 1).isNone)
    (hc03 : (slotOf r₀ 0 3).isNone = (slotOf r₃ 3 0).isNone)
    (hc13 : (slotOf r₁ 1 3).isNone = (slotOf r₃ 3 1).isNone)
    (hc23 : (slotOf r₂ 2 3).isNone = (slotOf r₃ 3 2).isNone) :
    mkCrossFromRgs r₀ r₁ r₂ r₃ ∈ allRgsForR0 r₀ := by
  simp only [allRgsForR0, List.mem_flatMap]
  refine ⟨r₁, h1, ?_⟩
  rw [hc01]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
  refine ⟨r₂, h2, ?_⟩
  rw [hc02, hc12]; simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    List.mem_filterMap]
  refine ⟨r₃, h3, ?_⟩
  rw [hc03, hc13, hc23]; simp

private def slotLtThreeBool (r : Option ℕ × Option ℕ × Option ℕ) (j : Fin 3) : Bool :=
  match getSlot3 r j with
  | none => true
  | some t => decide (t < 3)

private lemma rgs15_slotLtThreeBool :
    ∀ r ∈ rgs15, ∀ j : Fin 3, slotLtThreeBool r j = true := by decide

private lemma crossEndpointsLtThree_mkCrossFromRgs
    {r₀ r₁ r₂ r₃ : Option ℕ × Option ℕ × Option ℕ}
    (h0 : r₀ ∈ rgs15) (h1 : r₁ ∈ rgs15) (h2 : r₂ ∈ rgs15) (h3 : r₃ ∈ rgs15) :
    CrossEndpointsLtThree (mkCrossFromRgs r₀ r₁ r₂ r₃) := by
  have hrs_mem : ∀ b : Fin 4, (![r₀, r₁, r₂, r₃] b) ∈ rgs15 := fun b ↦ by
    fin_cases b <;> dsimp
    exacts [h0, h1, h2, h3]
  intro e he
  simp only [mkCrossFromRgs, List.mem_filterMap] at he
  rcases he with ⟨⟨a, b⟩, _, hm⟩
  cases hs1 : slotOf (![r₀, r₁, r₂, r₃] a) a b <;>
    cases hs2 : slotOf (![r₀, r₁, r₂, r₃] b) b a <;> rw [hs1, hs2] at hm <;> cases hm
  have h1' := rgs15_slotLtThreeBool _ (hrs_mem a) (idxInOther3 a b)
  have h2' := rgs15_slotLtThreeBool _ (hrs_mem b) (idxInOther3 b a)
  simp only [slotLtThreeBool, slotOf] at hs1 hs2 h1' h2'
  rw [hs1, decide_eq_true_eq] at h1'
  rw [hs2, decide_eq_true_eq] at h2'
  exact ⟨h1', h2'⟩

private lemma crossEndpointsLtThree_R4n4_all :
    ∀ k : Fin 30, CrossEndpointsLtThree (crossEdgesR4n4 k) := by
  have hall : ((List.finRange 30).all fun k ↦
      (crossEdgesR4n4 k).all fun e ↦ decide (e.1.2 < 3 ∧ e.2.2 < 3)) = true := by decide
  intro k e he
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hall k (List.mem_finRange k)) e he)

private def perm4Fun (pi : Fin 24) : Fin 4 → Fin 4 :=
  match pi.val with
  | 0  => ![0, 1, 2, 3] | 1  => ![0, 1, 3, 2] | 2  => ![0, 2, 1, 3] | 3  => ![0, 2, 3, 1]
  | 4  => ![0, 3, 1, 2] | 5  => ![0, 3, 2, 1] | 6  => ![1, 0, 2, 3] | 7  => ![1, 0, 3, 2]
  | 8  => ![1, 2, 0, 3] | 9  => ![1, 2, 3, 0] | 10 => ![1, 3, 0, 2] | 11 => ![1, 3, 2, 0]
  | 12 => ![2, 0, 1, 3] | 13 => ![2, 0, 3, 1] | 14 => ![2, 1, 0, 3] | 15 => ![2, 1, 3, 0]
  | 16 => ![2, 3, 0, 1] | 17 => ![2, 3, 1, 0] | 18 => ![3, 0, 1, 2] | 19 => ![3, 0, 2, 1]
  | 20 => ![3, 1, 0, 2] | 21 => ![3, 1, 2, 0] | 22 => ![3, 2, 0, 1] | _  => ![3, 2, 1, 0]

private lemma perm4Fun_inj :
    ∀ pi : Fin 24, ∀ a b : Fin 4, perm4Fun pi a = perm4Fun pi b → a = b := by decide

private def perm3Fun (si : Fin 6) : Fin 3 → Fin 3 :=
  match si.val with
  | 0 => ![0, 1, 2] | 1 => ![0, 2, 1] | 2 => ![1, 0, 2]
  | 3 => ![1, 2, 0] | 4 => ![2, 0, 1] | _ => ![2, 1, 0]

private lemma perm3Fun_inj :
    ∀ si : Fin 6, ∀ a b : Fin 3, perm3Fun si a = perm3Fun si b → a = b := by decide

private def eqEdgeBool (e : (ℕ × ℕ) × (ℕ × ℕ)) (b₁ t₁ b₂ t₂ : ℕ) : Bool :=
  (e.1.1 == b₁ && e.1.2 == t₁ && e.2.1 == b₂ && e.2.2 == t₂) ||
  (e.1.1 == b₂ && e.1.2 == t₂ && e.2.1 == b₁ && e.2.2 == t₁)

private def hasCrossEdgeBool (cross : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (b₁ t₁ b₂ t₂ : ℕ) : Bool :=
  cross.any fun e ↦ eqEdgeBool e b₁ t₁ b₂ t₂

private lemma hasCrossEdgeBool_eq_true_iff {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    {b₁ t₁ b₂ t₂ : ℕ} :
    hasCrossEdgeBool cross b₁ t₁ b₂ t₂ = true ↔
      (((b₁, t₁), (b₂, t₂)) ∈ cross ∨ ((b₂, t₂), (b₁, t₁)) ∈ cross) := by
  simp only [hasCrossEdgeBool, eqEdgeBool, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, hm, (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩)⟩
    · exact Or.inl hm
    · exact Or.inr hm
  · rintro (hm | hm)
    · exact ⟨_, hm, Or.inl ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · exact ⟨_, hm, Or.inr ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩

private def checkWitness (cross : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (w : Fin 30 × Fin 24 × Fin 6 × Fin 6 × Fin 6 × Fin 6) : Bool :=
  let (k, pi, s0, s1, s2, s3) := w
  let sIdx : Fin 4 → Fin 6 := ![s0, s1, s2, s3]
  let tgt := crossEdgesR4n4 k
  (List.finRange 4).all fun b₁ ↦ (List.finRange 4).all fun b₂ ↦
    b₁ == b₂ ||
    ((List.finRange 3).all fun t₁ ↦ (List.finRange 3).all fun t₂ ↦
      hasCrossEdgeBool cross b₁.val t₁.val b₂.val t₂.val ==
      hasCrossEdgeBool tgt (perm4Fun pi b₁).val (perm3Fun (sIdx b₁) t₁).val
        (perm4Fun pi b₂).val (perm3Fun (sIdx b₂) t₂).val)

private def witnessesForR0 : Fin 15 → List (Fin 30 × Fin 24 × Fin 6 × Fin 6 × Fin 6 × Fin 6)
  | 0 => [(0, 0, 0, 0, 0, 0), (1, 16, 0, 0, 0, 0), (1, 13, 0, 0, 0, 0), (2, 21, 0, 0, 0, 0),
      (3, 21, 0, 0, 0, 0), (1, 12, 0, 0, 0, 0), (2, 20, 0, 0, 0, 0), (3, 20, 0, 0, 0, 0),
      (2, 18, 0, 0, 0, 0), (8, 18, 0, 0, 0, 0), (3, 18, 0, 0, 0, 0), (27, 18, 0, 0, 0, 0)]
  | 1 => [(1, 3, 0, 0, 0, 0), (2, 11, 0, 0, 0, 0), (3, 11, 0, 0, 0, 0), (2, 9, 0, 0, 0, 0),
      (3, 9, 0, 0, 0, 0), (11, 9, 0, 0, 0, 0), (12, 17, 0, 0, 0, 2), (12, 15, 0, 0, 0, 2),
      (12, 9, 0, 0, 0, 0), (13, 9, 0, 0, 0, 0), (7, 3, 0, 0, 0, 0), (4, 17, 0, 0, 0, 0),
      (6, 17, 0, 0, 0, 2), (6, 22, 0, 0, 2, 0), (5, 17, 0, 0, 2, 2), (4, 15, 0, 0, 0, 0),
      (6, 15, 0, 0, 0, 2), (10, 21, 0, 0, 0, 0), (14, 9, 0, 0, 0, 0), (6, 19, 0, 2, 0, 0),
      (5, 15, 0, 2, 0, 2), (22, 23, 0, 2, 2, 2), (22, 21, 0, 2, 2, 2), (24, 21, 0, 2, 2, 4)]
  | 2 => [(1, 2, 0, 0, 0, 0), (2, 10, 0, 0, 0, 0), (3, 10, 0, 0, 0, 0), (7, 2, 0, 0, 0, 0),
      (4, 16, 0, 0, 0, 0), (6, 23, 0, 0, 0, 2), (6, 16, 0, 0, 2, 0), (5, 16, 0, 0, 2, 2),
      (2, 8, 0, 0, 0, 0), (11, 8, 0, 0, 0, 0), (12, 16, 0, 0, 2, 0), (3, 8, 0, 0, 0, 0),
      (12, 14, 0, 0, 2, 0), (12, 8, 0, 0, 0, 0), (13, 8, 0, 0, 0, 0), (4, 14, 0, 0, 0, 0),
      (10, 20, 0, 0, 0, 0), (6, 14, 0, 0, 2, 0), (14, 8, 0, 0, 0, 0), (6, 18, 0, 0, 0, 0),
      (22, 22, 0, 0, 2, 2), (5, 14, 0, 0, 2, 0), (22, 20, 0, 0, 2, 2), (24, 20, 0, 0, 4, 2)]
  | 3 => [(2, 4, 0, 0, 0, 0), (8, 4, 0, 0, 0, 0), (4, 5, 0, 0, 0, 0), (6, 9, 0, 0, 0, 0),
      (10, 11, 0, 0, 0, 0), (14, 15, 0, 0, 0, 2), (4, 4, 0, 0, 0, 0), (10, 10, 0, 0, 0, 0),
      (6, 8, 0, 0, 0, 0), (14, 14, 0, 0, 2, 0), (9, 4, 0, 0, 0, 0), (15, 16, 0, 0, 0, 0),
      (26, 8, 0, 0, 0, 0), (29, 15, 0, 2, 0, 2), (29, 14, 0, 0, 2, 0), (18, 18, 0, 0, 2, 2),
      (20, 20, 0, 0, 2, 0)]
  | 4 => [(3, 4, 0, 0, 0, 0), (27, 4, 0, 0, 0, 0), (6, 5, 2, 0, 0, 0), (5, 5, 2, 0, 0, 0),
      (22, 17, 2, 0, 2, 2), (22, 11, 2, 0, 2, 0), (24, 11, 2, 0, 2, 1), (6, 4, 0, 0, 0, 0),
      (22, 16, 0, 0, 2, 2), (5, 4, 0, 0, 0, 0), (22, 10, 0, 0, 0, 2), (24, 10, 0, 0, 1, 2),
      (29, 5, 2, 0, 0, 0), (29, 4, 0, 0, 0, 0), (18, 4, 0, 0, 0, 0), (20, 10, 0, 0, 0, 2),
      (26, 4, 0, 0, 0, 0), (18, 9, 2, 2, 0, 0), (25, 16, 0, 0, 2, 2), (28, 17, 2, 2, 2, 3),
      (18, 8, 0, 0, 0, 0), (17, 4, 0, 0, 0, 0), (28, 16, 0, 0, 3, 2), (23, 16, 0, 0, 3, 3)]
  | 5 => [(1, 0, 0, 0, 0, 0), (7, 0, 0, 0, 0, 0), (2, 7, 0, 0, 0, 0), (4, 13, 0, 0, 0, 0),
      (6, 21, 0, 0, 0, 0), (3, 7, 0, 0, 0, 0), (6, 13, 0, 2, 0, 0), (5, 13, 0, 2, 0, 0),
      (2, 6, 0, 0, 0, 0), (4, 12, 0, 0, 0, 0), (6, 20, 0, 0, 0, 0), (11, 6, 0, 0, 0, 0),
      (10, 18, 0, 0, 0, 0), (12, 13, 0, 2, 0, 0), (22, 19, 0, 2, 0, 0), (3, 6, 0, 0, 0, 0),
      (6, 12, 0, 2, 0, 0), (5, 12, 0, 2, 0, 0), (12, 12, 0, 2, 0, 0), (22, 18, 0, 2, 0, 0),
      (12, 6, 0, 0, 0, 0), (14, 6, 0, 0, 0, 0), (13, 6, 0, 0, 0, 0), (24, 18, 0, 4, 0, 0)]
  | 6 => [(2, 1, 0, 0, 0, 0), (4, 3, 0, 0, 0, 0), (6, 11, 0, 0, 0, 0), (8, 1, 0, 0, 0, 0),
      (10, 9, 0, 0, 0, 0), (14, 17, 0, 0, 0, 2), (4, 1, 0, 0, 0, 0), (9, 1, 0, 0, 0, 0),
      (29, 17, 0, 0, 2, 2), (10, 7, 0, 0, 0, 0), (15, 13, 0, 0, 0, 0), (6, 6, 0, 0, 0, 0),
      (26, 6, 0, 0, 0, 0), (29, 12, 0, 2, 0, 0), (18, 20, 0, 2, 0, 2), (14, 12, 0, 2, 0, 0),
      (20, 18, 0, 2, 0, 0)]
  | 7 => [(3, 1, 0, 0, 0, 0), (6, 3, 2, 0, 0, 0), (5, 3, 2, 0, 0, 0), (27, 1, 0, 0, 0, 0),
      (22, 15, 2, 2, 0, 2), (22, 9, 2, 2, 0, 0), (24, 9, 2, 2, 0, 0), (6, 1, 0, 0, 0, 0),
      (29, 3, 2, 0, 0, 0), (26, 1, 0, 0, 0, 0), (18, 11, 2, 0, 2, 0), (22, 13, 0, 2, 0, 2),
      (25, 13, 0, 2, 0, 2), (28, 15, 2, 2, 2, 2), (5, 1, 0, 0, 0, 0), (29, 1, 0, 0, 0, 0),
      (18, 1, 0, 0, 0, 0), (18, 6, 0, 0, 0, 0), (17, 1, 0, 0, 0, 0), (22, 7, 0, 0, 0, 2),
      (20, 7, 0, 0, 0, 2), (24, 7, 0, 1, 0, 2), (28, 13, 0, 3, 0, 2), (23, 13, 0, 3, 0, 2)]
  | 8 => [(2, 0, 0, 0, 0, 0), (4, 2, 0, 0, 0, 0), (6, 10, 0, 0, 0, 0), (4, 0, 0, 0, 0, 0),
      (9, 0, 0, 0, 0, 0), (29, 16, 0, 0, 2, 2), (6, 7, 0, 0, 0, 0), (29, 13, 0, 2, 0, 0),
      (26, 7, 0, 0, 0, 0), (18, 21, 0, 2, 2, 0), (8, 0, 0, 0, 0, 0), (10, 8, 0, 0, 0, 0),
      (14, 16, 0, 0, 2, 0), (10, 6, 0, 0, 0, 0), (15, 12, 0, 0, 0, 0), (14, 13, 0, 2, 0, 0),
      (20, 19, 0, 2, 0, 0)]
  | 9 => [(11, 0, 0, 0, 0, 0), (10, 4, 0, 0, 0, 0), (10, 1, 0, 0, 0, 0), (15, 3, 0, 0, 0, 0),
      (10, 0, 0, 0, 0, 0), (15, 2, 0, 0, 0, 0), (15, 0, 0, 0, 0, 0), (16, 0, 0, 0, 0, 0)]
  | 10 => [(12, 3, 2, 0, 0, 0), (22, 5, 2, 0, 0, 0), (22, 3, 2, 0, 0, 0), (25, 3, 2, 0, 0, 0),
      (28, 9, 2, 2, 2, 0), (14, 3, 2, 0, 0, 0), (20, 5, 2, 0, 0, 0), (20, 3, 2, 0, 0, 0),
      (21, 9, 2, 2, 2, 0)]
  | 11 => [(3, 0, 0, 0, 0, 0), (6, 2, 2, 0, 0, 0), (5, 2, 2, 0, 0, 0), (6, 0, 0, 0, 0, 0),
      (26, 0, 0, 0, 0, 0), (29, 2, 2, 0, 0, 0), (18, 10, 2, 0, 0, 2), (5, 0, 0, 0, 0, 0),
      (29, 0, 0, 0, 0, 0), (18, 7, 0, 0, 0, 0), (18, 0, 0, 0, 0, 0), (17, 0, 0, 0, 0, 0),
      (27, 0, 0, 0, 0, 0), (22, 14, 2, 2, 2, 0), (22, 8, 2, 2, 0, 0), (24, 8, 2, 2, 0, 0),
      (22, 12, 0, 2, 2, 0), (25, 12, 0, 2, 2, 0), (28, 14, 2, 2, 2, 2), (22, 6, 0, 0, 2, 0),
      (20, 6, 0, 0, 2, 0), (24, 6, 0, 0, 2, 0), (28, 12, 0, 2, 2, 0), (23, 12, 0, 2, 2, 0)]
  | 12 => [(12, 2, 2, 0, 0, 0), (22, 4, 2, 0, 0, 0), (14, 2, 2, 0, 0, 0), (20, 4, 2, 0, 0, 0),
      (22, 2, 2, 0, 0, 0), (25, 2, 2, 0, 0, 0), (28, 8, 2, 2, 0, 2), (20, 2, 2, 0, 0, 0),
      (21, 8, 2, 2, 0, 2)]
  | 13 => [(12, 0, 0, 0, 0, 0), (14, 0, 0, 0, 0, 0), (22, 1, 0, 0, 0, 0), (20, 1, 0, 0, 0, 0),
      (22, 0, 0, 0, 0, 0), (20, 0, 0, 0, 0, 0), (25, 0, 0, 0, 0, 0), (28, 6, 0, 0, 2, 2),
      (21, 6, 0, 0, 2, 2)]
  | _ => [(13, 0, 0, 0, 0, 0), (24, 4, 4, 0, 0, 0), (24, 1, 1, 0, 0, 0), (28, 3, 3, 0, 0, 0),
      (23, 3, 3, 0, 0, 0), (24, 0, 0, 0, 0, 0), (28, 2, 2, 0, 0, 0), (23, 2, 2, 0, 0, 0),
      (28, 0, 0, 0, 0, 0), (21, 0, 0, 0, 0, 0), (23, 0, 0, 0, 0, 0), (19, 0, 0, 0, 0, 0)]

private def checkLockstep :
    List (List ((ℕ × ℕ) × (ℕ × ℕ))) →
    List (Fin 30 × Fin 24 × Fin 6 × Fin 6 × Fin 6 × Fin 6) → Bool
  | [], [] => true
  | c :: cs, w :: ws => checkWitness c w && checkLockstep cs ws
  | _, _ => false

private lemma checkLockstep_r0_0 :
    checkLockstep (survForR0 (none, none, none)) (witnessesForR0 0) = true := by decide
private lemma checkLockstep_r0_1 :
    checkLockstep (survForR0 (none, none, some 0)) (witnessesForR0 1) = true := by decide
private lemma checkLockstep_r0_2 :
    checkLockstep (survForR0 (none, some 0, none)) (witnessesForR0 2) = true := by decide
private lemma checkLockstep_r0_3 :
    checkLockstep (survForR0 (none, some 0, some 0)) (witnessesForR0 3) = true := by decide
private lemma checkLockstep_r0_4 :
    checkLockstep (survForR0 (none, some 0, some 1)) (witnessesForR0 4) = true := by decide
private lemma checkLockstep_r0_5 :
    checkLockstep (survForR0 (some 0, none, none)) (witnessesForR0 5) = true := by decide
private lemma checkLockstep_r0_6 :
    checkLockstep (survForR0 (some 0, none, some 0)) (witnessesForR0 6) = true := by decide
private lemma checkLockstep_r0_7 :
    checkLockstep (survForR0 (some 0, none, some 1)) (witnessesForR0 7) = true := by decide
private lemma checkLockstep_r0_8 :
    checkLockstep (survForR0 (some 0, some 0, none)) (witnessesForR0 8) = true := by decide
private lemma checkLockstep_r0_9 :
    checkLockstep (survForR0 (some 0, some 0, some 0)) (witnessesForR0 9) = true := by decide
private lemma checkLockstep_r0_10 :
    checkLockstep (survForR0 (some 0, some 0, some 1)) (witnessesForR0 10) = true := by decide
private lemma checkLockstep_r0_11 :
    checkLockstep (survForR0 (some 0, some 1, none)) (witnessesForR0 11) = true := by decide
private lemma checkLockstep_r0_12 :
    checkLockstep (survForR0 (some 0, some 1, some 0)) (witnessesForR0 12) = true := by decide
private lemma checkLockstep_r0_13 :
    checkLockstep (survForR0 (some 0, some 1, some 1)) (witnessesForR0 13) = true := by decide
private lemma checkLockstep_r0_14 :
    checkLockstep (survForR0 (some 0, some 1, some 2)) (witnessesForR0 14) = true := by decide

private lemma exists_witness_of_checkLockstep :
    ∀ {cs : List (List ((ℕ × ℕ) × (ℕ × ℕ)))}
      {ws : List (Fin 30 × Fin 24 × Fin 6 × Fin 6 × Fin 6 × Fin 6)}
      {c : List ((ℕ × ℕ) × (ℕ × ℕ))},
      c ∈ cs → checkLockstep cs ws = true → ∃ w ∈ ws, checkWitness c w = true
  | [], _, _, hc, _ => by simp at hc
  | _ :: _, [], _, _, hchk => by simp [checkLockstep] at hchk
  | c₀ :: cs, w₀ :: ws, c, hc, hchk => by
    simp only [checkLockstep, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨w₀, List.mem_cons_self, hchk.1⟩
    · obtain ⟨w, hw, hcw⟩ := exists_witness_of_checkLockstep hmem hchk.2
      exact ⟨w, List.mem_cons_of_mem _ hw, hcw⟩

private lemma exists_witness_survForR0 {r₀ : Option ℕ × Option ℕ × Option ℕ}
    (h0 : r₀ ∈ rgs15) {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (hc : cross ∈ survForR0 r₀) :
    ∃ w, checkWitness cross w = true := by
  simp only [rgs15, List.mem_cons] at h0
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnil
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_0; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_1; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_2; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_3; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_4; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_5; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_6; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_7; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_8; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_9; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_10; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_11; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_12; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_13; exact ⟨w, hw⟩
  · obtain ⟨w, -, hw⟩ := exists_witness_of_checkLockstep hc checkLockstep_r0_14; exact ⟨w, hw⟩
  · cases hnil

private def liftPerm3Fun (si : Fin 6) {m : ℕ} (hm : 3 ≤ m) (s : Fin m) : Fin m :=
  if hs : s.val < 3 then ⟨(perm3Fun si ⟨s.val, hs⟩).val, by omega⟩ else s

private lemma liftPerm3Fun_inj (si : Fin 6) {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (liftPerm3Fun si hm) := by
  intro s₁ s₂ h
  dsimp [liftPerm3Fun] at h
  split_ifs at h with h1 h2 h2
  · have hv : (perm3Fun si ⟨s₁.val, h1⟩).val = (perm3Fun si ⟨s₂.val, h2⟩).val :=
      congrArg (Fin.val : Fin m → ℕ) h
    have hinj := perm3Fun_inj si ⟨s₁.val, h1⟩ ⟨s₂.val, h2⟩ (Fin.ext hv)
    exact Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hinj)
  · have hv := congrArg Fin.val h; dsimp at hv
    have := (perm3Fun si ⟨s₁.val, h1⟩).isLt; omega
  · have hv := congrArg Fin.val h; dsimp at hv
    have := (perm3Fun si ⟨s₂.val, h2⟩).isLt; omega
  · exact h

private noncomputable def iso_R4n4_of_checkWitness {n : ℕ} (hn : 5 ≤ n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (hsmall : CrossEndpointsLtThree cross)
    {w : Fin 30 × Fin 24 × Fin 6 × Fin 6 × Fin 6 × Fin 6}
    (hchk : checkWitness cross w = true) :
    mkFourBlockGraph (n - 1) cross ≃g R4n4 n w.1 := by
  rcases w with ⟨k, pi, s0, s1, s2, s3⟩
  let sIdx : Fin 4 → Fin 6 := ![s0, s1, s2, s3]
  have hm : 3 ≤ n - 1 := by omega
  let fn : Fin 4 × Fin (n - 1) → Fin 4 × Fin (n - 1) :=
    fun u ↦ (perm4Fun pi u.1, liftPerm3Fun (sIdx u.1) hm u.2)
  have hfn_inj : Function.Injective fn := by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
    obtain ⟨hb, hx⟩ := Prod.mk.inj h
    have hb_eq := perm4Fun_inj pi b₁ b₂ hb
    subst hb_eq
    exact Prod.ext rfl (liftPerm3Fun_inj (sIdx b₁) hm hx)
  let ev : (Fin 4 × Fin (n - 1)) ≃ (Fin 4 × Fin (n - 1)) :=
    Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, rfl⟩)
  refine ⟨ev, fun {u v} ↦ ?_⟩
  change (R4n4 n k).Adj (fn u) (fn v) ↔ (mkFourBlockGraph (n - 1) cross).Adj u v
  rw [R4n4_adj, mkFourBlockGraph_adj]
  by_cases hb : u.1 = v.1
  · have hfb : (fn u).1 = (fn v).1 := congrArg (perm4Fun pi) hb
    simp only [hb, hfb, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    dsimp [fn]
    rw [hb]
    exact (liftPerm3Fun_inj (sIdx v.1) hm).ne_iff
  · have hfb : (fn u).1 ≠ (fn v).1 := fun h ↦ hb (perm4Fun_inj pi u.1 v.1 h)
    simp only [ne_eq, hb, hfb, not_false_eq_true, false_and, false_or, true_and]
    by_cases huv3 : u.2.val < 3 ∧ v.2.val < 3
    · have hall := List.all_eq_true.mp (List.all_eq_true.mp hchk u.1 (List.mem_finRange u.1))
        v.1 (List.mem_finRange v.1)
      simp only [Bool.or_eq_true, beq_iff_eq, hb, false_or, List.all_eq_true] at hall
      have heq := hall ⟨u.2.val, huv3.1⟩ (List.mem_finRange _)
        ⟨v.2.val, huv3.2⟩ (List.mem_finRange _)
      have hlu : (fn u).2.val = (perm3Fun (sIdx u.1) ⟨u.2.val, huv3.1⟩).val := by
        simp only [fn, liftPerm3Fun, huv3.1, ↓reduceDIte]
      have hlv : (fn v).2.val = (perm3Fun (sIdx v.1) ⟨v.2.val, huv3.2⟩).val := by
        simp only [fn, liftPerm3Fun, huv3.2, ↓reduceDIte]
      rw [← hasCrossEdgeBool_eq_true_iff, ← hasCrossEdgeBool_eq_true_iff, hlu, hlv, heq]
    · have hge_fn : ∀ x : Fin 4 × Fin (n - 1), 3 ≤ x.2.val → 3 ≤ (fn x).2.val := fun x hx ↦ by
        have hnot3 : ¬ x.2.val < 3 := by omega
        simp only [fn, liftPerm3Fun, hnot3, ↓reduceDIte]
        exact hx
      constructor
      · rintro (h | h) <;>
          [have ⟨h1, h2⟩ := crossEndpointsLtThree_R4n4_all k _ h;
           have ⟨h1, h2⟩ := crossEndpointsLtThree_R4n4_all k _ h] <;>
          dsimp at h1 h2 <;> rcases not_and_or.mp huv3 with hu | hv
        · have := hge_fn u (by omega); omega
        · have := hge_fn v (by omega); omega
        · have := hge_fn u (by omega); omega
        · have := hge_fn v (by omega); omega
      · rintro (h | h) <;>
          [have ⟨h1, h2⟩ := hsmall _ h; have ⟨h1, h2⟩ := hsmall _ h] <;>
          dsimp at h1 h2 <;> omega

private def rgsClassify {α : Type*} [DecidableEq α]
    (o₀ o₁ o₂ : Option α) : List α × (Option ℕ × Option ℕ × Option ℕ) :=
  match o₀, o₁, o₂ with
  | none,   none,   none   => ([], (none, none, none))
  | none,   none,   some c => ([c], (none, none, some 0))
  | none,   some b, none   => ([b], (none, some 0, none))
  | none,   some b, some c =>
    if c = b then ([b], (none, some 0, some 0))
    else ([b, c], (none, some 0, some 1))
  | some a, none,   none   => ([a], (some 0, none, none))
  | some a, none,   some c =>
    if c = a then ([a], (some 0, none, some 0))
    else ([a, c], (some 0, none, some 1))
  | some a, some b, none   =>
    if b = a then ([a], (some 0, some 0, none))
    else ([a, b], (some 0, some 1, none))
  | some a, some b, some c =>
    if b = a then
      if c = a then ([a], (some 0, some 0, some 0))
      else ([a, c], (some 0, some 0, some 1))
    else
      if c = a then ([a, b], (some 0, some 1, some 0))
      else if c = b then ([a, b], (some 0, some 1, some 1))
      else ([a, b, c], (some 0, some 1, some 2))

private lemma rgsClassify_spec {α : Type*} [DecidableEq α] (o₀ o₁ o₂ : Option α) :
    let res := rgsClassify o₀ o₁ o₂
    res.2 ∈ rgs15 ∧ res.1.Nodup ∧ res.1.length ≤ 3 ∧
      (∀ x ∈ res.1, o₀ = some x ∨ o₁ = some x ∨ o₂ = some x) ∧
      (∀ j : Fin 3, (![o₀, o₁, o₂] j) = (getSlot3 res.2 j).bind (fun t ↦ res.1[t]?)) ∧
      (∀ j : Fin 3, ∀ t : ℕ, getSlot3 res.2 j = some t → t < res.1.length) := by
  cases o₀ <;> cases o₁ <;> cases o₂ <;> dsimp only [rgsClassify]
  · refine ⟨by simp [rgs15], List.nodup_nil, by simp, by simp, fun j ↦ ?_, fun j t h ↦ ?_⟩
    · fin_cases j <;> rfl
    · fin_cases j <;> simp [getSlot3] at h
  · refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
      fun j ↦ ?_, fun j t h ↦ ?_⟩
    · fin_cases j <;> rfl
    · fin_cases j <;> simp [getSlot3] at h ⊢; omega
  · refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
      fun j ↦ ?_, fun j t h ↦ ?_⟩
    · fin_cases j <;> rfl
    · fin_cases j <;> simp [getSlot3] at h ⊢; omega
  · rename_i b c
    split_ifs with hcb
    · subst hcb
      refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
        fun j ↦ ?_, fun j t h ↦ ?_⟩
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hcb], List.nodup_singleton _⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr (Or.inl rfl)
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inr rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
  · refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
      fun j ↦ ?_, fun j t h ↦ ?_⟩
    · fin_cases j <;> rfl
    · fin_cases j <;> simp [getSlot3] at h ⊢; omega
  · rename_i a c
    split_ifs with hca
    · subst hca
      refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
        fun j ↦ ?_, fun j t h ↦ ?_⟩
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hca], List.nodup_singleton _⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inr rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
  · rename_i a b
    split_ifs with hba
    · subst hba
      refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
        fun j ↦ ?_, fun j t h ↦ ?_⟩
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hba], List.nodup_singleton _⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inl rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
  · rename_i a b c
    split_ifs with hba hca hca hcb
    · subst hba; subst hca
      refine ⟨by simp [rgs15], List.nodup_singleton _, by simp, by simp,
        fun j ↦ ?_, fun j t h ↦ ?_⟩
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · subst hba
      refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hca], List.nodup_singleton _⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inr rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · subst hca
      refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hba], List.nodup_singleton _⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inl rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · subst hcb
      refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hba], List.nodup_singleton _⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx']; exact Or.inr (Or.inl rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega
    · refine ⟨by simp [rgs15],
        List.nodup_cons.mpr ⟨by simp [Ne.symm hba, Ne.symm hca],
          List.nodup_cons.mpr ⟨by simp [Ne.symm hcb], List.nodup_singleton _⟩⟩,
        by simp, ?_, fun j ↦ ?_, fun j t h ↦ ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact Or.inr (Or.inl rfl)
          · rw [List.mem_singleton.mp hx2]; exact Or.inr (Or.inr rfl)
      · fin_cases j <;> rfl
      · fin_cases j <;> simp [getSlot3] at h ⊢ <;> omega

private lemma extendNodupToCliqueEquiv {V : Type*} {K : Finset V} {m : ℕ}
    (hm : 3 ≤ m) (hKcard : #K = m) {L : List V} (hnd : L.Nodup) (hlen : L.length ≤ 3)
    (hsub : ∀ x ∈ L, x ∈ K) :
    ∃ φ : Fin m ≃ K, ∀ (t : ℕ) (ht : t < L.length),
      (φ ⟨t, by omega⟩).1 = L[t] := by
  classical
  let rest : List V := (K \ L.toFinset).toList
  let full : List V := L ++ rest
  have hfull_nd : full.Nodup := List.nodup_append.mpr
    ⟨hnd, Finset.nodup_toList _, fun a ha b hb h ↦ by
      subst h
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (List.mem_toFinset.mpr ha)⟩
  have hfull_mem : ∀ x, x ∈ full ↔ x ∈ K := fun x ↦ by
    simp only [full, List.mem_append, rest, Finset.mem_toList, Finset.mem_sdiff,
      List.mem_toFinset]
    exact ⟨fun h ↦ h.elim (hsub x) And.left,
      fun hx ↦ if hxL : x ∈ L then Or.inl hxL else Or.inr ⟨hx, hxL⟩⟩
  have hfull_toFinset : full.toFinset = K := by
    ext x; exact List.mem_toFinset.trans (hfull_mem x)
  have hfull_len : full.length = m := by
    have h1 := List.toFinset_card_of_nodup hfull_nd
    rw [hfull_toFinset, hKcard] at h1
    exact h1.symm
  let toK : Fin m → K := fun s ↦
    ⟨full[s.val]'(by omega), (hfull_mem _).mp (List.getElem_mem _)⟩
  have hinj : Function.Injective toK := fun s₁ s₂ h ↦
    Fin.ext (hfull_nd.getElem_inj_iff.mp (congrArg Subtype.val h))
  let φ : Fin m ≃ K := Equiv.ofBijective toK
    ((Fintype.bijective_iff_injective_and_card toK).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hKcard]⟩)
  refine ⟨φ, fun t ht ↦ ?_⟩
  change full[t]'(by omega) = L[t]
  exact List.getElem_append_left ht

private lemma mkCrossFromRgs_adj_lt {r₀ r₁ r₂ r₃ : Option ℕ × Option ℕ × Option ℕ}
    {a b : Fin 4} (hab : a.val < b.val) {sa sb : ℕ} :
    let rs : Fin 4 → Option ℕ × Option ℕ × Option ℕ := ![r₀, r₁, r₂, r₃]
    let cross := mkCrossFromRgs r₀ r₁ r₂ r₃
    (((a.val, sa), (b.val, sb)) ∈ cross ∨ ((b.val, sb), (a.val, sa)) ∈ cross) ↔
      (slotOf (rs a) a b = some sa ∧ slotOf (rs b) b a = some sb) := by
  intro rs cross
  have hmem_iff : ∀ e, e ∈ cross ↔ ∃ p ∈ pairs6,
      (match slotOf (rs p.1) p.1 p.2, slotOf (rs p.2) p.2 p.1 with
       | some x, some y => some ((p.1.val, x), (p.2.val, y))
       | _, _ => none) = some e := by
    intro e; simp [cross, rs, mkCrossFromRgs, List.mem_filterMap]
  have hpairs_lt : ∀ p ∈ pairs6, p.1.val < p.2.val := by decide
  have hsecond_false : ((b.val, sb), (a.val, sa)) ∉ cross := by
    intro hm
    rcases (hmem_iff _).mp hm with ⟨p, hp, heq⟩
    have hlt := hpairs_lt p hp
    cases hs1 : slotOf (rs p.1) p.1 p.2 <;> cases hs2 : slotOf (rs p.2) p.2 p.1 <;>
      rw [hs1, hs2] at heq
    · cases heq
    · cases heq
    · cases heq
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
      omega
  simp only [hsecond_false, or_false, hmem_iff]
  constructor
  · rintro ⟨p, hp, heq⟩
    cases hs1 : slotOf (rs p.1) p.1 p.2 <;> cases hs2 : slotOf (rs p.2) p.2 p.1 <;>
      rw [hs1, hs2] at heq
    · cases heq
    · cases heq
    · cases heq
    · simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hp1, hsa⟩, ⟨hp2, hsb⟩⟩
      have ha_eq : p.1 = a := Fin.ext hp1
      have hb_eq : p.2 = b := Fin.ext hp2
      subst ha_eq; subst hb_eq; subst hsa; subst hsb
      exact ⟨hs1, hs2⟩
  · rintro ⟨hsa, hsb⟩
    have hp_mem : (a, b) ∈ pairs6 := by
      fin_cases a <;> fin_cases b <;> simp [pairs6] at hab ⊢
    exact ⟨(a, b), hp_mem, by simp [hsa, hsb]⟩

private lemma mkCrossFromRgs_adj_iff {r₀ r₁ r₂ r₃ : Option ℕ × Option ℕ × Option ℕ}
    {a b : Fin 4} (hab : a ≠ b) {sa sb : ℕ} :
    let rs : Fin 4 → Option ℕ × Option ℕ × Option ℕ := ![r₀, r₁, r₂, r₃]
    let cross := mkCrossFromRgs r₀ r₁ r₂ r₃
    (((a.val, sa), (b.val, sb)) ∈ cross ∨ ((b.val, sb), (a.val, sa)) ∈ cross) ↔
      (slotOf (rs a) a b = some sa ∧ slotOf (rs b) b a = some sb) := by
  intro rs cross
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact mkCrossFromRgs_adj_lt hlt
  · exact absurd (Fin.ext heq) hab
  · rw [or_comm, and_comm]
    exact mkCrossFromRgs_adj_lt hgt

private lemma exists_iso_R4n4_of_critical {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : 5 ≤ n) (hcard : Fintype.card V = 4 * (n - 1))
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 5) :
    ∃ k : Fin 30, Nonempty (G ≃g R4n4 n k) := by
  classical
  obtain ⟨K, hK, hK_disj⟩ := containsDisjointCliques_iff.mp
    (containsDisjointCliques_four_of_cycleGraph_free_indepSetFree_five hn hcard hcyc hind)
  let endptOpt (a b : Fin 4) : Option V :=
    (K a).toList.find? fun x ↦ decide (∃ y ∈ K b, G.Adj x y)
  have hendpt_none : ∀ {a b : Fin 4},
      endptOpt a b = none ↔ ∀ x ∈ K a, ∀ y ∈ K b, ¬ G.Adj x y := by
    intro a b
    simp [endptOpt, List.find?_eq_none, Finset.mem_toList]
  have hendpt_isNone_symm : ∀ a b : Fin 4,
      (endptOpt a b).isNone = (endptOpt b a).isNone := by
    intro a b
    rw [Bool.eq_iff_iff, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none,
      hendpt_none, hendpt_none]
    exact ⟨fun h x hx y hy hadj ↦ h y hy x hx hadj.symm,
      fun h x hx y hy hadj ↦ h y hy x hx hadj.symm⟩
  have hendpt_some : ∀ {a b : Fin 4} {x₀ : V}, a ≠ b → endptOpt a b = some x₀ →
      x₀ ∈ K a ∧ (∃ y₀ ∈ K b, G.Adj x₀ y₀) ∧
      (∀ x ∈ K a, ∀ y ∈ K b, G.Adj x y → x = x₀) := by
    intro a b x₀ hab hs
    dsimp only [endptOpt] at hs
    have hmem : x₀ ∈ K a := Finset.mem_toList.mp (List.mem_of_find?_eq_some hs)
    have hp := List.find?_some hs
    have hex : ∃ y₀ ∈ K b, G.Adj x₀ y₀ := of_decide_eq_true hp
    refine ⟨hmem, hex, fun x hx y hy hadj ↦ ?_⟩
    obtain ⟨y₀, hy₀, hadj₀⟩ := hex
    exact (clique_pair_cross_edge_unique (by omega) hcyc (hK a) (hK b)
      (hK_disj a b hab) hx hmem hy hy₀ hadj hadj₀).1
  have hadj_iff_endpt : ∀ {a b : Fin 4} {x y : V}, a ≠ b → x ∈ K a → y ∈ K b →
      (G.Adj x y ↔ endptOpt a b = some x ∧ endptOpt b a = some y) := by
    intro a b x y hab hx hy
    constructor
    · intro hadj
      have hna : endptOpt a b ≠ none := fun hn ↦ hendpt_none.mp hn x hx y hy hadj
      have hnb : endptOpt b a ≠ none := fun hn ↦ hendpt_none.mp hn y hy x hx hadj.symm
      obtain ⟨xa, hxa⟩ := Option.ne_none_iff_exists'.mp hna
      obtain ⟨yb, hyb⟩ := Option.ne_none_iff_exists'.mp hnb
      rw [(hendpt_some hab hxa).2.2 x hx y hy hadj,
        (hendpt_some hab.symm hyb).2.2 y hy x hx hadj.symm]
      exact ⟨hxa, hyb⟩
    · rintro ⟨hxa, hyb⟩
      obtain ⟨-, ⟨y₀, hy₀, hadj₀⟩, -⟩ := hendpt_some hab hxa
      obtain ⟨-, ⟨x₀, hx₀, hadj₁⟩, -⟩ := hendpt_some hab.symm hyb
      obtain ⟨_, rfl⟩ := clique_pair_cross_edge_unique (by omega) hcyc (hK a) (hK b)
        (hK_disj a b hab) hx hx₀ hy₀ hy hadj₀ hadj₁.symm
      exact hadj₀
  let cls (b : Fin 4) :=
    rgsClassify (endptOpt b (other3 b 0)) (endptOpt b (other3 b 1)) (endptOpt b (other3 b 2))
  let L (b : Fin 4) : List V := (cls b).1
  let r (b : Fin 4) : Option ℕ × Option ℕ × Option ℕ := (cls b).2
  have hcls (b : Fin 4) := rgsClassify_spec
    (endptOpt b (other3 b 0)) (endptOpt b (other3 b 1)) (endptOpt b (other3 b 2))
  have hL_sub : ∀ b : Fin 4, ∀ x ∈ L b, x ∈ K b := by
    intro b x hx
    have hmem3 := (hcls b).2.2.2.1 x hx
    have one_mem : ∀ j : Fin 3, endptOpt b (other3 b j) = some x → x ∈ K b :=
      fun j hs ↦ Finset.mem_toList.mp (List.mem_of_find?_eq_some hs)
    rcases hmem3 with h0 | h1 | h2
    · exact one_mem 0 h0
    · exact one_mem 1 h1
    · exact one_mem 2 h2
  have hex_φ : ∀ b : Fin 4, ∃ φ : Fin (n - 1) ≃ K b,
      ∀ (t : ℕ) (ht : t < (L b).length),
        (φ ⟨t, by have hlen : (L b).length ≤ 3 := (hcls b).2.2.1; omega⟩).1 = (L b)[t] :=
    fun b ↦ extendNodupToCliqueEquiv (by omega) (hK b).card_eq
      (hcls b).2.1 (hcls b).2.2.1 (hL_sub b)
  choose φ hφ using hex_φ
  have hvec3 : ∀ (a : Fin 4) (j' : Fin 3),
      (![endptOpt a (other3 a 0), endptOpt a (other3 a 1),
        endptOpt a (other3 a 2)] j') = endptOpt a (other3 a j') := fun a j' ↦ by
    fin_cases j' <;> dsimp
  have hslot_isNone : ∀ {a b : Fin 4}, a ≠ b →
      (slotOf (r a) a b).isNone = (endptOpt a b).isNone := by
    intro a b hab
    let j := idxInOther3 a b
    have hbind : endptOpt a b = (getSlot3 (r a) j).bind fun t ↦ (L a)[t]? := by
      have hb0 := (hcls a).2.2.2.2.1 j
      rw [hvec3 a j, other3_idx a b hab] at hb0
      exact hb0
    change (getSlot3 (r a) j).isNone = (endptOpt a b).isNone
    cases hs : getSlot3 (r a) j with
    | none => rw [hbind, hs]; rfl
    | some t =>
      have ht : t < (L a).length := (hcls a).2.2.2.2.2 j t hs
      rw [hbind, hs, Option.bind_some, List.getElem?_eq_getElem ht]; rfl
  have hslot_some_iff : ∀ {a b : Fin 4}, a ≠ b → ∀ s : Fin (n - 1),
      endptOpt a b = some (φ a s).1 ↔ slotOf (r a) a b = some s.val := by
    intro a b hab s
    let j := idxInOther3 a b
    have hbind : endptOpt a b = (getSlot3 (r a) j).bind fun t ↦ (L a)[t]? := by
      have hb0 := (hcls a).2.2.2.2.1 j
      rw [hvec3 a j, other3_idx a b hab] at hb0
      exact hb0
    change endptOpt a b = some (φ a s).1 ↔ getSlot3 (r a) j = some s.val
    cases hs : getSlot3 (r a) j with
    | none => rw [hbind, hs]; simp
    | some t =>
      have ht : t < (L a).length := (hcls a).2.2.2.2.2 j t hs
      rw [hbind, hs, Option.bind_some, List.getElem?_eq_getElem ht,
        Option.some.injEq, Option.some.injEq, ← hφ a t ht]
      constructor
      · intro hv
        have heq := (φ a).injective (Subtype.ext hv.symm)
        exact (congrArg Fin.val heq).symm
      · intro hv
        subst hv; rfl
  let cross := mkCrossFromRgs (r 0) (r 1) (r 2) (r 3)
  have hmem_all : cross ∈ allRgsForR0 (r 0) :=
    mem_allRgsForR0 (hcls 1).1 (hcls 2).1 (hcls 3).1
      ((hslot_isNone (by decide)).trans
        ((hendpt_isNone_symm 0 1).trans (hslot_isNone (by decide)).symm))
      ((hslot_isNone (by decide)).trans
        ((hendpt_isNone_symm 0 2).trans (hslot_isNone (by decide)).symm))
      ((hslot_isNone (by decide)).trans
        ((hendpt_isNone_symm 1 2).trans (hslot_isNone (by decide)).symm))
      ((hslot_isNone (by decide)).trans
        ((hendpt_isNone_symm 0 3).trans (hslot_isNone (by decide)).symm))
      ((hslot_isNone (by decide)).trans
        ((hendpt_isNone_symm 1 3).trans (hslot_isNone (by decide)).symm))
      ((hslot_isNone (by decide)).trans
        ((hendpt_isNone_symm 2 3).trans (hslot_isNone (by decide)).symm))
  let toV : Fin 4 × Fin (n - 1) → V := fun u ↦ (φ u.1 u.2).1
  have htoV_inj : Function.Injective toV := by
    rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
    have hb : b₁ = b₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hK_disj b₁ b₂ hne) (φ b₁ s₁).2
        (by dsimp [toV] at h; rw [h]; exact (φ b₂ s₂).2)
    subst hb
    exact Prod.ext rfl ((φ b₁).injective (Subtype.ext h))
  let Ψ : (Fin 4 × Fin (n - 1)) ≃ V := Equiv.ofBijective toV
    ((Fintype.bijective_iff_injective_and_card toV).mpr
      ⟨htoV_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard]⟩)
  have hiso_cross : mkFourBlockGraph (n - 1) cross ≃g G :=
    ⟨Ψ, fun {u v} ↦ by
      change G.Adj (toV u) (toV v) ↔ (mkFourBlockGraph (n - 1) cross).Adj u v
      rw [mkFourBlockGraph_adj]
      by_cases hb : u.1 = v.1
      · simp only [hb, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        rcases u with ⟨b₁, s₁⟩; rcases v with ⟨b₂, s₂⟩
        dsimp at hb; subst hb
        constructor
        · intro hadj hs
          exact G.ne_of_adj hadj (congrArg (fun s ↦ (φ b₁ s).1) hs)
        · intro hne
          exact (hK b₁).isClique (φ b₁ s₁).2 (φ b₁ s₂).2 fun h ↦
            hne ((φ b₁).injective (Subtype.ext h))
      · simp only [ne_eq, hb, not_false_eq_true, false_and, false_or, true_and]
        rw [hadj_iff_endpt hb (φ u.1 u.2).2 (φ v.1 v.2).2,
          hslot_some_iff hb u.2, hslot_some_iff (Ne.symm hb) v.2]
        let rs : Fin 4 → Option ℕ × Option ℕ × Option ℕ := ![r 0, r 1, r 2, r 3]
        have hrs : ∀ b : Fin 4, rs b = r b := fun b ↦ by fin_cases b <;> dsimp [rs]
        rw [← hrs u.1, ← hrs v.1]
        exact (mkCrossFromRgs_adj_iff hb).symm⟩
  have hcross_cyc : (cycleGraph n).Free (mkFourBlockGraph (n - 1) cross) :=
    fun ⟨f⟩ ↦ hcyc ⟨hiso_cross.toEmbedding.toCopy.comp f⟩
  have hsmall :=
    crossEndpointsLtThree_mkCrossFromRgs (hcls 0).1 (hcls 1).1 (hcls 2).1 (hcls 3).1
  have hno_c5 : HasContractedCycleLe cross 5 = false := by
    cases hc5 : HasContractedCycleLe cross 5 with
    | false => rfl
    | true =>
      exfalso
      exact not_cycleGraph_free_mkFourBlockGraph_of_hasContractedCycleLe_eq_true hn hsmall
        (hasContractedCycleLe_mono hn hc5) hcross_cyc
  have hmem_surv : cross ∈ survForR0 (r 0) :=
    List.mem_filter.mpr ⟨hmem_all, by simp [hno_c5]⟩
  obtain ⟨w, hchk⟩ := exists_witness_survForR0 (hcls 0).1 hmem_surv
  exact ⟨w.1, ⟨hiso_cross.symm.trans (iso_R4n4_of_checkWitness hn hsmall hchk)⟩⟩

private def validR4n4Index (n : ℕ) (k : Fin 30) : Prop :=
  (n = 5) ∨ (n = 6 ∧ k.val < 19) ∨ (n = 7 ∧ k.val < 18) ∨ (8 ≤ n ∧ k.val < 17)

private lemma validR4n4Index_of_cycleGraph_free {n : ℕ} {k : Fin 30} (hn : 5 ≤ n)
    (hfree : (cycleGraph n).Free (R4n4 n k)) : validR4n4Index n k := by
  dsimp [validR4n4Index]
  rcases (by omega : n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n) with rfl | rfl | rfl | hn8
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    by_contra! hge
    exact R4n4_not_cycleGraph_free hn (Or.inl ⟨rfl, hge⟩) hfree
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    by_contra! hge
    exact R4n4_not_cycleGraph_free hn (Or.inr (Or.inl ⟨rfl, hge⟩)) hfree
  · refine Or.inr (Or.inr (Or.inr ⟨hn8, ?_⟩))
    by_contra! hge
    exact R4n4_not_cycleGraph_free hn (Or.inr (Or.inr ⟨hn8, hge⟩)) hfree

private lemma isCycleK5Critical_iff_existsUnique_R4n4 {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 5 ≤ n) :
    IsCycleK5Critical G n ↔ ∃! k : Fin 30, validR4n4Index n k ∧ Nonempty (G ≃g R4n4 n k) := by
  constructor
  · intro hcrit
    have hcrit' := hcrit
    rw [isCycleK5Critical_iff, edgeRamseyNumber₂_cycleGraph_top_five hn] at hcrit'
    rcases hcrit' with ⟨hcard, hcyc, hind⟩
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    rcases nonempty_fintype V with ⟨_⟩
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨k, ⟨e⟩⟩ := exists_iso_R4n4_of_critical hn (by omega) hcyc hind
    have hk_free : (cycleGraph n).Free (R4n4 n k) :=
      fun ⟨f⟩ ↦ hcyc ⟨e.symm.toEmbedding.toCopy.comp f⟩
    refine ⟨k, ⟨validR4n4Index_of_cycleGraph_free hn hk_free, ⟨e⟩⟩, fun k' ⟨_, ⟨e'⟩⟩ ↦ ?_⟩
    by_contra hne
    exact R4n4_not_iso_of_ne hn (Ne.symm hne) ⟨e.symm.trans e'⟩
  · rintro ⟨k, ⟨hk, ⟨e⟩⟩, -⟩
    exact (isCycleK5Critical_iff_of_iso e n).mpr (R4n4_isCycleK5Critical hn hk)

/-- Lemma 9(b): a graph `G` is $r(C_5, K_5)$-critical if and only if `G` is
isomorphic to `R4n4 5 k` for a unique `k : Fin 30` (30 critical graphs $R_{16, 1..30}$). -/
theorem lemma9b {V : Type*} {G : SimpleGraph V} :
    IsCycleK5Critical G 5 ↔ ∃! k : Fin 30, Nonempty (G ≃g R4n4 5 k) := by
  rw [isCycleK5Critical_iff_existsUnique_R4n4 (by omega)]
  exact existsUnique_congr fun k ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl rfl, h⟩⟩

/-- Lemma 9(c): a graph `G` is $r(C_6, K_5)$-critical if and only if `G` is
isomorphic to `R4n4 6 k` for a unique `k : Fin 30` with `k.val < 19` (19 critical graphs
$R_{20, 1..19}$). -/
theorem lemma9c {V : Type*} {G : SimpleGraph V} :
    IsCycleK5Critical G 6 ↔ ∃! k : Fin 30, k.val < 19 ∧ Nonempty (G ≃g R4n4 6 k) := by
  rw [isCycleK5Critical_iff_existsUnique_R4n4 (by omega)]
  refine existsUnique_congr fun k ↦ and_congr_left' ?_
  simp [validR4n4Index]

/-- Lemma 9(d): a graph `G` is $r(C_7, K_5)$-critical if and only if `G` is
isomorphic to `R4n4 7 k` for a unique `k : Fin 30` with `k.val < 18` (18 critical graphs
$R_{24, 1..18}$). -/
theorem lemma9d {V : Type*} {G : SimpleGraph V} :
    IsCycleK5Critical G 7 ↔ ∃! k : Fin 30, k.val < 18 ∧ Nonempty (G ≃g R4n4 7 k) := by
  rw [isCycleK5Critical_iff_existsUnique_R4n4 (by omega)]
  refine existsUnique_congr fun k ↦ and_congr_left' ?_
  simp [validR4n4Index]

/-- Lemma 9(e): for every `n ≥ 8`, a graph `G` is $r(C_n, K_5)$-critical if and
only if `G` is isomorphic to `R4n4 n k` for a unique `k : Fin 30` with `k.val < 17` (17 critical
graphs $R_{4n-4, 1..17}$). -/
theorem lemma9e {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 8 ≤ n) :
    IsCycleK5Critical G n ↔ ∃! k : Fin 30, k.val < 17 ∧ Nonempty (G ≃g R4n4 n k) := by
  rw [isCycleK5Critical_iff_existsUnique_R4n4 (by omega)]
  refine existsUnique_congr fun k ↦ and_congr_left' ?_
  dsimp [validR4n4Index]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h17⟩) <;> omega
  · intro h17; exact Or.inr (Or.inr (Or.inr ⟨hn, h17⟩))

/-- Unified Lemma 9: complete isomorphism classification of all $r(C_n, K_5)$
critical graphs for every `n ≥ 4`. -/
theorem lemma9 {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n) :
    IsCycleK5Critical G n ↔
      if n = 4 then Nonempty (G ≃g R13)
      else ∃! k : Fin 30,
        ((n = 5) ∨ (n = 6 ∧ k.val < 19) ∨ (n = 7 ∧ k.val < 18) ∨ (8 ≤ n ∧ k.val < 17)) ∧
          Nonempty (G ≃g R4n4 n k) := by
  split_ifs with h4
  · subst h4; exact lemma9a
  · exact isCycleK5Critical_iff_existsUnique_R4n4 (by omega)

end

end Papers.arxiv_1901_04802
