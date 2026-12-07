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

public import PaperLib.Algebra.ContinuedFractions.Comparison
public import Papers.arxiv_1905_04746.Defs

/-!
# Alternating Lexicographic Order and Continued Fractions

This module formalizes the Section 1 order-isomorphism connecting the alternating (Galois)
generalized lexicographic order `List.altLexOrder` on infinite sequences of positive integers with
the standard order on $\mathbb{R}$ via simple continued fractions `GenContFract.infEval` (in Lean
with standard axioms).

## Main declarations (in `namespace Papers.arxiv_1905_04746`)

- `infGenLexLt_altLexOrder_iff_infEval_lt`,
  `infGenLexLe_altLexOrder_iff_infEval_le`,
  `infEval_injective_on_one_le`:
  order equivalence between `List.altLexOrder` on right-infinite sequences `u, v : ℕ → ℕ` (with
  `1 ≤ u i` and `1 ≤ v i` for `i ≥ 1`) and `GenContFract.infEval`, together with injectivity of
  `GenContFract.infEval` on such sequences.
- `infGenLexLt_altLexOrder_pnat_iff_infEval_lt`,
  `infGenLexLe_altLexOrder_pnat_iff_infEval_le`,
  `infEval_pnat_injective`:
  the corresponding order equivalence and injectivity for $\phi : (\mathbb{N} \to \mathbb{N}^+) \to
  \mathbb{R}$, $x \mapsto \mathrm{infEval}(\mathrm{Nat.cast} \circ x)$.
- `infEval_periodicWord_one_two_lt_one_one`:
  concrete alternating-order witness $[1; 2, 1, 2, \dots] < [1; 1, 1, 1, \dots]$ via
  `List.altLexOrder`.

## Source correspondence

Corresponds to `main.tex` Section 1 (,
`main.tex:64–66`): the alternating order $\le_{\mathrm{alt}}$ on $\mathbb{N}^\omega$
($\mathbb{N} = \{1, 2, 3, \dots\}$, `main.tex:75`) and the continued-fraction map
$\phi(x_1 x_2 \cdots) = x_1 + 1/(x_2 + \cdots)$ satisfying
$u \le_{\mathrm{alt}} v \iff \phi(u) \le \phi(v)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1905_04746

section ContinuedFractionOrder

private lemma infPrefix_eq_iff_forall_lt {α : Type*} {u v : ℕ → α} {n : ℕ} :
    List.infPrefix u n = List.infPrefix v n ↔ ∀ k, k < n → u k = v k := by
  constructor
  · intro h k hk
    have hg := congrArg (fun l : List α ↦ l[k]?) h
    simpa only [List.getElem?_infPrefix, hk, ↓reduceIte, Option.some.injEq] using hg
  · intro h
    refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
    have hk : k < n := by simpa only [List.length_infPrefix] using hk₁
    rw [List.getElem_infPrefix, List.getElem_infPrefix]
    exact h k hk

private lemma posLt_altLexOrder_iff_even_or_odd {α : Type*} [LinearOrder α] {k : ℕ}
    {a b : α} :
    List.posLt List.altLexOrder k a b ↔ (Even k ∧ a < b) ∨ (Odd k ∧ b < a) := by
  rcases Nat.even_or_odd k with he | ho
  · have hmod : k % 2 = 0 := Nat.even_iff.mp he
    simp only [List.posLt_altLexOrder_even hmod, he, true_and, Nat.not_odd_iff_even.mpr he,
      false_and, or_false]
  · have hmod : k % 2 = 1 := Nat.odd_iff.mp ho
    simp only [List.posLt_altLexOrder_odd hmod, ho, true_and, Nat.not_even_iff_odd.mpr ho,
      false_and, false_or]

/-- **Strict alternating-order continued-fraction equivalence** on `ℕ → ℕ`: for sequences with
partial quotients `≥ 1` at indices `i ≥ 1`, `InfiniteWord.InfGenLexLt List.altLexOrder u v` holds
if and only if `GenContFract.infEval u < GenContFract.infEval v`. -/
theorem infGenLexLt_altLexOrder_iff_infEval_lt {u v : ℕ → ℕ}
    (hu : ∀ i, 1 ≤ i → 1 ≤ u i) (hv : ∀ i, 1 ≤ i → 1 ≤ v i) :
    InfiniteWord.InfGenLexLt List.altLexOrder u v ↔
      GenContFract.infEval u < GenContFract.infEval v := by
  classical
  constructor
  · intro hlt
    obtain ⟨n, hpref, hpos⟩ := InfiniteWord.infGenLexLt_iff.mp hlt
    have hpre : ∀ k, k < n → u k = v k := infPrefix_eq_iff_forall_lt.mp hpref
    have hne : u n ≠ v n := List.posLt_ne hpos
    rw [GenContFract.infEval_lt_iff_of_prefix_eq hu hv hpre hne]
    exact posLt_altLexOrder_iff_even_or_odd.mp hpos
  · intro hlt
    have hne_fun : u ≠ v := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hex : ∃ n : ℕ, u n ≠ v n := by
      by_contra hno; push Not at hno; exact hne_fun (funext hno)
    let n := Nat.find hex
    have hpre : ∀ k, k < n → u k = v k := fun k hk ↦ by
      by_contra hne_k; exact Nat.find_min hex hk hne_k
    have hne : u n ≠ v n := Nat.find_spec hex
    have hcmp := (GenContFract.infEval_lt_iff_of_prefix_eq hu hv hpre hne).mp hlt
    exact InfiniteWord.infGenLexLt_iff.mpr
      ⟨n, infPrefix_eq_iff_forall_lt.mpr hpre, posLt_altLexOrder_iff_even_or_odd.mpr hcmp⟩

/-- Injectivity of `GenContFract.infEval` on sequences satisfying `∀ i, 1 ≤ i → 1 ≤ u i`. -/
theorem infEval_injective_on_one_le {u v : ℕ → ℕ}
    (hu : ∀ i, 1 ≤ i → 1 ≤ u i) (hv : ∀ i, 1 ≤ i → 1 ≤ v i)
    (heq : GenContFract.infEval u = GenContFract.infEval v) : u = v := by
  rcases InfiniteWord.infGenLexLt_trichotomy List.altLexOrder u v with hlt | rfl | hgt
  · exact absurd ((infGenLexLt_altLexOrder_iff_infEval_lt hu hv).mp hlt)
      (by rw [heq]; exact lt_irrefl _)
  · rfl
  · exact absurd ((infGenLexLt_altLexOrder_iff_infEval_lt hv hu).mp hgt)
      (by rw [heq]; exact lt_irrefl _)

/-- **Weak alternating-order continued-fraction equivalence** on `ℕ → ℕ`: for sequences with
partial quotients `≥ 1` at indices `i ≥ 1`, `InfiniteWord.InfGenLexLe List.altLexOrder u v` holds
if and only if `GenContFract.infEval u ≤ GenContFract.infEval v`. -/
theorem infGenLexLe_altLexOrder_iff_infEval_le {u v : ℕ → ℕ}
    (hu : ∀ i, 1 ≤ i → 1 ≤ u i) (hv : ∀ i, 1 ≤ i → 1 ≤ v i) :
    InfiniteWord.InfGenLexLe List.altLexOrder u v ↔
      GenContFract.infEval u ≤ GenContFract.infEval v := by
  rw [InfiniteWord.infGenLexLe_iff]
  constructor
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact ((infGenLexLt_altLexOrder_iff_infEval_lt hu hv).mp hlt).le
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ((infGenLexLt_altLexOrder_iff_infEval_lt hu hv).mpr hlt)
    · exact Or.inl (infEval_injective_on_one_le hu hv heq)

private lemma infGenLexLt_altLexOrder_pnat_iff_nat {u v : ℕ → ℕ+} :
    InfiniteWord.InfGenLexLt List.altLexOrder u v ↔
      InfiniteWord.InfGenLexLt List.altLexOrder (fun i ↦ (u i : ℕ)) (fun i ↦ (v i : ℕ)) := by
  rw [InfiniteWord.infGenLexLt_iff, InfiniteWord.infGenLexLt_iff]
  refine exists_congr fun k ↦ and_congr ?_ ?_
  · simp only [infPrefix_eq_iff_forall_lt, PNat.coe_inj]
  · simp only [posLt_altLexOrder_iff_even_or_odd, PNat.coe_lt_coe]

private lemma infGenLexLe_altLexOrder_pnat_iff_nat {u v : ℕ → ℕ+} :
    InfiniteWord.InfGenLexLe List.altLexOrder u v ↔
      InfiniteWord.InfGenLexLe List.altLexOrder (fun i ↦ (u i : ℕ)) (fun i ↦ (v i : ℕ)) := by
  rw [InfiniteWord.infGenLexLe_iff, InfiniteWord.infGenLexLe_iff,
    infGenLexLt_altLexOrder_pnat_iff_nat]
  refine or_congr_left ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun i ↦ ?_⟩
  exact PNat.coe_inj.mp (congrFun h i)

/-- **Strict alternating-order continued-fraction isomorphism on `ℕ → ℕ+`**:
`InfiniteWord.InfGenLexLt List.altLexOrder u v ↔
GenContFract.infEval (fun i ↦ (u i : ℕ)) < GenContFract.infEval (fun i ↦ (v i : ℕ))`. -/
theorem infGenLexLt_altLexOrder_pnat_iff_infEval_lt (u v : ℕ → ℕ+) :
    InfiniteWord.InfGenLexLt List.altLexOrder u v ↔
      GenContFract.infEval (fun i ↦ (u i : ℕ)) < GenContFract.infEval (fun i ↦ (v i : ℕ)) :=
  infGenLexLt_altLexOrder_pnat_iff_nat.trans
    (infGenLexLt_altLexOrder_iff_infEval_lt (fun i _ ↦ (u i).pos) (fun i _ ↦ (v i).pos))

/-- **Weak alternating-order continued-fraction isomorphism on `ℕ → ℕ+`**:
`InfiniteWord.InfGenLexLe List.altLexOrder u v ↔
GenContFract.infEval (fun i ↦ (u i : ℕ)) ≤ GenContFract.infEval (fun i ↦ (v i : ℕ))`. -/
theorem infGenLexLe_altLexOrder_pnat_iff_infEval_le (u v : ℕ → ℕ+) :
    InfiniteWord.InfGenLexLe List.altLexOrder u v ↔
      GenContFract.infEval (fun i ↦ (u i : ℕ)) ≤ GenContFract.infEval (fun i ↦ (v i : ℕ)) :=
  infGenLexLe_altLexOrder_pnat_iff_nat.trans
    (infGenLexLe_altLexOrder_iff_infEval_le (fun i _ ↦ (u i).pos) (fun i _ ↦ (v i).pos))

/-- Injectivity of the continued-fraction map `x ↦ GenContFract.infEval (fun i ↦ (x i : ℕ))` on
`ℕ → ℕ+`. -/
theorem infEval_pnat_injective :
    Function.Injective (fun x : ℕ → ℕ+ ↦ GenContFract.infEval (fun i ↦ (x i : ℕ))) := by
  intro u v heq
  have hle₁ := (infGenLexLe_altLexOrder_pnat_iff_infEval_le u v).mpr heq.le
  have hle₂ := (infGenLexLe_altLexOrder_pnat_iff_infEval_le v u).mpr heq.symm.le
  exact InfiniteWord.infGenLexLe_antisymm hle₁ hle₂

/-- Concrete witness: under `List.altLexOrder`, `[1; 2, 1, 2, ...] < [1; 1, 1, 1, ...]`
corresponds to `GenContFract.infEval` ordering $[1; 2, 1, 2, \dots] < [1; 1, 1, 1, \dots]$. -/
theorem infEval_periodicWord_one_two_lt_one_one :
    let u := List.periodicWord ([1, 2] : List ℕ+) (by decide)
    let v := List.periodicWord ([1, 1] : List ℕ+) (by decide)
    InfiniteWord.InfGenLexLt List.altLexOrder u v ∧
      GenContFract.infEval (fun i ↦ (u i : ℕ)) < GenContFract.infEval (fun i ↦ (v i : ℕ)) := by
  intro u v
  have hlt : InfiniteWord.InfGenLexLt List.altLexOrder u v := by
    refine InfiniteWord.infGenLexLt_iff.mpr ⟨1, rfl, ?_⟩
    rw [List.posLt_altLexOrder_odd (k := 1) (by decide)]
    decide
  exact ⟨hlt, (infGenLexLt_altLexOrder_pnat_iff_infEval_lt u v).mp hlt⟩

end ContinuedFractionOrder

end Papers.arxiv_1905_04746
