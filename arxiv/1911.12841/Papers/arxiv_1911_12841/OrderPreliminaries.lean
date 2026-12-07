module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alberto Del Pia, Dion Gijswijt, Jeff Linderoth,
and Haoran Zhu, "Integer packing sets form a well-quasi-ordering", arXiv:1911.12841 (v3),
https://arxiv.org/abs/1911.12841. Original paper copyright (c) 2019 Alberto Del Pia, Dion Gijswijt,
Jeff Linderoth, and Haoran Zhu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.WellQuasiOrder

/-!
# Order-Theoretic Preliminaries and Well-Quasi-Ordering of Decreasing Sequences

This module formalizes the order-theoretic preliminaries from Section 2 and the well-quasi-ordering
theorem for decreasing sequences from Section 3 of Alberto Del Pia, Dion Gijswijt, Jeff Linderoth,
and Haoran Zhu, *Integer packing sets form a well-quasi-ordering* (`arXiv:1911.12841v3`), under
standard Lean axioms:

1. **Quasi-order equivalence, monotone sequences, and the finite basis property**: mutual domination
   equivalence `Papers.arxiv_1911_12841.QuasiEquiv`, increasing and decreasing sequences
   `Papers.arxiv_1911_12841.IsIncreasingSeq` and `Papers.arxiv_1911_12841.IsDecreasingSeq`, and
   the subset finite-basis predicate `Papers.arxiv_1911_12841.HasFiniteBasisProperty`.
2. **Equivalent characterizations of well-quasi-orders**: equivalence between `WellQuasiOrdered`,
   `Papers.arxiv_1911_12841.HasFiniteBasisProperty`, and existence of strictly monotone increasing
   subsequences (`Papers.arxiv_1911_12841.wellQuasiOrdered_iff_hasFiniteBasisProperty`,
   `Papers.arxiv_1911_12841.wellQuasiOrdered_iff_exists_increasing_subseq`,
   `Papers.arxiv_1911_12841.wqo_tfae`, and
   `Papers.arxiv_1911_12841.wellQuasiOrderedLE_iff_hasFiniteBasisProperty`).
3. **Products, the Gordan–Dickson lemma, and Higman's lemma**: the componentwise product
   quasi-order `Papers.arxiv_1911_12841.ProdQuasiOrder`
   (`Papers.arxiv_1911_12841.wellQuasiOrdered_prodQuasiOrder`), the Gordan–Dickson
   well-quasi-ordering of `Fin n → ℕ` (`Papers.arxiv_1911_12841.gordan_dickson_wqo`), and the
   scattered word quasi-order `Papers.arxiv_1911_12841.WordStarOrder`
   (`Papers.arxiv_1911_12841.wellQuasiOrdered_wordStarOrder`).
4. **Pointwise quasi-ordering of decreasing sequences**: the type
   `Papers.arxiv_1911_12841.DecreasingSeq` of `r`-decreasing sequences ordered pointwise by
   `Papers.arxiv_1911_12841.DecreasingSeqOrder`, stabilization up to
   `Papers.arxiv_1911_12841.QuasiEquiv` (`Papers.arxiv_1911_12841.exists_tail_quasiEquiv`,
   `Papers.arxiv_1911_12841.decreasingSeqTail`), well-quasi-order closure
   (`Papers.arxiv_1911_12841.wellQuasiOrdered_decreasingSeqOrder`), and the bundled
   `WellQuasiOrderedLE` instance for antitone sequences
   (`Papers.arxiv_1911_12841.instWellQuasiOrderedLEAntitone`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_1911_12841`:

- `QuasiEquiv`, `quasiEquiv_def`, `quasiEquiv_iff`, `QuasiEquiv.refl`, `QuasiEquiv.symm`,
  `QuasiEquiv.trans`, `equivalence_quasiEquiv`: mutual domination equivalence relation associated
  with a quasi-order.
- `IsIncreasingSeq`, `isIncreasingSeq_def`, `isIncreasingSeq_iff`, `isIncreasingSeq_iff_succ`:
  increasing infinite sequences with respect to a binary relation and their adjacent-step
  characterization in preorders.
- `IsDecreasingSeq`, `isDecreasingSeq_def`, `isDecreasingSeq_iff`, `isDecreasingSeq_iff_succ`,
  `isDecreasingSeq_le_iff_antitone`: decreasing infinite sequences with respect to a binary
  relation, adjacent-step characterization, and agreement with `Antitone` for `(· ≤ ·)`.
- `HasFiniteBasisProperty`, `hasFiniteBasisProperty_def`, `hasFiniteBasisProperty_iff`,
  `HasFiniteBasisProperty.exists_finset_subset`: finite basis property for subsets under a binary
  relation.
- `wellQuasiOrdered_iff_hasFiniteBasisProperty`, `wellQuasiOrdered_iff_exists_increasing_subseq`,
  `wqo_tfae`, `wellQuasiOrderedLE_iff_hasFiniteBasisProperty`: three-way equivalence characterizing
  well-quasi-orders.
- `ProdQuasiOrder`, `prodQuasiOrder_def`, `prodQuasiOrder_iff`, `instIsPreorderProdQuasiOrder`,
  `wellQuasiOrdered_prodQuasiOrder`, `gordan_dickson_wqo`: product quasi-order closure and the
  Gordan–Dickson lemma on `Fin n → ℕ`.
- `WordStarOrder`, `wordStarOrder_def`, `wordStarOrder_iff`, `wordStarOrder_iff_sublistForall₂`,
  `instIsPreorderWordStarOrder`, `wellQuasiOrdered_wordStarOrder`: strictly monotone index-embedding
  word quasi-order on `List X` and Higman's lemma.
- `DecreasingSeq`, `instCoeFunDecreasingSeq`, `DecreasingSeq.ext`, `DecreasingSeq.isDecreasingSeq`,
  `DecreasingSeqOrder`, `decreasingSeqOrder_def`, `decreasingSeqOrder_iff`,
  `instIsPreorderDecreasingSeqOrder`, `exists_tail_quasiEquiv`, `decreasingSeqTail`,
  `decreasingSeqTail_spec`, `decreasingSeqTail_min`, `decreasingSeqTail_le`,
  `wellQuasiOrdered_decreasingSeqOrder`, `instWellQuasiOrderedLEAntitone`: tail stabilization and
  well-quasi-ordering of decreasing sequences.

## Source correspondence

- `IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 2:
  - Quasi-order equivalence, increasing/decreasing sequences, and finite basis property (lines
    291–296): `QuasiEquiv`, `quasiEquiv_def`, `quasiEquiv_iff`, `QuasiEquiv.refl`,
    `QuasiEquiv.symm`, `QuasiEquiv.trans`, `equivalence_quasiEquiv`, `IsIncreasingSeq`,
    `isIncreasingSeq_def`, `isIncreasingSeq_iff`, `isIncreasingSeq_iff_succ`, `IsDecreasingSeq`,
    `isDecreasingSeq_def`, `isDecreasingSeq_iff`, `isDecreasingSeq_iff_succ`,
    `isDecreasingSeq_le_iff_antitone`, `HasFiniteBasisProperty`, `hasFiniteBasisProperty_def`,
    `hasFiniteBasisProperty_iff`, `HasFiniteBasisProperty.exists_finset_subset`.
  - Lemma 1 (lines 297–304):
    `wellQuasiOrdered_iff_hasFiniteBasisProperty`, `wellQuasiOrdered_iff_exists_increasing_subseq`,
    `wqo_tfae`, `wellQuasiOrderedLE_iff_hasFiniteBasisProperty`.
  - Lemma 2 (product quasi-order, lines 306–311): `ProdQuasiOrder`, `prodQuasiOrder_def`,
    `prodQuasiOrder_iff`, `instIsPreorderProdQuasiOrder`, `wellQuasiOrdered_prodQuasiOrder`.
  - Lemma 3 (Gordan–Dickson, lines 313–316): `gordan_dickson_wqo`.
  - Word quasi-order $X^*$ and Lemma 4 (Higman's lemma, lines 318–321): `WordStarOrder`,
    `wordStarOrder_def`, `wordStarOrder_iff`, `wordStarOrder_iff_sublistForall₂`,
    `instIsPreorderWordStarOrder`, `wellQuasiOrdered_wordStarOrder`.
- `IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 3:
  - Claim 1 and tail index (lines 344–349): `exists_tail_quasiEquiv`, `decreasingSeqTail`,
    `decreasingSeqTail_spec`, `decreasingSeqTail_min`, `decreasingSeqTail_le`.
  - Lemma 5 (lines 337–354): `DecreasingSeq`, `instCoeFunDecreasingSeq`,
    `DecreasingSeq.ext`, `DecreasingSeq.isDecreasingSeq`, `DecreasingSeqOrder`,
    `decreasingSeqOrder_def`, `decreasingSeqOrder_iff`, `instIsPreorderDecreasingSeqOrder`,
    `wellQuasiOrdered_decreasingSeqOrder`, `instWellQuasiOrderedLEAntitone`.
-/

@[expose] public section

namespace Papers.arxiv_1911_12841

section BasicDefinitions

variable {X : Type*}

/-- Mutual domination equivalence `a ∼ b` associated with a binary relation `r` on `X`, holding when
both `r a b` and `r b a` hold. -/
def QuasiEquiv (r : X → X → Prop) (a b : X) : Prop :=
  r a b ∧ r b a

/-- Explicit unfolding formula for `QuasiEquiv`. -/
theorem quasiEquiv_def (r : X → X → Prop) (a b : X) :
    QuasiEquiv r a b ↔ r a b ∧ r b a :=
  Iff.rfl

/-- Simp characterization of `QuasiEquiv`. -/
@[simp, grind =]
theorem quasiEquiv_iff {r : X → X → Prop} {a b : X} :
    QuasiEquiv r a b ↔ r a b ∧ r b a :=
  Iff.rfl

/-- Reflexivity of `QuasiEquiv r` when `r` is reflexive. -/
theorem QuasiEquiv.refl {r : X → X → Prop} [Std.Refl r] (a : X) :
    QuasiEquiv r a a :=
  ⟨refl_of r a, refl_of r a⟩

/-- Symmetry of `QuasiEquiv r` for any binary relation `r`. -/
theorem QuasiEquiv.symm {r : X → X → Prop} {a b : X} (h : QuasiEquiv r a b) :
    QuasiEquiv r b a :=
  ⟨h.2, h.1⟩

/-- Transitivity of `QuasiEquiv r` when `r` is transitive. -/
theorem QuasiEquiv.trans {r : X → X → Prop} [IsTrans X r] {a b c : X}
    (hab : QuasiEquiv r a b) (hbc : QuasiEquiv r b c) :
    QuasiEquiv r a c :=
  ⟨trans_of r hab.1 hbc.1, trans_of r hbc.2 hab.2⟩

/-- When `r` is a preorder relation on `X`, `QuasiEquiv r` is an equivalence relation. -/
theorem equivalence_quasiEquiv {r : X → X → Prop} [IsPreorder X r] :
    Equivalence (QuasiEquiv r) :=
  ⟨QuasiEquiv.refl, QuasiEquiv.symm, QuasiEquiv.trans⟩

/-- An infinite sequence `x : ℕ → X` is increasing with respect to `r` if `r (x i) (x j)` holds
whenever `i ≤ j`. -/
def IsIncreasingSeq (r : X → X → Prop) (x : ℕ → X) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → r (x i) (x j)

/-- Explicit unfolding formula for `IsIncreasingSeq`. -/
theorem isIncreasingSeq_def (r : X → X → Prop) (x : ℕ → X) :
    IsIncreasingSeq r x ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → r (x i) (x j) :=
  Iff.rfl

/-- Simp characterization of `IsIncreasingSeq`. -/
@[simp, grind =]
theorem isIncreasingSeq_iff {r : X → X → Prop} {x : ℕ → X} :
    IsIncreasingSeq r x ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → r (x i) (x j) :=
  Iff.rfl

/-- For a preorder relation `r`, a sequence `x : ℕ → X` satisfies `IsIncreasingSeq r x` if and only
if `r (x i) (x (i + 1))` holds for every `i : ℕ`. -/
theorem isIncreasingSeq_iff_succ {r : X → X → Prop} [IsPreorder X r] {x : ℕ → X} :
    IsIncreasingSeq r x ↔ ∀ i : ℕ, r (x i) (x (i + 1)) := by
  constructor
  · exact fun h i ↦ h (Nat.le_succ i)
  · intro h i j hij
    induction hij with
    | refl => exact refl_of r (x i)
    | @step m _ ih => exact trans_of r ih (h m)

/-- An infinite sequence `x : ℕ → X` is decreasing with respect to `r` if `r (x j) (x i)` holds
whenever `i ≤ j`. -/
def IsDecreasingSeq (r : X → X → Prop) (x : ℕ → X) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → r (x j) (x i)

/-- Explicit unfolding formula for `IsDecreasingSeq`. -/
theorem isDecreasingSeq_def (r : X → X → Prop) (x : ℕ → X) :
    IsDecreasingSeq r x ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → r (x j) (x i) :=
  Iff.rfl

/-- Simp characterization of `IsDecreasingSeq`. -/
@[simp, grind =]
theorem isDecreasingSeq_iff {r : X → X → Prop} {x : ℕ → X} :
    IsDecreasingSeq r x ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → r (x j) (x i) :=
  Iff.rfl

/-- For a preorder relation `r`, a sequence `x : ℕ → X` satisfies `IsDecreasingSeq r x` if and only
if `r (x (i + 1)) (x i)` holds for every `i : ℕ`. -/
theorem isDecreasingSeq_iff_succ {r : X → X → Prop} [IsPreorder X r] {x : ℕ → X} :
    IsDecreasingSeq r x ↔ ∀ i : ℕ, r (x (i + 1)) (x i) := by
  constructor
  · exact fun h i ↦ h (Nat.le_succ i)
  · intro h i j hij
    induction hij with
    | refl => exact refl_of r (x i)
    | @step m _ ih => exact trans_of r (h m) ih

/-- In a preorder, `IsDecreasingSeq (· ≤ ·) x` coincides with `Antitone x`. -/
theorem isDecreasingSeq_le_iff_antitone [Preorder X] {x : ℕ → X} :
    IsDecreasingSeq (· ≤ ·) x ↔ Antitone x :=
  Iff.rfl

/-- A binary relation `r` on `X` has the finite basis property if every subset `S : Set X` contains
a finite subset `B ⊆ S` such that every `x ∈ S` is dominated under `r` by some `b ∈ B`. -/
def HasFiniteBasisProperty (r : X → X → Prop) : Prop :=
  ∀ S : Set X, ∃ B : Set X, B ⊆ S ∧ B.Finite ∧ ∀ x ∈ S, ∃ b ∈ B, r b x

/-- Explicit unfolding formula for `HasFiniteBasisProperty`. -/
theorem hasFiniteBasisProperty_def (r : X → X → Prop) :
    HasFiniteBasisProperty r ↔
      ∀ S : Set X, ∃ B : Set X, B ⊆ S ∧ B.Finite ∧ ∀ x ∈ S, ∃ b ∈ B, r b x :=
  Iff.rfl

/-- Simp characterization of `HasFiniteBasisProperty`. -/
@[simp, grind =]
theorem hasFiniteBasisProperty_iff {r : X → X → Prop} :
    HasFiniteBasisProperty r ↔
      ∀ S : Set X, ∃ B : Set X, B ⊆ S ∧ B.Finite ∧ ∀ x ∈ S, ∃ b ∈ B, r b x :=
  Iff.rfl

/-- Extracting a `Finset` basis `B` inside any subset `S : Set X` from
`HasFiniteBasisProperty r`. -/
theorem HasFiniteBasisProperty.exists_finset_subset {r : X → X → Prop}
    (h : HasFiniteBasisProperty r) (S : Set X) :
    ∃ B : Finset X, (B : Set X) ⊆ S ∧ ∀ x ∈ S, ∃ b ∈ B, r b x := by
  obtain ⟨B, hBS, hBfin, hdom⟩ := h S
  refine ⟨hBfin.toFinset, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hBS
  · simpa only [Set.Finite.mem_toFinset] using hdom

end BasicDefinitions

section WQOCharacterizations

/-- A preorder relation `r` on `X` is well-quasi-ordered if and only if it satisfies the finite
basis property `HasFiniteBasisProperty r`. -/
theorem wellQuasiOrdered_iff_hasFiniteBasisProperty {X : Type*} {r : X → X → Prop}
    [IsPreorder X r] : WellQuasiOrdered r ↔ HasFiniteBasisProperty r := by
  constructor
  · intro hwqo S
    let lt (a b : X) : Prop := r a b ∧ ¬ r b a
    let MinS : Set X := {m ∈ S | ∀ z ∈ S, ¬ lt z m}
    have hex_min (x : X) (hx : x ∈ S) : ∃ m ∈ MinS, r m x := by
      induction x using hwqo.wellFounded.induction with
      | h x ih =>
        by_cases hmin : ∀ z ∈ S, ¬ lt z x
        · exact ⟨x, ⟨hx, hmin⟩, refl_of r x⟩
        · push Not at hmin
          obtain ⟨z, hzS, hzx⟩ := hmin
          obtain ⟨m, hmMin, hmz⟩ := ih z hzx hzS
          exact ⟨m, hmMin, trans_of r hmz hzx.1⟩
    let s : Setoid X := ⟨QuasiEquiv r, equivalence_quasiEquiv⟩
    let QMin : Set (Quotient s) := Quotient.mk s '' MinS
    choose rep hrep_min hrep_eq using fun q : QMin ↦ q.2
    refine ⟨Set.range rep, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (hrep_min q).1
    · refine IsAntichain.finite_of_wellQuasiOrdered ?_ hwqo
      rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hrel
      have hnot_lt : ¬ lt (rep q₁) (rep q₂) := (hrep_min q₂).2 (rep q₁) (hrep_min q₁).1
      have hrev : r (rep q₂) (rep q₁) := by
        by_contra hnot_rev
        exact hnot_lt ⟨hrel, hnot_rev⟩
      have hqeq : Quotient.mk s (rep q₁) = Quotient.mk s (rep q₂) :=
        Quotient.sound ⟨hrel, hrev⟩
      have hsub : q₁ = q₂ := Subtype.ext ((hrep_eq q₁).symm.trans (hqeq.trans (hrep_eq q₂)))
      exact hne (congrArg rep hsub)
    · intro x hx
      obtain ⟨m, hmMin, hmx⟩ := hex_min x hx
      let q : QMin := ⟨Quotient.mk s m, m, hmMin, rfl⟩
      have heqv : QuasiEquiv r (rep q) m := Quotient.exact (hrep_eq q)
      exact ⟨rep q, ⟨q, rfl⟩, trans_of r heqv.1 hmx⟩
  · intro hfb f
    obtain ⟨B, hBsub, hBdom⟩ := hfb.exists_finset_subset (Set.range f)
    choose idx hidx using fun b : B ↦ hBsub b.2
    let K : ℕ := (B.attach.image idx).sup id
    obtain ⟨b, hbB, hrel⟩ := hBdom (f (K + 1)) ⟨K + 1, rfl⟩
    let b' : B := ⟨b, hbB⟩
    have hle : idx b' ≤ K :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_attach B b'))
    refine ⟨idx b', K + 1, Nat.lt_succ_of_le hle, ?_⟩
    rw [hidx b']
    exact hrel

/-- A preorder relation `r` on `X` is well-quasi-ordered if and only if every infinite sequence
`x : ℕ → X` admits a strictly monotone index map `g : ℕ → ℕ` along which `x ∘ g` is `r`-increasing
(`IsIncreasingSeq r (x ∘ g)`). -/
theorem wellQuasiOrdered_iff_exists_increasing_subseq {X : Type*} {r : X → X → Prop}
    [IsPreorder X r] :
    WellQuasiOrdered r ↔ ∀ x : ℕ → X, ∃ g : ℕ → ℕ, StrictMono g ∧ IsIncreasingSeq r (x ∘ g) := by
  rw [wellQuasiOrdered_iff_exists_monotone_subseq]
  constructor
  · intro h x
    obtain ⟨g, hg⟩ := h x
    exact ⟨g, g.strictMono, fun i j hij ↦ hg i j hij⟩
  · intro h x
    obtain ⟨g, hg_mono, hg_inc⟩ := h x
    exact ⟨OrderEmbedding.ofStrictMono g hg_mono, fun i j hij ↦ hg_inc hij⟩

/-- Equivalence of the three characterizations of a well-quasi-ordered preorder relation `r`:
well-quasi-orderedness, the finite basis property, and existence of increasing subsequences. -/
theorem wqo_tfae {X : Type*} (r : X → X → Prop) [IsPreorder X r] :
    List.TFAE
      [WellQuasiOrdered r,
        HasFiniteBasisProperty r,
        ∀ x : ℕ → X, ∃ g : ℕ → ℕ, StrictMono g ∧ IsIncreasingSeq r (x ∘ g)] := by
  refine List.tfae_of_forall (b := WellQuasiOrdered r) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact wellQuasiOrdered_iff_hasFiniteBasisProperty.symm
  · exact wellQuasiOrdered_iff_exists_increasing_subseq.symm

/-- Bundled preorder specialization: `WellQuasiOrderedLE X` holds if and only if `(· ≤ ·)` has the
finite basis property on `X`. -/
theorem wellQuasiOrderedLE_iff_hasFiniteBasisProperty (X : Type*) [Preorder X] :
    WellQuasiOrderedLE X ↔ HasFiniteBasisProperty (· ≤ · : X → X → Prop) :=
  (wellQuasiOrderedLE_def X).trans wellQuasiOrdered_iff_hasFiniteBasisProperty

end WQOCharacterizations

section ProductDicksonAndHigman

/-- Componentwise product relation on `X₁ × X₂` induced by binary relations `r₁` on `X₁` and `r₂`
on `X₂`. -/
def ProdQuasiOrder {X₁ X₂ : Type*} (r₁ : X₁ → X₁ → Prop) (r₂ : X₂ → X₂ → Prop)
    (a b : X₁ × X₂) : Prop :=
  r₁ a.1 b.1 ∧ r₂ a.2 b.2

/-- Explicit unfolding formula for `ProdQuasiOrder`. -/
theorem prodQuasiOrder_def {X₁ X₂ : Type*} (r₁ : X₁ → X₁ → Prop) (r₂ : X₂ → X₂ → Prop)
    (a b : X₁ × X₂) : ProdQuasiOrder r₁ r₂ a b ↔ r₁ a.1 b.1 ∧ r₂ a.2 b.2 :=
  Iff.rfl

/-- Simp characterization of `ProdQuasiOrder`. -/
@[simp, grind =]
theorem prodQuasiOrder_iff {X₁ X₂ : Type*} {r₁ : X₁ → X₁ → Prop} {r₂ : X₂ → X₂ → Prop}
    {a b : X₁ × X₂} : ProdQuasiOrder r₁ r₂ a b ↔ r₁ a.1 b.1 ∧ r₂ a.2 b.2 :=
  Iff.rfl

/-- The product relation `ProdQuasiOrder r₁ r₂` is a preorder relation whenever `r₁` and `r₂` are
preorder relations. -/
instance instIsPreorderProdQuasiOrder {X₁ X₂ : Type*} {r₁ : X₁ → X₁ → Prop}
    {r₂ : X₂ → X₂ → Prop} [IsPreorder X₁ r₁] [IsPreorder X₂ r₂] :
    IsPreorder (X₁ × X₂) (ProdQuasiOrder r₁ r₂) where
  refl a := ⟨refl_of r₁ a.1, refl_of r₂ a.2⟩
  trans _ _ _ hab hbc := ⟨trans_of r₁ hab.1 hbc.1, trans_of r₂ hab.2 hbc.2⟩

/-- The product quasi-order `ProdQuasiOrder r₁ r₂` of two well-quasi-ordered preorders is
well-quasi-ordered. -/
theorem wellQuasiOrdered_prodQuasiOrder {X₁ X₂ : Type*} {r₁ : X₁ → X₁ → Prop}
    {r₂ : X₂ → X₂ → Prop} [IsPreorder X₁ r₁] [IsPreorder X₂ r₂]
    (h₁ : WellQuasiOrdered r₁) (h₂ : WellQuasiOrdered r₂) :
    WellQuasiOrdered (ProdQuasiOrder r₁ r₂) := by
  rw [wellQuasiOrdered_iff_exists_increasing_subseq]
  intro x
  obtain ⟨g₁, hg₁_mono, hg₁_inc⟩ :=
    wellQuasiOrdered_iff_exists_increasing_subseq.mp h₁ (Prod.fst ∘ x)
  obtain ⟨g₂, hg₂_mono, hg₂_inc⟩ :=
    wellQuasiOrdered_iff_exists_increasing_subseq.mp h₂ (Prod.snd ∘ x ∘ g₁)
  exact ⟨g₁ ∘ g₂, hg₁_mono.comp hg₂_mono,
    fun i j hij ↦ ⟨hg₁_inc (hg₂_mono.monotone hij), hg₂_inc hij⟩⟩

/-- **Gordan–Dickson Lemma**: For every `n : ℕ`, the set `Fin n → ℕ` of `n`-tuples of natural
numbers is well-quasi-ordered under componentwise comparison `(· ≤ ·)`. -/
theorem gordan_dickson_wqo (n : ℕ) :
    WellQuasiOrdered (· ≤ · : (Fin n → ℕ) → (Fin n → ℕ) → Prop) :=
  wellQuasiOrdered_le

/-- Scattered word quasi-order `r*` on finite sequences `List X`, holding when there exists a
strictly monotone index map `f : Fin u.length → Fin v.length` with `r (u.get i) (v.get (f i))` for
every position `i`. -/
def WordStarOrder {X : Type*} (r : X → X → Prop) (u v : List X) : Prop :=
  ∃ f : Fin u.length → Fin v.length, StrictMono f ∧ ∀ i : Fin u.length, r (u.get i) (v.get (f i))

/-- Explicit unfolding formula for `WordStarOrder`. -/
theorem wordStarOrder_def {X : Type*} (r : X → X → Prop) (u v : List X) :
    WordStarOrder r u v ↔
      ∃ f : Fin u.length → Fin v.length,
        StrictMono f ∧ ∀ i : Fin u.length, r (u.get i) (v.get (f i)) :=
  Iff.rfl

/-- Simp characterization of `WordStarOrder`. -/
@[simp, grind =]
theorem wordStarOrder_iff {X : Type*} {r : X → X → Prop} {u v : List X} :
    WordStarOrder r u v ↔
      ∃ f : Fin u.length → Fin v.length,
        StrictMono f ∧ ∀ i : Fin u.length, r (u.get i) (v.get (f i)) :=
  Iff.rfl

/-- Equivalence between `WordStarOrder r u v` and `List.SublistForall₂ r u v`. -/
theorem wordStarOrder_iff_sublistForall₂ {X : Type*} {r : X → X → Prop} {u v : List X} :
    WordStarOrder r u v ↔ List.SublistForall₂ r u v := by
  constructor
  · rintro ⟨f, hf_mono, hf_rel⟩
    induction v generalizing u with
    | nil =>
      cases u with
      | nil => exact List.SublistForall₂.nil
      | cons a u => exact Fin.elim0 (f 0)
    | cons b v ih =>
      cases u with
      | nil => exact List.SublistForall₂.nil
      | cons a u =>
        by_cases h0 : (f 0).1 = 0
        · have hab : r a b := by
            have hrel0 := hf_rel 0
            rw [List.get_eq_getElem, List.get_eq_getElem] at hrel0
            simpa [h0] using hrel0
          have hpos (j : Fin u.length) : 0 < (f j.succ).1 := by
            have hlt : (f 0).1 < (f j.succ).1 := hf_mono (Fin.succ_pos j)
            omega
          let f' : Fin u.length → Fin v.length := fun j ↦
            ⟨(f j.succ).1 - 1, by
              have h1 : (f j.succ).1 < v.length + 1 := (f j.succ).2
              have h2 : 0 < (f j.succ).1 := hpos j
              omega⟩
          refine List.SublistForall₂.cons hab (ih f' ?_ ?_)
          · intro j₁ j₂ hj
            change (f j₁.succ).1 - 1 < (f j₂.succ).1 - 1
            have hlt : (f j₁.succ).1 < (f j₂.succ).1 := hf_mono (Fin.succ_lt_succ_iff.mpr hj)
            have h2 : 0 < (f j₁.succ).1 := hpos j₁
            omega
          · intro j
            have hrel := hf_rel j.succ
            have h2 : 0 < (f j.succ).1 := hpos j
            have hget : v.get (f' j) = (b :: v).get (f j.succ) := by
              cases hval : (f j.succ).1 with
              | zero => omega
              | succ k => simp [List.get_eq_getElem, f', hval]
            rw [hget]
            exact hrel
        · have hpos (i : Fin (a :: u).length) : 0 < (f i).1 := by
            have hle : (f 0).1 ≤ (f i).1 := hf_mono.monotone (Fin.zero_le i)
            omega
          let f' : Fin (a :: u).length → Fin v.length := fun i ↦
            ⟨(f i).1 - 1, by
              have h1 : (f i).1 < v.length + 1 := (f i).2
              have h2 : 0 < (f i).1 := hpos i
              omega⟩
          refine List.SublistForall₂.cons_right (ih f' ?_ ?_)
          · intro i₁ i₂ hi
            change (f i₁).1 - 1 < (f i₂).1 - 1
            have hlt : (f i₁).1 < (f i₂).1 := hf_mono hi
            have h2 : 0 < (f i₁).1 := hpos i₁
            omega
          · intro i
            have hrel := hf_rel i
            have h2 : 0 < (f i).1 := hpos i
            have hget : v.get (f' i) = (b :: v).get (f i) := by
              cases hval : (f i).1 with
              | zero => omega
              | succ k => simp [List.get_eq_getElem, f', hval]
            rw [hget]
            exact hrel
  · intro h
    induction h with
    | nil =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | @cons a b l₁ l₂ hab _ ih =>
      rcases ih with ⟨f, hf_mono, hf_rel⟩
      refine ⟨Fin.cases 0 (fun j ↦ (f j).succ), ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl _)) (fun j' _ ↦ Fin.succ_pos _) j
        · refine Fin.cases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.zero_le _)))
            (fun j' hij ↦ Fin.succ_lt_succ_iff.mpr (hf_mono (Fin.succ_lt_succ_iff.mp hij))) j
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · exact hab
        · exact hf_rel i'
    | @cons_right b l₁ l₂ _ ih =>
      rcases ih with ⟨f, hf_mono, hf_rel⟩
      exact ⟨fun i ↦ (f i).succ, fun _ _ hij ↦ Fin.succ_lt_succ_iff.mpr (hf_mono hij),
        fun i ↦ hf_rel i⟩

/-- `WordStarOrder r` is a preorder relation on `List X` whenever `r` is a preorder relation on
`X`. -/
instance instIsPreorderWordStarOrder {X : Type*} {r : X → X → Prop} [IsPreorder X r] :
    IsPreorder (List X) (WordStarOrder r) where
  refl u := ⟨id, strictMono_id, fun i ↦ refl_of r (u.get i)⟩
  trans _ _ _ := by
    rintro ⟨f, hf_mono, hf_rel⟩ ⟨g, hg_mono, hg_rel⟩
    exact ⟨g ∘ f, hg_mono.comp hf_mono, fun i ↦ trans_of r (hf_rel i) (hg_rel (f i))⟩

/-- **Higman's Lemma**: If a preorder relation `r` on `X` is well-quasi-ordered, then the scattered
word quasi-order `WordStarOrder r` on `List X` is well-quasi-ordered. -/
theorem wellQuasiOrdered_wordStarOrder {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) : WellQuasiOrdered (WordStarOrder r) := by
  have hpwo : (Set.univ : Set X).PartiallyWellOrderedOn r := fun f ↦ h fun n ↦ (f n).1
  have hsub := hpwo.partiallyWellOrderedOn_sublistForall₂ r
  intro x
  obtain ⟨m, n, hmn, hrel⟩ := hsub fun k ↦ ⟨x k, fun _ _ ↦ Set.mem_univ _⟩
  exact ⟨m, n, hmn, wordStarOrder_iff_sublistForall₂.mpr hrel⟩

end ProductDicksonAndHigman

section DecreasingSequences

/-- The type of infinite `r`-decreasing sequences `x : ℕ → X` satisfying `IsDecreasingSeq r x`
(`x₀ ≽ x₁ ≽ ⋯`). -/
def DecreasingSeq {X : Type*} (r : X → X → Prop) : Type _ :=
  {x : ℕ → X // IsDecreasingSeq r x}

/-- Coercion of an `r`-decreasing sequence `x : DecreasingSeq r` to its underlying function
`ℕ → X`. -/
instance instCoeFunDecreasingSeq {X : Type*} {r : X → X → Prop} :
    CoeFun (DecreasingSeq r) (fun _ ↦ ℕ → X) :=
  ⟨Subtype.val⟩

/-- Two `r`-decreasing sequences are equal if and only if they agree at every index `i : ℕ`. -/
@[ext]
theorem DecreasingSeq.ext {X : Type*} {r : X → X → Prop} {x y : DecreasingSeq r}
    (h : ∀ i : ℕ, x i = y i) : x = y :=
  Subtype.ext (funext h)

/-- Every `x : DecreasingSeq r` satisfies `IsDecreasingSeq r x`. -/
theorem DecreasingSeq.isDecreasingSeq {X : Type*} {r : X → X → Prop} (x : DecreasingSeq r) :
    IsDecreasingSeq r x :=
  x.2

/-- Pointwise relation on `DecreasingSeq r`, holding when `r (x i) (y i)` holds for every
`i : ℕ`. -/
def DecreasingSeqOrder {X : Type*} (r : X → X → Prop) (x y : DecreasingSeq r) : Prop :=
  ∀ i : ℕ, r (x i) (y i)

/-- Explicit unfolding formula for `DecreasingSeqOrder`. -/
theorem decreasingSeqOrder_def {X : Type*} (r : X → X → Prop) (x y : DecreasingSeq r) :
    DecreasingSeqOrder r x y ↔ ∀ i : ℕ, r (x i) (y i) :=
  Iff.rfl

/-- Simp characterization of `DecreasingSeqOrder`. -/
@[simp, grind =]
theorem decreasingSeqOrder_iff {X : Type*} {r : X → X → Prop} {x y : DecreasingSeq r} :
    DecreasingSeqOrder r x y ↔ ∀ i : ℕ, r (x i) (y i) :=
  Iff.rfl

/-- `DecreasingSeqOrder r` is a preorder relation on `DecreasingSeq r` whenever `r` is a preorder
relation on `X`. -/
instance instIsPreorderDecreasingSeqOrder {X : Type*} {r : X → X → Prop} [IsPreorder X r] :
    IsPreorder (DecreasingSeq r) (DecreasingSeqOrder r) where
  refl x i := refl_of r (x i)
  trans _ _ _ hxy hyz i := trans_of r (hxy i) (hyz i)

/-- In a well-quasi-ordered preorder `(X, r)`, every `r`-decreasing sequence `x : DecreasingSeq r`
stabilizes up to `QuasiEquiv r` from some index `k : ℕ` onward. -/
theorem exists_tail_quasiEquiv {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) (x : DecreasingSeq r) :
    ∃ k : ℕ, ∀ ⦃ℓ : ℕ⦄, k ≤ ℓ → QuasiEquiv r (x k) (x ℓ) := by
  obtain ⟨B, hBsub, hBdom⟩ :=
    (wellQuasiOrdered_iff_hasFiniteBasisProperty.mp h).exists_finset_subset (Set.range x)
  choose idx hidx using fun b : B ↦ hBsub b.2
  let k : ℕ := (B.attach.image idx).sup id
  refine ⟨k, fun ℓ hkℓ ↦ ⟨?_, x.isDecreasingSeq hkℓ⟩⟩
  obtain ⟨b, hbB, hbx⟩ := hBdom (x ℓ) ⟨ℓ, rfl⟩
  let b' : B := ⟨b, hbB⟩
  have hle : idx b' ≤ k :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem idx (Finset.mem_attach B b'))
  have hkb : r (x k) (x (idx b')) := x.isDecreasingSeq hle
  rw [hidx b'] at hkb
  exact trans_of r hkb hbx

/-- The tail index of an `r`-decreasing sequence `x : DecreasingSeq r` in a well-quasi-ordered
preorder `(X, r)`, defined as the smallest `k : ℕ` such that `QuasiEquiv r (x k) (x ℓ)` holds for
all `ℓ ≥ k`. -/
noncomputable def decreasingSeqTail {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) (x : DecreasingSeq r) : ℕ := by
  classical
  exact Nat.find (exists_tail_quasiEquiv h x)

/-- Beyond `decreasingSeqTail h x`, all terms of `x` are `QuasiEquiv r`-equivalent to
`x (decreasingSeqTail h x)`. -/
theorem decreasingSeqTail_spec {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) (x : DecreasingSeq r) {ℓ : ℕ}
    (hℓ : decreasingSeqTail h x ≤ ℓ) :
    QuasiEquiv r (x (decreasingSeqTail h x)) (x ℓ) := by
  classical
  rw [decreasingSeqTail] at hℓ ⊢
  exact Nat.find_spec (exists_tail_quasiEquiv h x) hℓ

/-- Minimality of `decreasingSeqTail h x`: no strictly smaller index `m` stabilizes `x` up to
`QuasiEquiv r`. -/
theorem decreasingSeqTail_min {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) (x : DecreasingSeq r) {m : ℕ}
    (hm : m < decreasingSeqTail h x) :
    ¬ ∀ ⦃ℓ : ℕ⦄, m ≤ ℓ → QuasiEquiv r (x m) (x ℓ) := by
  classical
  rw [decreasingSeqTail] at hm
  exact Nat.find_min (exists_tail_quasiEquiv h x) hm

/-- Upper-bound characterization of `decreasingSeqTail h x`: if `x` stabilizes up to `QuasiEquiv r`
from `m` onward, then `decreasingSeqTail h x ≤ m`. -/
theorem decreasingSeqTail_le {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) (x : DecreasingSeq r) {m : ℕ}
    (hm : ∀ ⦃ℓ : ℕ⦄, m ≤ ℓ → QuasiEquiv r (x m) (x ℓ)) :
    decreasingSeqTail h x ≤ m := by
  classical
  rw [decreasingSeqTail]
  exact Nat.find_min' (exists_tail_quasiEquiv h x) hm

private lemma nat_le_of_strictMono_fin {k l : ℕ} {f : Fin k → Fin l} (hf : StrictMono f) :
    ∀ (i : ℕ) (hi : i < k), i ≤ (f ⟨i, hi⟩).1
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have hi' : i < k := Nat.lt_of_succ_lt hi
    have ih : i ≤ (f ⟨i, hi'⟩).1 := nat_le_of_strictMono_fin hf i hi'
    have hlt : (f ⟨i, hi'⟩).1 < (f ⟨i + 1, hi⟩).1 := hf (Nat.lt_succ_self i)
    omega

private theorem wellQuasiOrdered_pullback {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (hs : WellQuasiOrdered s) (φ : α → β) (hφ : ∀ a₁ a₂, s (φ a₁) (φ a₂) → r a₁ a₂) :
    WellQuasiOrdered r := fun f ↦
  let ⟨m, n, hmn, hrel⟩ := hs (φ ∘ f)
  ⟨m, n, hmn, hφ _ _ hrel⟩

/-- If `(X, r)` is a well-quasi-ordered preorder, then `DecreasingSeq r` is well-quasi-ordered under
the pointwise relation `DecreasingSeqOrder r`. -/
theorem wellQuasiOrdered_decreasingSeqOrder {X : Type*} {r : X → X → Prop} [IsPreorder X r]
    (h : WellQuasiOrdered r) : WellQuasiOrdered (DecreasingSeqOrder r) := by
  let φ (x : DecreasingSeq r) : List X × X :=
    (List.ofFn (fun i : Fin (decreasingSeqTail h x) ↦ x i), x (decreasingSeqTail h x))
  have hwqo_prod : WellQuasiOrdered (ProdQuasiOrder (WordStarOrder r) r) :=
    wellQuasiOrdered_prodQuasiOrder (wellQuasiOrdered_wordStarOrder h) h
  refine wellQuasiOrdered_pullback hwqo_prod φ fun x y hφ i ↦ ?_
  let k : ℕ := decreasingSeqTail h x
  let l : ℕ := decreasingSeqTail h y
  dsimp only [φ] at hφ
  rcases hφ with ⟨⟨f₀, hf₀_mono, hf₀_rel⟩, htail⟩
  let f (j : Fin k) : Fin l :=
    (f₀ (j.cast List.length_ofFn.symm)).cast List.length_ofFn
  have hf_mono : StrictMono f := fun a b hab ↦ by
    simpa only [f, Fin.lt_def, Fin.val_cast] using
      hf₀_mono (by simpa only [Fin.lt_def, Fin.val_cast] using hab)
  have hf_rel (j : Fin k) : r (x j) (y (f j)) := by
    simpa only [f, k, l, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] using
      hf₀_rel (j.cast List.length_ofFn.symm)
  by_cases hi : i < k
  · have hle : i ≤ (f ⟨i, hi⟩).1 := nat_le_of_strictMono_fin hf_mono i hi
    exact trans_of r (hf_rel ⟨i, hi⟩) (y.isDecreasingSeq hle)
  · have hki : k ≤ i := Nat.le_of_not_lt hi
    have hyl_yi : r (y l) (y i) := by
      rcases le_total i l with hil | hli
      · exact y.isDecreasingSeq hil
      · exact (decreasingSeqTail_spec h y hli).1
    exact trans_of r (x.isDecreasingSeq hki) (trans_of r htail hyl_yi)

/-- For any well-quasi-ordered preorder `X`, the subtype `{x : ℕ → X // Antitone x}` of antitone
sequences is well-quasi-ordered under the pointwise order `≤`. -/
instance instWellQuasiOrderedLEAntitone {X : Type*} [Preorder X] [WellQuasiOrderedLE X] :
    WellQuasiOrderedLE {x : ℕ → X // Antitone x} :=
  ⟨wellQuasiOrdered_pullback
    (wellQuasiOrdered_decreasingSeqOrder (r := (· ≤ · : X → X → Prop)) wellQuasiOrdered_le)
    (fun x ↦ ⟨x.1, isDecreasingSeq_le_iff_antitone.mpr x.2⟩) fun _ _ h i ↦ h i⟩

end DecreasingSequences

end Papers.arxiv_1911_12841
