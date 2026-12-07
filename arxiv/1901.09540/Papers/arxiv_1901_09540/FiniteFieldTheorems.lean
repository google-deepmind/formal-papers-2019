module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Proof of a Conjecture of
   Wiegold for nilpotent Lie algebras", arXiv:1901.09540, https://arxiv.org/abs/1901.09540v2.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_09540.Defs
public import Papers.arxiv_1901_09540.Nilpotent
public import Papers.arxiv_1901_09540.MainLemmas
public import Papers.arxiv_1901_09540.FiniteReduction

/-!
# Finite-Field Theorems (Theorem 5.1, Theorem 1.3, and Remark 5.1)

Formalization of Section 5 (Theorem 5.1, Theorem 1.3, and Remark 5.1) of Alexander Skutin's
*Proof of a Conjecture of Wiegold for nilpotent Lie algebras* (`arXiv:1901.09540`).

## Main declarations

- `Papers.arxiv_1901_09540.finrank_derivedSeries_le_of_card_covering_and_gen`: finite-dimensional
  inductive core of Theorem 5.1.
- `Papers.arxiv_1901_09540.derivedDim_le_of_card_covering_and_gen`: **Theorem 5.1** for
  arbitrary nilpotent Lie algebras over a finite field `F` (with properness of the covering
  subalgebras explicitly included; see `README.md#formalization-notes`).
- `Papers.arxiv_1901_09540.not_covering_two_codim_ge_two_of_fintype_card_eq_two`: **Theorem 1.3**
  for nilpotent Lie algebras over `𝔽₂`.
- `Papers.arxiv_1901_09540.not_covering_card_sub_one_of_theorem_five_one`: **Remark 5.1**,
  deducing Theorem 1.2 (`|F| ≠ 2`) directly from Theorem 5.1.

## Source correspondence

- `main.tex`, Section 1 Theorem 1.3 (lines 75–79) and Section 5
  Theorem 5.1 (lines 149–173), Proof of Theorem 1.3 (lines 175–178), and Remark 5.1
  (lines 179–183).

## Formalization Notes

- Theorem 5.1 in `main.tex` (line 155) states "can be covered by
  `|F|` subalgebras of `g`", omitting "proper" (which is immediately assumed in the proof at line
  167: "Let the proper subalgebras `h_1, ..., h_{|F|}`"). Here `∀ i, H i ≠ ⊤` is included
  explicitly; see `README.md#formalization-notes` and
  `Papers/arxiv_1901_09540/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_1901_09540

section FiniteFieldHelpers

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

private theorem tri_arith_step_two (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1) - 1) * ((n - 1) - 2) / 2 + (n - 1) + 1 = (n - 1) * (n - 2) / 2 + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · cases r with
    | zero => simp
    | succ s =>
        have h1 : 2 + (s + 1 + (s + 1)) - 1 = 2 * s + 3 := by omega
        have h2 : 2 + (s + 1 + (s + 1)) - 2 = 2 * s + 2 := by omega
        have h3 : 2 * s + 3 - 1 = 2 * s + 2 := by omega
        have h4 : 2 * s + 3 - 2 = 2 * s + 1 := by omega
        rw [h1, h2, h3, h4]
        have ha : (2 * s + 2) * (2 * s + 1) / 2 = (s + 1) * (2 * s + 1) := by
          have : (2 * s + 2) * (2 * s + 1) = 2 * ((s + 1) * (2 * s + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        have hb : (2 * s + 3) * (2 * s + 2) / 2 = (2 * s + 3) * (s + 1) := by
          have : (2 * s + 3) * (2 * s + 2) = 2 * ((2 * s + 3) * (s + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [ha, hb]
        ring
  · have h1 : 2 + (2 * r + 1) - 1 = 2 * r + 2 := by omega
    have h2 : 2 + (2 * r + 1) - 2 = 2 * r + 1 := by omega
    have h3 : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have h4 : 2 * r + 2 - 2 = 2 * r := by omega
    rw [h1, h2, h3, h4]
    have ha : (2 * r + 1) * (2 * r) / 2 = (2 * r + 1) * r := by
      have : (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    have hb : (2 * r + 2) * (2 * r + 1) / 2 = (r + 1) * (2 * r + 1) := by
      have : (2 * r + 2) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    rw [ha, hb]
    ring

private theorem tri_arith_step_ge_two (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1) - 1) * ((n - 1) - 2) / 2 + (n - 2) = (n - 1) * (n - 2) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · cases r with
    | zero => simp
    | succ s =>
        have h1 : 2 + (s + 1 + (s + 1)) - 1 = 2 * s + 3 := by omega
        have h2 : 2 + (s + 1 + (s + 1)) - 2 = 2 * s + 2 := by omega
        have h3 : 2 * s + 3 - 1 = 2 * s + 2 := by omega
        have h4 : 2 * s + 3 - 2 = 2 * s + 1 := by omega
        rw [h1, h2, h3, h4]
        have ha : (2 * s + 2) * (2 * s + 1) / 2 = (s + 1) * (2 * s + 1) := by
          have : (2 * s + 2) * (2 * s + 1) = 2 * ((s + 1) * (2 * s + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        have hb : (2 * s + 3) * (2 * s + 2) / 2 = (2 * s + 3) * (s + 1) := by
          have : (2 * s + 3) * (2 * s + 2) = 2 * ((2 * s + 3) * (s + 1)) := by ring
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [ha, hb]
        ring
  · have h1 : 2 + (2 * r + 1) - 1 = 2 * r + 2 := by omega
    have h2 : 2 + (2 * r + 1) - 2 = 2 * r + 1 := by omega
    have h3 : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have h4 : 2 * r + 2 - 2 = 2 * r := by omega
    rw [h1, h2, h3, h4]
    have ha : (2 * r + 1) * (2 * r) / 2 = (2 * r + 1) * r := by
      have : (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    have hb : (2 * r + 2) * (2 * r + 1) / 2 = (r + 1) * (2 * r + 1) := by
      have : (2 * r + 2) * (2 * r + 1) = 2 * ((r + 1) * (2 * r + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    rw [ha, hb]
    ring

private theorem exists_span_eq_top_of_finrank_eq_one' {V : Type*}
    [AddCommGroup V] [Module F V] (h : Module.finrank F V = 1) :
    ∃ v : V, ∀ w : V, ∃ r : F, r • v = w := by
  have hfin : FiniteDimensional F V :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F V)
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F V)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hspan : (F ∙ v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans h.symm)
  refine ⟨v, fun w => ?_⟩
  have hm : w ∈ (F ∙ v) := by rw [hspan]; trivial
  exact Submodule.mem_span_singleton.mp hm

private theorem isLieAbelian_of_center_codim_le_one [FiniteDimensional F g]
    (hcodim : Module.finrank F (g ⧸ (LieAlgebra.center F g).toSubmodule) ≤ 1) :
    IsLieAbelian g := by
  let Z := LieAlgebra.center F g
  have hcodim' : Module.finrank F (g ⧸ Z.toSubmodule) ≤ 1 := hcodim
  rcases Nat.eq_zero_or_pos (Module.finrank F (g ⧸ Z.toSubmodule)) with h0 | hpos
  · have hsub : Subsingleton (g ⧸ Z.toSubmodule) := Module.finrank_zero_iff.mp h0
    have htop := (Submodule.Quotient.subsingleton_iff (p := Z.toSubmodule)).mp hsub
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ Z := by
      have : x ∈ (⊤ : Submodule F g) := trivial
      rwa [← htop] at this
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule (R := F) (L := g) (M := g) x).mp hx y,
      neg_zero]
  · have h1 : Module.finrank F (g ⧸ Z.toSubmodule) = 1 := by omega
    obtain ⟨v, hv⟩ := exists_span_eq_top_of_finrank_eq_one' h1
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective Z.toSubmodule v
    refine ⟨fun x y => ?_⟩
    obtain ⟨rx, hrx⟩ := hv (Submodule.Quotient.mk x)
    obtain ⟨ry, hry⟩ := hv (Submodule.Quotient.mk y)
    have hzx : x - rx • e ∈ Z := by
      change x - rx • e ∈ Z.toSubmodule
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, hrx, sub_self]
    have hzy : y - ry • e ∈ Z := by
      change y - ry • e ∈ Z.toSubmodule
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, hry, sub_self]
    have hx_eq : x = rx • e + (x - rx • e) := by abel
    have hy_eq : y = ry • e + (y - ry • e) := by abel
    have hcx : ∀ w : g, ⁅x - rx • e, w⁆ = 0 := fun w => by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule (R := F) (L := g) (M := g)
        (x - rx • e)).mp hzx w, neg_zero]
    have hcy : ∀ w : g, ⁅w, y - ry • e⁆ = 0 := fun w =>
      (LieModule.mem_maxTrivSubmodule (R := F) (L := g) (M := g) (y - ry • e)).mp hzy w
    rw [hx_eq, hy_eq]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hcx, hcy, smul_zero, add_zero]

private theorem isNilpotent_subalgebra [LieRing.IsNilpotent g] (g₀ : LieSubalgebra F g) :
    LieRing.IsNilpotent g₀ := by
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent (R := ℤ) (L := g) (M := g)
  refine LieModule.IsNilpotent.mk (R := ℤ) (L := g₀) (M := g₀) (k := k) ?_
  have hle : ∀ m (z : g₀), z ∈ LieModule.lowerCentralSeries ℤ g₀ g₀ m →
      (z : g) ∈ LieModule.lowerCentralSeries ℤ g g m := by
    intro m
    induction m with
    | zero => intro z _; exact trivial
    | succ m ih =>
      let P : LieSubmodule ℤ g₀ g₀ :=
        { carrier := {z : g₀ | (z : g) ∈ LieModule.lowerCentralSeries ℤ g g (m + 1)}
          zero_mem' := (LieModule.lowerCentralSeries ℤ g g (m + 1)).zero_mem
          add_mem' := fun hx hy => (LieModule.lowerCentralSeries ℤ g g (m + 1)).add_mem hx hy
          smul_mem' := fun {r _} hx => (LieModule.lowerCentralSeries ℤ g g (m + 1)).smul_mem r hx
          lie_mem := fun {x _} hy =>
            (LieModule.lowerCentralSeries ℤ g g (m + 1)).lie_mem (x := (x : g)) hy }
      have hsub : LieModule.lowerCentralSeries ℤ g₀ g₀ (m + 1) ≤ P := by
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
        intro a _ b hb
        change ⁅(a : g), (b : g)⁆ ∈ LieModule.lowerCentralSeries ℤ g g (m + 1)
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (trivial : (a : g) ∈ ⊤) (ih b hb)
      exact fun z hz => hsub hz
  rw [eq_bot_iff]
  intro z hz
  have hmem := hle k z hz
  rw [hk, LieSubmodule.mem_bot] at hmem
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext hmem

private theorem finBreadth_subalgebra_eq (H : LieSubalgebra F g) [FiniteDimensional F H] (x : H) :
    finBreadth F x = finBreadthIn H (x : g) := by
  rw [finBreadth_eq_finrank_range, finBreadthIn_eq_finrank_range]
  have hle : (LinearMap.range (LieAlgebra.ad F H x : H →ₗ[F] H)).map H.incl.toLinearMap ≤
      LinearMap.range (adIn H (x : g)) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨y, ?_⟩
    rw [adIn_apply]
    rfl
  have hge : LinearMap.range (adIn H (x : g)) ≤
      (LinearMap.range (LieAlgebra.ad F H x : H →ₗ[F] H)).map H.incl.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    refine ⟨⁅x, y⁆, ⟨y, rfl⟩, ?_⟩
    rw [adIn_apply]
    rfl
  have heq_sub := le_antisymm hle hge
  have heq := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective H.incl.toLinearMap Subtype.coe_injective
      (LinearMap.range (LieAlgebra.ad F H x : H →ₗ[F] H)))
  rw [heq, heq_sub]

private def lieIdealEquivToLieSubalgebra (I : LieIdeal F g) : I ≃ₗ⁅F⁆ I.toLieSubalgebra where
  toFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finBreadth_ideal_eq (I : LieIdeal F g) [FiniteDimensional F I] (x : I) :
    finBreadth F x = finBreadthIn I.toLieSubalgebra (x : g) := by
  let e := lieIdealEquivToLieSubalgebra I
  let _inst : FiniteDimensional F I.toLieSubalgebra :=
    LinearEquiv.finiteDimensional e.toLinearEquiv
  have hsub : finBreadth F (e x) = finBreadthIn I.toLieSubalgebra (x : g) :=
    finBreadth_subalgebra_eq I.toLieSubalgebra (e x)
  rw [← hsub, finBreadth_eq_finrank_range, finBreadth_eq_finrank_range]
  have hmap : (LinearMap.range (LieAlgebra.ad F I x : I →ₗ[F] I)).map e.toLinearEquiv.toLinearMap =
      LinearMap.range (LieAlgebra.ad F I.toLieSubalgebra (e x) :
        I.toLieSubalgebra →ₗ[F] I.toLieSubalgebra) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨e z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⁅x, e.symm z⁆, ⟨e.symm z, rfl⟩, rfl⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

private theorem finBreadth_ideal_le (I : LieIdeal F g) [FiniteDimensional F I]
    [FiniteDimensional F g] (x : I) :
    finBreadth F x ≤ finBreadth F (x : g) := by
  rw [finBreadth_ideal_eq I x]
  exact finBreadthIn_le_finBreadth I.toLieSubalgebra (x : g)

private theorem breadth_subalgebra_le {g₀ : LieSubalgebra F g} [FiniteDimensional F g₀] (x : g₀) :
    breadth F x ≤ breadth F (x : g) := by
  calc
    breadth F x = (finBreadth F x : ℕ∞) := breadth_eq_finBreadth x
    _ = (finBreadthIn g₀ (x : g) : ℕ∞) := by rw [finBreadth_subalgebra_eq g₀ x]
    _ = breadthIn g₀ (x : g) := (breadthIn_eq_finBreadthIn g₀ (x : g)).symm
    _ ≤ breadth F (x : g) := breadthIn_le_breadth g₀ (x : g)

private def idealOfQuotientSubmodule' (D : LieIdeal F g) (W : Submodule F (g ⧸ D.toSubmodule))
    (hD : LieAlgebra.derivedSeries F g 1 ≤ D) : LieIdeal F g where
  toSubmodule := W.comap (Submodule.mkQ D.toSubmodule)
  lie_mem {x y} _ := by
    change Submodule.mkQ D.toSubmodule ⁅x, y⁆ ∈ W
    have hmem : ⁅x, y⁆ ∈ D := by
      apply hD
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
    exact W.zero_mem

private theorem codim_idealOfQuotientSubmodule' (D : LieIdeal F g)
    (W : Submodule F (g ⧸ D.toSubmodule)) (hD : LieAlgebra.derivedSeries F g 1 ≤ D) :
    Module.finrank F (g ⧸ (idealOfQuotientSubmodule' D W hD).toSubmodule) =
      Module.finrank F ((g ⧸ D.toSubmodule) ⧸ W) := by
  let f : g →ₗ[F] ((g ⧸ D.toSubmodule) ⧸ W) :=
    (Submodule.mkQ W).comp (Submodule.mkQ D.toSubmodule)
  have hker : LinearMap.ker f = (idealOfQuotientSubmodule' D W hD).toSubmodule := by
    ext x
    simp [f, idealOfQuotientSubmodule']
  have hsurj : Function.Surjective f :=
    (Submodule.mkQ_surjective W).comp (Submodule.mkQ_surjective D.toSubmodule)
  rw [← hker]
  exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective f hsurj)

/-- Pencil lemma for `|F|` codimension-`1` ideals over any finite field `F` (including `𝔽₂`). -/
private theorem exists_codim_one_ideal_pencil_of_card_eq [FiniteDimensional F g]
    [LieRing.IsNilpotent g] [Fintype F] (h : ¬ IsLieAbelian g)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Fintype.card F)
    (H : ι → LieIdeal F g) (hcodim : ∀ i, Module.finrank F (g ⧸ (H i).toSubmodule) = 1) :
    ∃ (H' : ι → LieIdeal F g) (i₁ i₂ : ι) (I : LieIdeal F g),
      (∀ i, Module.finrank F (g ⧸ (H' i).toSubmodule) = 1) ∧
      (⋃ i, (H i : Set g)) ⊆ (⋃ i, (H' i : Set g)) ∧
      H' i₁ ≠ H' i₂ ∧
      Module.finrank F (g ⧸ I.toSubmodule) = 1 ∧
      (∀ i, I ≠ H' i) ∧
      I ⊓ H' i₁ = H' i₁ ⊓ H' i₂ ∧
      I ⊓ H' i₂ = H' i₁ ⊓ H' i₂ := by
  classical
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨i₁, i₂, hi₁₂⟩ := (Fintype.one_lt_card_iff (α := ι)).mp (by omega)
  let D := LieAlgebra.derivedSeries F g 1
  have hD_le : ∀ J : LieIdeal F g, Module.finrank F (g ⧸ J.toSubmodule) = 1 → D ≤ J := by
    intro J hJ
    have hab : IsLieAbelian (g ⧸ J) := by
      obtain ⟨v, hv⟩ := exists_span_eq_top_of_finrank_eq_one' hJ
      refine ⟨fun a b => ?_⟩
      obtain ⟨ra, rfl⟩ := hv a
      obtain ⟨rb, rfl⟩ := hv b
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    change LieAlgebra.derivedSeries F g 1 ≤ J
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [← LieIdeal.mkQ_eq_zero, LieHom.map_lie]
    exact trivial_lie_zero (g ⧸ J) (g ⧸ J) _ _
  have hex_second : ∃ J₂ : LieIdeal F g,
      Module.finrank F (g ⧸ J₂.toSubmodule) = 1 ∧ J₂ ≠ H i₁ := by
    by_cases hdiff : H i₂ ≠ H i₁
    · exact ⟨H i₂, hcodim i₂, hdiff⟩
    · push Not at hdiff
      have h2 := two_le_finrank_quotient_derivedSeries (F := F) (g := g) h
      let Q := g ⧸ D.toSubmodule
      let b := Module.Basis.ofVectorSpace F Q
      have hcard_b : 2 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex F Q) := by
        rw [← Module.finrank_eq_card_basis b]
        exact h2
      obtain ⟨a₁, a₂, ha₁₂⟩ := (Fintype.one_lt_card_iff
        (α := Module.Basis.ofVectorSpaceIndex F Q)).mp (by omega)
      let W₁ : Submodule F Q := LinearMap.ker (b.coord a₁)
      let W₂ : Submodule F Q := LinearMap.ker (b.coord a₂)
      have hW₁_codim : Module.finrank F (Q ⧸ W₁) = 1 := by
        have hsurj : Function.Surjective (b.coord a₁) := fun r => ⟨r • b a₁, by simp⟩
        simpa [W₁] using LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective _ hsurj)
      have hW₂_codim : Module.finrank F (Q ⧸ W₂) = 1 := by
        have hsurj : Function.Surjective (b.coord a₂) := fun r => ⟨r • b a₂, by simp⟩
        simpa [W₂] using LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective _ hsurj)
      let J₁ := idealOfQuotientSubmodule' D W₁ le_rfl
      let J₂ := idealOfQuotientSubmodule' D W₂ le_rfl
      have hJ₁₂ : J₁ ≠ J₂ := by
        intro heq
        have hmem : b a₂ ∈ W₁ := by
          simp [W₁, LinearMap.mem_ker, b.coord_apply, ha₁₂]
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective D.toSubmodule (b a₂)
        have hy_J₁ : y ∈ J₁.toSubmodule := by
          change Submodule.mkQ D.toSubmodule y ∈ W₁
          rw [Submodule.mkQ_apply, hy]
          exact hmem
        have hy_J₂ : y ∈ J₂.toSubmodule := by rw [← heq]; exact hy_J₁
        change Submodule.mkQ D.toSubmodule y ∈ W₂ at hy_J₂
        rw [Submodule.mkQ_apply, hy] at hy_J₂
        simp [W₂, LinearMap.mem_ker] at hy_J₂
      by_cases hJ₁H : J₁ ≠ H i₁
      · exact ⟨J₁, (codim_idealOfQuotientSubmodule' D W₁ le_rfl).trans hW₁_codim, hJ₁H⟩
      · push Not at hJ₁H
        exact ⟨J₂, (codim_idealOfQuotientSubmodule' D W₂ le_rfl).trans hW₂_codim,
          fun heq => hJ₁₂ (hJ₁H.trans heq.symm)⟩
  have hex_H' : ∃ (H' : ι → LieIdeal F g),
      (∀ i, Module.finrank F (g ⧸ (H' i).toSubmodule) = 1) ∧
      (⋃ i, (H i : Set g)) ⊆ (⋃ i, (H' i : Set g)) ∧
      H' i₁ ≠ H' i₂ := by
    by_cases hdiff : H i₂ ≠ H i₁
    · exact ⟨H, hcodim, Set.Subset.rfl, hdiff.symm⟩
    · push Not at hdiff
      obtain ⟨J₂, hJ₂_codim, hJ₂_ne⟩ := hex_second
      let H' : ι → LieIdeal F g := Function.update H i₂ J₂
      refine ⟨H', fun i => ?_, fun x hx => ?_, ?_⟩
      · by_cases hi : i = i₂
        · subst hi
          have hup : H' i = J₂ := Function.update_self i J₂ H
          exact hup ▸ hJ₂_codim
        · have hup : H' i = H i := Function.update_of_ne hi J₂ H
          exact hup ▸ hcodim i
      · rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        by_cases hi : i = i₂
        · subst hi
          rw [hdiff] at hxi
          have hup : H' i₁ = H i₁ := Function.update_of_ne hi₁₂ J₂ H
          exact Set.mem_iUnion.mpr ⟨i₁, hup ▸ hxi⟩
        · have hup : H' i = H i := Function.update_of_ne hi J₂ H
          exact Set.mem_iUnion.mpr ⟨i, hup ▸ hxi⟩
      · have hup₁ : H' i₁ = H i₁ := Function.update_of_ne hi₁₂ J₂ H
        have hup₂ : H' i₂ = J₂ := Function.update_self i₂ J₂ H
        rw [hup₁, hup₂]
        exact hJ₂_ne.symm
  obtain ⟨H', hH'_codim, hH'_cov, hH'_ne⟩ := hex_H'
  let M : LieIdeal F g := H' i₁ ⊓ H' i₂
  have hD_le_M : D ≤ M := le_inf (hD_le _ (hH'_codim i₁)) (hD_le _ (hH'_codim i₂))
  let S₁₂ : Submodule F g := (H' i₁).toSubmodule ⊔ (H' i₂).toSubmodule
  have hsup_top : S₁₂ = ⊤ := by
    by_contra hne
    have hq_sup : 1 ≤ Module.finrank F (g ⧸ S₁₂) := by
      by_contra h0
      have hz : Module.finrank F (g ⧸ S₁₂) = 0 := by omega
      have hsub : Subsingleton (g ⧸ S₁₂) := Module.finrank_zero_iff.mp hz
      exact hne ((Submodule.Quotient.subsingleton_iff (p := S₁₂)).mp hsub)
    have hq1 := Submodule.finrank_quotient_add_finrank (H' i₁).toSubmodule
    have hqsup := Submodule.finrank_quotient_add_finrank S₁₂
    have hq1_val := hH'_codim i₁
    have hle_fin : Module.finrank F (H' i₁).toSubmodule ≤ Module.finrank F S₁₂ :=
      Submodule.finrank_mono (le_sup_left : (H' i₁).toSubmodule ≤ S₁₂)
    have heq_sub : (H' i₁).toSubmodule = S₁₂ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
    have h2_le_1 : (H' i₂).toSubmodule ≤ (H' i₁).toSubmodule := by
      rw [heq_sub]; exact le_sup_right
    have hq2 := Submodule.finrank_quotient_add_finrank (H' i₂).toSubmodule
    have hq2_val := hH'_codim i₂
    have heq_12 : (H' i₂).toSubmodule = (H' i₁).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq h2_le_1 (by omega)
    exact hH'_ne (LieSubmodule.toSubmodule_injective heq_12.symm)
  have hfin_M : Module.finrank F M.toSubmodule + 2 = Module.finrank F g := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (H' i₁).toSubmodule (H' i₂).toSubmodule
    change Module.finrank F S₁₂ + Module.finrank F M.toSubmodule =
      Module.finrank F (H' i₁).toSubmodule + Module.finrank F (H' i₂).toSubmodule at hmod
    rw [hsup_top, finrank_top] at hmod
    have hq1 := Submodule.finrank_quotient_add_finrank (H' i₁).toSubmodule
    have hq2 := Submodule.finrank_quotient_add_finrank (H' i₂).toSubmodule
    have hq1_val := hH'_codim i₁
    have hq2_val := hH'_codim i₂
    omega
  let Q₂ := g ⧸ M.toSubmodule
  have hfin_Q₂ : Module.finrank F Q₂ = 2 := by
    have hqM := Submodule.finrank_quotient_add_finrank M.toSubmodule
    change Module.finrank F Q₂ + Module.finrank F M.toSubmodule = Module.finrank F g at hqM
    omega
  let L₁ : Submodule F Q₂ := (H' i₁).toSubmodule.map (Submodule.mkQ M.toSubmodule)
  let L₂ : Submodule F Q₂ := (H' i₂).toSubmodule.map (Submodule.mkQ M.toSubmodule)
  have hL_disj : Disjoint L₁ L₂ := by
    rw [Submodule.disjoint_def]
    intro q hq1 hq2
    rcases Submodule.mem_map.mp hq1 with ⟨x₁, hx₁, rfl⟩
    rcases Submodule.mem_map.mp hq2 with ⟨x₂, hx₂, heq⟩
    have hdiff_M : x₁ - x₂ ∈ M.toSubmodule := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, heq, sub_self]
    have hx₁_H2 : x₁ ∈ (H' i₂).toSubmodule := by
      have : x₁ = (x₁ - x₂) + x₂ := by abel
      rw [this]
      exact (H' i₂).toSubmodule.add_mem hdiff_M.2 hx₂
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨hx₁, hx₁_H2⟩
  have hL₁_ne : L₁ ≠ ⊥ := by
    intro hbot
    have hle_M : (H' i₁).toSubmodule ≤ M.toSubmodule := by
      intro x hx
      have : Submodule.mkQ M.toSubmodule x ∈ L₁ := Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have hq1 := Submodule.finrank_quotient_add_finrank (H' i₁).toSubmodule
    have hq1_val := hH'_codim i₁
    have hfin_le := Submodule.finrank_mono hle_M
    omega
  have hL₂_ne : L₂ ≠ ⊥ := by
    intro hbot
    have hle_M : (H' i₂).toSubmodule ≤ M.toSubmodule := by
      intro x hx
      have : Submodule.mkQ M.toSubmodule x ∈ L₂ := Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have hq2 := Submodule.finrank_quotient_add_finrank (H' i₂).toSubmodule
    have hq2_val := hH'_codim i₂
    have hfin_le := Submodule.finrank_mono hle_M
    omega
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₁_ne
  obtain ⟨v₂, hv₂_mem, hv₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₂_ne
  let P : F → Submodule F Q₂ := fun c => F ∙ (v₁ + c • v₂)
  have hP_ne0 : ∀ c : F, v₁ + c • v₂ ≠ 0 := by
    intro c h0
    have hv₁_L₂ : v₁ ∈ L₂ := by
      have : v₁ = (-c) • v₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      rw [this]; exact L₂.smul_mem (-c) hv₂_mem
    exact hv₁_ne (Submodule.disjoint_def.mp hL_disj v₁ hv₁_mem hv₁_L₂)
  have hP_codim : ∀ c : F, Module.finrank F (Q₂ ⧸ P c) = 1 := by
    intro c
    have hqP := Submodule.finrank_quotient_add_finrank (P c)
    have hfin_P : Module.finrank F (P c) = 1 := finrank_span_singleton (hP_ne0 c)
    omega
  have hP_inj : Function.Injective P := by
    intro c₁ c₂ heq
    have hmem : v₁ + c₂ • v₂ ∈ P c₁ := by
      rw [heq]; exact Submodule.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hrel : (1 - r) • v₁ = (r * c₁ - c₂) • v₂ := by
      calc
        (1 - r) • v₁ = v₁ - r • v₁ := by rw [sub_smul, one_smul]
        _ = (v₁ + c₂ • v₂) - r • (v₁ + c₁ • v₂) + (r * c₁ - c₂) • v₂ := by
            rw [smul_add, smul_smul, sub_smul]; abel
        _ = (r * c₁ - c₂) • v₂ := by rw [hr, sub_self, zero_add]
    have hmem_inter : (1 - r) • v₁ ∈ L₁ ⊓ L₂ :=
      ⟨L₁.smul_mem (1 - r) hv₁_mem, hrel ▸ L₂.smul_mem (r * c₁ - c₂) hv₂_mem⟩
    rw [hL_disj.eq_bot, Submodule.mem_bot, smul_eq_zero] at hmem_inter
    have h1r : 1 - r = 0 := hmem_inter.resolve_right hv₁_ne
    have hr1 : r = 1 := (sub_eq_zero.mp h1r).symm
    rw [h1r, zero_smul, hr1, one_mul, eq_comm, smul_eq_zero] at hrel
    exact sub_eq_zero.mp (hrel.resolve_right hv₂_ne)
  have hP_ne_L₂ : ∀ c : F, P c ≠ L₂ := by
    intro c heq
    have hmem : v₁ + c • v₂ ∈ L₂ := by rw [← heq]; exact Submodule.mem_span_singleton_self _
    have hv₁_L₂ : v₁ ∈ L₂ := by
      have : v₁ = (v₁ + c • v₂) - c • v₂ := by abel
      rw [this]; exact L₂.sub_mem hmem (L₂.smul_mem c hv₂_mem)
    exact hv₁_ne (Submodule.disjoint_def.mp hL_disj v₁ hv₁_mem hv₁_L₂)
  let I_of : F → LieIdeal F g := fun c => idealOfQuotientSubmodule' M (P c) hD_le_M
  have hI_inj : Function.Injective I_of := by
    intro c₁ c₂ heq
    apply hP_inj
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : x ∈ I_of c₁ ↔ x ∈ I_of c₂ := by rw [heq]
    exact hmem
  have hI_ne_i₂ : ∀ c : F, I_of c ≠ H' i₂ := by
    intro c heq
    apply hP_ne_L₂ c
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      have hx : x ∈ I_of c := hq
      rw [heq] at hx
      exact Submodule.mem_map_of_mem hx
    · intro hq
      rcases Submodule.mem_map.mp hq with ⟨y, hy, hxy⟩
      have hdiff_M : x - y ∈ M.toSubmodule := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          ← hxy, Submodule.mkQ_apply, sub_self]
      have hx_H₂ : x ∈ (H' i₂).toSubmodule := by
        have : x = (x - y) + y := by abel
        rw [this]; exact (H' i₂).toSubmodule.add_mem hdiff_M.2 hy
      change x ∈ I_of c
      rw [heq]
      exact hx_H₂
  let otherSet : Finset (LieIdeal F g) := (Finset.univ.erase i₂).image H'
  have hcard_other : otherSet.card < Fintype.card F := by
    calc
      otherSet.card ≤ (Finset.univ.erase i₂).card := Finset.card_image_le
      _ = Fintype.card ι - 1 := Finset.card_erase_of_mem (Finset.mem_univ i₂)
      _ < Fintype.card F := by omega
  let candSet : Finset (LieIdeal F g) := Finset.univ.image I_of
  have hcard_cand : candSet.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ hI_inj, Finset.card_univ]
  have hnot_sub : ¬ candSet ⊆ otherSet := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨J, hJ_cand, hJ_not_other⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hJ_cand
  have hI_ne_all : ∀ i : ι, I_of c ≠ H' i := by
    intro i heq
    by_cases hi : i = i₂
    · subst hi; exact hI_ne_i₂ c heq
    · exact hJ_not_other
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, heq.symm⟩)
  have hI_codim : Module.finrank F (g ⧸ (I_of c).toSubmodule) = 1 := by
    rw [codim_idealOfQuotientSubmodule']; exact hP_codim c
  have hI_inter : ∀ j : ι, Module.finrank F (g ⧸ (H' j).toSubmodule) = 1 →
      I_of c ≠ H' j → M ≤ H' j → I_of c ⊓ H' j = M := by
    intro j hj_codim hne_j hM_le_j
    have hM_le_I : M ≤ I_of c := fun x hx => by
      change Submodule.mkQ M.toSubmodule x ∈ P c
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact (P c).zero_mem
    have hle1 : M ≤ I_of c ⊓ H' j := le_inf hM_le_I hM_le_j
    have hle2 : I_of c ⊓ H' j ≤ H' j := inf_le_right
    have hne_inter : (I_of c ⊓ H' j).toSubmodule ≠ (H' j).toSubmodule := by
      intro heq
      have hj_le_I : (H' j).toSubmodule ≤ (I_of c).toSubmodule := by
        rw [← heq]; exact inf_le_left
      have hqI := Submodule.finrank_quotient_add_finrank (I_of c).toSubmodule
      have hqj := Submodule.finrank_quotient_add_finrank (H' j).toSubmodule
      exact hne_j (LieSubmodule.toSubmodule_injective
        (Submodule.eq_of_le_of_finrank_eq hj_le_I (by omega)).symm)
    have hqj := Submodule.finrank_quotient_add_finrank (H' j).toSubmodule
    have hfin_lt : Module.finrank F (I_of c ⊓ H' j).toSubmodule <
        Module.finrank F (H' j).toSubmodule :=
      lt_of_le_of_ne (Submodule.finrank_mono hle2)
        (fun heq => hne_inter (Submodule.eq_of_le_of_finrank_eq hle2 heq))
    have hfin_ge : Module.finrank F M.toSubmodule ≤
        Module.finrank F (I_of c ⊓ H' j).toSubmodule :=
      Submodule.finrank_mono hle1
    exact LieSubmodule.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hle1 (by omega)).symm
  refine ⟨H', i₁, i₂, I_of c, hH'_codim, hH'_cov, hH'_ne, hI_codim, hI_ne_all, ?_, ?_⟩
  · exact hI_inter i₁ (hH'_codim i₁) (hI_ne_all i₁) inf_le_left
  · exact hI_inter i₂ (hH'_codim i₂) (hI_ne_all i₂) inf_le_right

end FiniteFieldHelpers

section FiniteFieldTheorems

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

/-- Finite-dimensional inductive core of **Theorem 5.1**: for a finite-dimensional nilpotent Lie
algebra `g` over a finite field `F` and integers `n ≤ k + 1`, if `{x | n ≤ b(x)}` is covered by
`|F|` proper subalgebras and `{x | b(x) ≤ k}` generates `g`, then
`dim [g, g] ≤ (n - 1)(n - 2) / 2 + k`. -/
theorem finrank_derivedSeries_le_of_card_covering_and_gen [FiniteDimensional F g]
    [LieRing.IsNilpotent g] [Fintype F] {n k : ℕ} (hnk : n ≤ k + 1)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Fintype.card F)
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤)
    (hcov : ∀ x : g, n ≤ finBreadth F x → ∃ i, x ∈ H i)
    (hgen : LieSubalgebra.lieSpan F g {x : g | finBreadth F x ≤ k} = ⊤) :
    Module.finrank F (LieAlgebra.derivedSeries F g 1) ≤ (n - 1) * (n - 2) / 2 + k := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank F g = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing g n k ι with
  | ind d ih =>
      by_cases habel : IsLieAbelian g
      · have hbot : LieAlgebra.derivedSeries F g 1 = ⊥ := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.lie_abelian_iff_lie_self_eq_bot,
            lie_abelian_iff_equiv_lie_abelian (LieIdeal.topEquiv (R := F) (L := g))]
          exact habel
        change Module.finrank F (LieAlgebra.derivedSeries F g 1).toSubmodule ≤ _
        rw [hbot]
        change Module.finrank F (⊥ : Submodule F g) ≤ _
        rw [finrank_bot]
        exact Nat.zero_le _
      have hn2 : 2 ≤ n := by
        by_contra hlt2
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · obtain ⟨x, hx⟩ := covering_not_card_le (le_of_eq hcard) H hprop
          obtain ⟨i, hxi⟩ := hcov x (Nat.zero_le _)
          exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)
        · let Z : LieSubalgebra F g := (LieAlgebra.center F g).toLieSubalgebra
          have hZ_ne : Z ≠ ⊤ := by
            intro htop
            apply habel
            refine ⟨fun x y => ?_⟩
            have hy : y ∈ LieAlgebra.center F g := by
              change y ∈ Z; rw [htop]; trivial
            exact (LieModule.mem_maxTrivSubmodule (R := F) (L := g) (M := g) y).mp hy x
          let ι' := Option ι
          let Hext : ι' → LieSubalgebra F g := Option.rec Z H
          have hcard' : Fintype.card ι' = Fintype.card F + 1 := by
            simp [ι', hcard]
          have hprop' : ∀ j : ι', Hext j ≠ ⊤ := by
            rintro (_ | i)
            · exact hZ_ne
            · exact hprop i
          have hcov' : (⋃ j : ι', SetLike.coe (Hext j)) = Set.univ := by
            ext x
            simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
            by_cases hxz : x ∈ LieAlgebra.center F g
            · exact ⟨none, hxz⟩
            · have hb1 : 1 ≤ finBreadth F x := by
                have hne0 := mt (finBreadth_eq_zero_iff_mem_center x).mp hxz
                omega
              obtain ⟨i, hxi⟩ := hcov x hb1
              exact ⟨some i, hxi⟩
          have hcodim_all := covering_eq_card_add_one_codim_one hcard' Hext hprop' hcov'
          have hZ_codim1 : Module.finrank F (g ⧸ (LieAlgebra.center F g).toSubmodule) = 1 :=
            hcodim_all none
          exact habel (isLieAbelian_of_center_codim_le_one (le_of_eq hZ_codim1))
      have hex_ideal : ∀ i : ι, ∃ J : LieIdeal F g,
          H i ≤ J.toLieSubalgebra ∧ Module.finrank F (g ⧸ J.toSubmodule) = 1 :=
        fun i => exists_codim_one_ideal_ge (hprop i)
      let H₀ : ι → LieIdeal F g := fun i => Classical.choose (hex_ideal i)
      have hH₀_ge : ∀ i, H i ≤ (H₀ i).toLieSubalgebra :=
        fun i => (Classical.choose_spec (hex_ideal i)).1
      have hH₀_codim : ∀ i, Module.finrank F (g ⧸ (H₀ i).toSubmodule) = 1 :=
        fun i => (Classical.choose_spec (hex_ideal i)).2
      obtain ⟨H', i₁, i₂, I, hH'_codim, hH'_cov, hi₁₂, hI_codim, hI_ne, hI_inter₁, hI_inter₂⟩ :=
        exists_codim_one_ideal_pencil_of_card_eq habel hcard H₀ hH₀_codim
      have hi₁₂_idx : i₁ ≠ i₂ := fun h => hi₁₂ (congrArg H' h)
      have hcov_H' : ∀ x : g, n ≤ finBreadth F x → ∃ i, x ∈ H' i := by
        intro x hx
        obtain ⟨i, hxi⟩ := hcov x hx
        have hmem : x ∈ ⋃ j, (H₀ j : Set g) := Set.mem_iUnion.mpr ⟨i, hH₀_ge i hxi⟩
        exact Set.mem_iUnion.mp (hH'_cov hmem)
      let K : ι → LieSubalgebra F I := fun i => (H' i).toLieSubalgebra.comap I.toLieSubalgebra.incl
      have hK_ne : ∀ i, K i ≠ ⊤ := by
        intro i htop
        have hI_le : I.toSubmodule ≤ (H' i).toSubmodule := by
          intro x hx
          have : (⟨x, hx⟩ : I) ∈ (⊤ : LieSubalgebra F I) := trivial
          rw [← htop] at this
          exact this
        have hqI := Submodule.finrank_quotient_add_finrank I.toSubmodule
        have hqH := Submodule.finrank_quotient_add_finrank (H' i).toSubmodule
        have h1 := hI_codim
        have h2 := hH'_codim i
        exact hI_ne i (LieSubmodule.toSubmodule_injective
          (Submodule.eq_of_le_of_finrank_eq hI_le (by omega)))
      have hK_i₁_le_i₂ : K i₁ ≤ K i₂ := by
        intro x hx
        have hmem1 : (x : g) ∈ I ⊓ H' i₁ := ⟨x.2, hx⟩
        rw [hI_inter₁] at hmem1
        exact hmem1.2
      let ι' := {i : ι // i ≠ i₁}
      have hcard_ι' : Fintype.card ι' = Fintype.card F - 1 := by
        have heq : Fintype.card ι' = (Finset.univ.erase i₁).card := by
          rw [← Finset.filter_ne']
          exact Fintype.card_subtype (· ≠ i₁)
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, hcard]
      have hK_union : ∀ x : I, (∃ i : ι, x ∈ K i) ↔ (∃ i : ι', x ∈ K i.1) := by
        intro x
        refine ⟨?_, fun ⟨i, hi⟩ => ⟨i.1, hi⟩⟩
        rintro ⟨i, hi⟩
        by_cases h1 : i = i₁
        · subst h1
          exact ⟨⟨i₂, hi₁₂_idx.symm⟩, hK_i₁_le_i₂ hi⟩
        · exact ⟨⟨i, h1⟩, hi⟩
      have hfin_I : FiniteDimensional F I := inferInstance
      have : LieRing.IsNilpotent I := isNilpotent_subalgebra I.toLieSubalgebra
      have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hdim_I_lt : Module.finrank F I < d := by
        have hqI := Submodule.finrank_quotient_add_finrank I.toSubmodule
        change Module.finrank F (g ⧸ I.toSubmodule) + Module.finrank F I = Module.finrank F g at hqI
        omega
      let J : LieIdeal F g := LieSubmodule.lieSpan F g
        {x : g | ∃ _ : x ∈ I, finBreadthIn I.toLieSubalgebra x = finBreadth F x}
      have hJ_le_I : J ≤ I := by
        unfold J
        rw [LieSubmodule.lieSpan_le]
        rintro x ⟨hx, _⟩
        exact hx
      by_cases hJI : J = I
      · have hder_eq := derivedSeries_eq_of_breadth_ideal_eq_top I hI_codim hJI
        have hfin_der_eq : Module.finrank F (LieAlgebra.derivedSeries F g 1) =
            Module.finrank F (LieAlgebra.derivedSeries F I 1) := by
          have h1 : Module.finrank F (LieAlgebra.derivedSeries F g 1).toSubmodule =
              Module.finrank F (LieAlgebra.derivedSeriesOfIdeal F g 1 I).toSubmodule := by
            rw [hder_eq]
          let ψ : (LieAlgebra.derivedSeries F I 1).toSubmodule →ₗ[F]
              (LieAlgebra.derivedSeriesOfIdeal F g 1 I).toSubmodule :=
            { toFun := fun z => ⟨I.incl z.1, by
                have hz : z.1 ∈ (LieAlgebra.derivedSeries F I 1 : Submodule F I) := z.2
                rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
                change (z.1 : g) ∈ LieAlgebra.derivedSeriesOfIdeal F g 1 I
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
                · rintro _ ⟨a, b, rfl⟩
                  rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
                  exact LieSubmodule.lie_mem_lie a.2 b.2
                · exact Submodule.zero_mem _
                · intro u v _ _ hu hv
                  exact Submodule.add_mem _ hu hv
                · intro r u _ hu
                  exact Submodule.smul_mem _ r hu⟩
              map_add' := fun _ _ => by ext; simp
              map_smul' := fun _ _ => by ext; simp }
          have hinj : Function.Injective ψ := fun a b hab => by
            ext
            exact Subtype.ext_iff.mp (Subtype.coe_injective (congrArg (fun u => (u.1 : g)) hab))
          have hsurj : Function.Surjective ψ := by
            let K_surj : LieIdeal F g :=
              { carrier := {y : g | ∃ z ∈ LieAlgebra.derivedSeries F I 1, I.incl z = y}
                zero_mem' := ⟨0, Submodule.zero_mem _, rfl⟩
                add_mem' := by
                  rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
                  exact ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, rfl⟩
                smul_mem' := by
                  rintro r _ ⟨z, hz, rfl⟩
                  exact ⟨r • z, Submodule.smul_mem _ r hz, rfl⟩
                lie_mem := by
                  rintro x _ ⟨z, hz, rfl⟩
                  have hz' : z ∈ (LieAlgebra.derivedSeries F I 1 : Submodule F I) := hz
                  rw [LieAlgebra.coe_derivedSeries_one_eq] at hz'
                  change ∃ w ∈ LieAlgebra.derivedSeries F I 1, (w : g) = ⁅x, (z : g)⁆
                  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
                  · rintro _ ⟨a, b, rfl⟩
                    have hjac : ⁅x, ⁅(a : g), (b : g)⁆⁆ =
                        ⁅⁅x, (a : g)⁆, (b : g)⁆ + ⁅(a : g), ⁅x, (b : g)⁆⁆ :=
                      leibniz_lie x (a : g) (b : g)
                    let xa : I := ⟨⁅x, (a : g)⁆, I.lie_mem a.2⟩
                    let xb : I := ⟨⁅x, (b : g)⁆, I.lie_mem b.2⟩
                    refine ⟨⁅xa, b⁆ + ⁅a, xb⁆, Submodule.add_mem _ ?_ ?_, hjac.symm⟩
                    · change ⁅xa, b⁆ ∈ (LieAlgebra.derivedSeries F I 1 : Submodule F I)
                      rw [LieAlgebra.coe_derivedSeries_one_eq]
                      exact Submodule.subset_span ⟨xa, b, rfl⟩
                    · change ⁅a, xb⁆ ∈ (LieAlgebra.derivedSeries F I 1 : Submodule F I)
                      rw [LieAlgebra.coe_derivedSeries_one_eq]
                      exact Submodule.subset_span ⟨a, xb, rfl⟩
                  · exact ⟨0, Submodule.zero_mem _, by simp⟩
                  · rintro u v _ _ ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩
                    exact ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, by
                      change (w₁ : g) + (w₂ : g) = ⁅x, (u : g) + (v : g)⁆
                      rw [lie_add, heq₁, heq₂]⟩
                  · rintro r u _ ⟨w, hw, heq⟩
                    exact ⟨r • w, Submodule.smul_mem _ r hw, by
                      change r • (w : g) = ⁅x, r • (u : g)⁆
                      rw [lie_smul, heq]⟩ }
            have hle : LieAlgebra.derivedSeriesOfIdeal F g 1 I ≤ K_surj := by
              rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
                LieSubmodule.lie_le_iff]
              intro a ha b hb
              refine ⟨⁅(⟨a, ha⟩ : I), (⟨b, hb⟩ : I)⁆, ?_, rfl⟩
              change ⁅(⟨a, ha⟩ : I), (⟨b, hb⟩ : I)⁆ ∈
                (LieAlgebra.derivedSeries F I 1 : Submodule F I)
              rw [LieAlgebra.coe_derivedSeries_one_eq]
              exact Submodule.subset_span ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
            rintro ⟨y, hy⟩
            obtain ⟨z, hz, rfl⟩ := hle hy
            exact ⟨⟨z, hz⟩, rfl⟩
          have h2 := (LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩)).symm
          change Module.finrank F (LieAlgebra.derivedSeries F g 1).toSubmodule =
            Module.finrank F (LieAlgebra.derivedSeries F I 1).toSubmodule
          omega
        rw [hfin_der_eq]
        have hcov_I : ∀ x : I, n ≤ finBreadth F x → ∃ i, x ∈ K i := by
          intro x hx
          have hle_g := finBreadth_ideal_le I x
          exact hcov_H' (x : g) (hx.trans hle_g)
        have hgen_I : LieSubalgebra.lieSpan F I {x : I | finBreadth F x ≤ k} = ⊤ := by
          by_contra hne_top
          let L := LieSubalgebra.lieSpan F I {x : I | finBreadth F x ≤ k}
          let S_cov : Option ι' → LieSubalgebra F I := Option.rec L (fun j => K j.1)
          have hcard_S : Fintype.card (Option ι') ≤ Fintype.card F := by
            simp [hcard_ι']
            omega
          have hprop_S : ∀ j : Option ι', S_cov j ≠ ⊤ := by
            rintro (_ | j)
            · exact hne_top
            · exact hK_ne j.1
          obtain ⟨y, hy⟩ := covering_not_card_le hcard_S S_cov hprop_S
          have hy_not_L : y ∉ L := fun hm => hy (Set.mem_iUnion.mpr ⟨none, hm⟩)
          have hy_not_K' : ∀ j : ι', y ∉ K j.1 := fun j hm =>
            hy (Set.mem_iUnion.mpr ⟨some j, hm⟩)
          have hy_not_K : ∀ i : ι, y ∉ K i := fun i hm =>
            let ⟨j, hj⟩ := (hK_union y).mp ⟨i, hm⟩
            hy_not_K' j hj
          have hy_br_g : finBreadth F (y : g) ≤ n - 1 := by
            by_contra hge_n
            obtain ⟨i, hi⟩ := hcov_H' (y : g) (by omega)
            exact hy_not_K i hi
          have hy_br_I : finBreadth F y ≤ k := by
            have hle_g := finBreadth_ideal_le I y
            omega
          exact hy_not_L (LieSubalgebra.subset_lieSpan hy_br_I)
        exact ih (Module.finrank F I) hdim_I_lt hnk hcard K hK_ne hcov_I hgen_I rfl
      · let J_in_I : Submodule F I.toSubmodule := J.toSubmodule.comap I.toSubmodule.subtype
        let J_I : LieSubalgebra F I := J.toLieSubalgebra.comap I.toLieSubalgebra.incl
        have hJI_ne : J_I ≠ ⊤ := by
          intro htop
          apply hJI
          refine le_antisymm hJ_le_I fun x hx => ?_
          have : (⟨x, hx⟩ : I) ∈ (⊤ : LieSubalgebra F I) := trivial
          rw [← htop] at this
          exact this
        have hfin_JI : Module.finrank F J_in_I = Module.finrank F J.toSubmodule := by
          let ι_map : J_in_I →ₗ[F] J.toSubmodule :=
            { toFun := fun z => ⟨z.1.1, z.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hbij : Function.Bijective ι_map :=
            ⟨fun a b hab => Subtype.ext (Subtype.ext (by
              have : (ι_map a).1 = (ι_map b).1 := congrArg Subtype.val hab
              exact this)),
             fun ⟨y, hy⟩ => ⟨⟨⟨y, hJ_le_I hy⟩, hy⟩, rfl⟩⟩
          exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective ι_map hbij)
        have hcodim_JI_pos : 1 ≤ Module.finrank F (I.toSubmodule ⧸ J_in_I) := by
          by_contra h0
          have hz : Module.finrank F (I.toSubmodule ⧸ J_in_I) = 0 := by omega
          have hsub : Subsingleton (I.toSubmodule ⧸ J_in_I) := Module.finrank_zero_iff.mp hz
          have htop := (Submodule.Quotient.subsingleton_iff (p := J_in_I)).mp hsub
          apply hJI_ne
          refine le_top.antisymm fun x _ => ?_
          have : (⟨x.1, x.2⟩ : I.toSubmodule) ∈ (⊤ : Submodule F I.toSubmodule) := trivial
          rwa [← htop] at this
        have hbr_outside : ∀ x : I, x ∉ J_I → (∀ i : ι', x ∉ K i.1) →
            finBreadth F x ≤ n - 2 := by
          intro x hxJ hxK
          have hx_not_allK : ∀ i : ι, x ∉ K i := fun i hm =>
            let ⟨j, hj⟩ := (hK_union x).mp ⟨i, hm⟩
            hxK j hj
          have hx_br_g : finBreadth F (x : g) ≤ n - 1 := by
            by_contra hge
            obtain ⟨i, hi⟩ := hcov_H' (x : g) (by omega)
            exact hx_not_allK i hi
          have hx_ne : finBreadthIn I.toLieSubalgebra (x : g) ≠ finBreadth F (x : g) := by
            intro heq
            apply hxJ
            change (x : g) ∈ J
            exact LieSubmodule.subset_lieSpan ⟨x.2, heq⟩
          have hx_le := finBreadthIn_le_finBreadth I.toLieSubalgebra (x : g)
          have hx_eq := finBreadth_ideal_eq I x
          omega
        let H_sub : ι → LieSubalgebra F I := fun i => if i = i₁ then J_I else K i
        have hH_sub_ne : ∀ i, H_sub i ≠ ⊤ := by
          intro i
          dsimp [H_sub]
          split_ifs
          · exact hJI_ne
          · exact hK_ne i
        have hcov_sub : ∀ x : I, n - 1 ≤ finBreadth F x → ∃ i, x ∈ H_sub i := by
          intro x hx
          by_cases hxJ : x ∈ J_I
          · exact ⟨i₁, by simp [H_sub, hxJ]⟩
          · by_cases hxK : ∃ j : ι', x ∈ K j.1
            · obtain ⟨j, hj⟩ := hxK
              exact ⟨j.1, by simp [H_sub, j.2, hj]⟩
            · push Not at hxK
              have hle2 := hbr_outside x hxJ hxK
              omega
        have hex_a : ∃ a : g, a ∉ I ∧ finBreadth F a ≤ k := by
          by_contra hall
          push Not at hall
          have hle_I : LieSubalgebra.lieSpan F g {x : g | finBreadth F x ≤ k} ≤
              I.toLieSubalgebra := by
            refine LieSubalgebra.lieSpan_le.mpr fun x hx => ?_
            by_contra hnotI
            have := hall x hnotI
            have hx' : finBreadth F x ≤ k := hx
            omega
          rw [hgen] at hle_I
          have hqI := Submodule.finrank_quotient_add_finrank I.toSubmodule
          have htop_eq : I.toSubmodule = ⊤ := by
            refine Submodule.eq_of_le_of_finrank_eq le_top ?_
            have hle_fin := Submodule.finrank_mono (le_top : I.toSubmodule ≤ ⊤)
            have hge_fin := Submodule.finrank_mono (hle_I : (⊤ : Submodule F g) ≤ I.toSubmodule)
            exact le_antisymm hle_fin hge_fin
          have htop_fin : Module.finrank F I.toSubmodule = Module.finrank F g := by
            rw [htop_eq, finrank_top]
          omega
        obtain ⟨a, ha_notI, ha_br⟩ := hex_a
        by_cases hcodim1 : Module.finrank F (I.toSubmodule ⧸ J_in_I) = 1
        · have hstep := finrank_derivedSeries_le_succ_of_breadth_ideal_codim_le_one I hI_codim
            (le_of_eq hcodim1)
          have hgen_sub : LieSubalgebra.lieSpan F I {x : I | finBreadth F x ≤ n - 1} = ⊤ := by
            by_contra hne_top
            let L := LieSubalgebra.lieSpan F I {x : I | finBreadth F x ≤ n - 1}
            let S_cov : Option ι' → LieSubalgebra F I := Option.rec L (fun j => K j.1)
            have hcard_S : Fintype.card (Option ι') ≤ Fintype.card F := by
              simp [hcard_ι']; omega
            have hprop_S : ∀ j : Option ι', S_cov j ≠ ⊤ := by
              rintro (_ | j)
              · exact hne_top
              · exact hK_ne j.1
            obtain ⟨y, hy⟩ := covering_not_card_le hcard_S S_cov hprop_S
            have hy_not_L : y ∉ L := fun hm => hy (Set.mem_iUnion.mpr ⟨none, hm⟩)
            have hy_not_K' : ∀ j : ι', y ∉ K j.1 := fun j hm =>
              hy (Set.mem_iUnion.mpr ⟨some j, hm⟩)
            have hy_not_K : ∀ i : ι, y ∉ K i := fun i hm =>
              let ⟨j, hj⟩ := (hK_union y).mp ⟨i, hm⟩
              hy_not_K' j hj
            have hy_br_g : finBreadth F (y : g) ≤ n - 1 := by
              by_contra hge_n
              obtain ⟨i, hi⟩ := hcov_H' (y : g) (by omega)
              exact hy_not_K i hi
            have hy_br_I : finBreadth F y ≤ n - 1 :=
              (finBreadth_ideal_le I y).trans hy_br_g
            exact hy_not_L (LieSubalgebra.subset_lieSpan hy_br_I)
          by_cases hk2 : 2 ≤ k
          · have hIH := ih (Module.finrank F I) hdim_I_lt (n := n - 1) (k := n - 1)
              (by omega) hcard H_sub hH_sub_ne hcov_sub hgen_sub rfl
            have harith := tri_arith_step_two n hn2
            omega
          · have hk_eq1 : k = 1 := by omega
            have hn_eq2 : n = 2 := by omega
            have hI_abel : IsLieAbelian I := by
              let ZI : LieSubalgebra F I := (LieAlgebra.center F I).toLieSubalgebra
              by_cases hZI_top : ZI = ⊤
              · refine ⟨fun x y => ?_⟩
                have hy : y ∈ LieAlgebra.center F I := by
                  change y ∈ ZI; rw [hZI_top]; trivial
                exact (LieModule.mem_maxTrivSubmodule (R := F) (L := I) (M := I) y).mp hy x
              · let ι2 := Option ι
                let S_cov2 : ι2 → LieSubalgebra F I := Option.rec ZI H_sub
                have hcard_S2 : Fintype.card ι2 = Fintype.card F + 1 := by
                  simp [ι2, hcard]
                have hprop_S2 : ∀ j : ι2, S_cov2 j ≠ ⊤ := by
                  rintro (_ | i)
                  · exact hZI_top
                  · exact hH_sub_ne i
                have hcov_S2 : (⋃ j : ι2, SetLike.coe (S_cov2 j)) = Set.univ := by
                  ext x
                  simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
                  by_cases hxJ : x ∈ J_I
                  · exact ⟨some i₁, by simp [S_cov2, H_sub, hxJ]⟩
                  · by_cases hxK : ∃ j : ι', x ∈ K j.1
                    · obtain ⟨j, hj⟩ := hxK
                      exact ⟨some j.1, by simp [S_cov2, H_sub, j.2, hj]⟩
                    · push Not at hxK
                      have hle0 := hbr_outside x hxJ hxK
                      rw [hn_eq2] at hle0
                      have h0 : finBreadth F x = 0 := by omega
                      exact ⟨none, (finBreadth_eq_zero_iff_mem_center x).mp h0⟩
                have hcodim2 := covering_eq_card_add_one_codim_one hcard_S2 S_cov2 hprop_S2 hcov_S2
                exact isLieAbelian_of_center_codim_le_one (le_of_eq (hcodim2 none))
            let C_sub : Submodule F g :=
              (centralizerIn I.toLieSubalgebra a).map I.toSubmodule.subtype
            let C : LieSubalgebra F g :=
              { carrier := C_sub
                zero_mem' := Submodule.zero_mem _
                add_mem' := fun hx hy => Submodule.add_mem _ hx hy
                smul_mem' := fun r x hx => C_sub.smul_mem r hx
                lie_mem' := by
                  intro u v hu hv
                  obtain ⟨x, hx, rfl⟩ :=
                    (Submodule.mem_map (p := centralizerIn I.toLieSubalgebra a)).mp hu
                  obtain ⟨y, hy, rfl⟩ :=
                    (Submodule.mem_map (p := centralizerIn I.toLieSubalgebra a)).mp hv
                  have hxy0 : ⁅(⟨x.1, x.2⟩ : I), (⟨y.1, y.2⟩ : I)⁆ = 0 :=
                    hI_abel.trivial ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
                  have hcoe0 : ⁅(x : g), (y : g)⁆ = 0 := congrArg Subtype.val hxy0
                  change ⁅(x : g), (y : g)⁆ ∈ C_sub
                  rw [hcoe0]
                  exact Submodule.zero_mem _ }
            have hC_central : ∀ z ∈ C, z ∈ LieAlgebra.center F g := by
              intro w_z hw_z
              obtain ⟨z, hz, rfl⟩ :=
                (Submodule.mem_map (p := centralizerIn I.toLieSubalgebra a)).mp hw_z
              rw [LieModule.mem_maxTrivSubmodule]
              intro w
              have hspan_top : F ∙ a ⊔ I.toSubmodule = ⊤ := by
                have hdisj : Disjoint (F ∙ a) I.toSubmodule := by
                  rw [disjoint_comm, Submodule.disjoint_span_singleton]
                  intro ha_in
                  exact False.elim (ha_notI ha_in)
                have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ a) I.toSubmodule
                rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (fun (h0 : a = 0) =>
                  ha_notI (h0 ▸ I.zero_mem))] at hmod
                have hqh := Submodule.finrank_quotient_add_finrank I.toSubmodule
                exact Submodule.eq_top_of_finrank_eq (by omega)
              have hwm : w ∈ F ∙ a ⊔ I.toSubmodule := by rw [hspan_top]; trivial
              rcases Submodule.mem_sup.mp hwm with ⟨_, hu, y, hy, rfl⟩
              obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
              rw [add_lie, smul_lie]
              have haz : ⁅a, (z : g)⁆ = 0 :=
                (mem_centralizerIn_iff I.toLieSubalgebra a z).mp hz
              have hyz : ⁅y, (z : g)⁆ = 0 :=
                congrArg Subtype.val (hI_abel.trivial ⟨y, hy⟩ ⟨z.1, z.2⟩)
              change r • ⁅a, (z : g)⁆ + ⁅y, (z : g)⁆ = 0
              rw [haz, hyz, smul_zero, add_zero]
            have hfin_C : Module.finrank F C.toSubmodule =
                Module.finrank F (centralizerIn I.toLieSubalgebra a) := by
              let f : centralizerIn I.toLieSubalgebra a →ₗ[F] C.toSubmodule :=
                { toFun := fun z => ⟨z.1.1,
                    (Submodule.mem_map (p := centralizerIn I.toLieSubalgebra a)).mpr
                      ⟨z.1, z.2, rfl⟩⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              have hbij : Function.Bijective f :=
                ⟨fun x y hxy => Subtype.ext (Subtype.ext (by
                  have : (f x).1 = (f y).1 := congrArg Subtype.val hxy
                  exact this)),
                 fun w => by
                  obtain ⟨x, hx, hxeq⟩ :=
                    (Submodule.mem_map (p := centralizerIn I.toLieSubalgebra a)).mp w.2
                  refine ⟨⟨x, hx⟩, Subtype.ext hxeq⟩⟩
              exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij)).symm
            have hcodim_C : Module.finrank F (g ⧸ C.toSubmodule) ≤ 2 := by
              have hqC := Submodule.finrank_quotient_add_finrank C.toSubmodule
              have hqI := Submodule.finrank_quotient_add_finrank I.toSubmodule
              have hbr_le := finBreadthIn_le_finBreadth I.toLieSubalgebra a
              rw [finBreadthIn_def] at hbr_le
              change Module.finrank F I - Module.finrank F (centralizerIn I.toLieSubalgebra a) ≤
                finBreadth F a at hbr_le
              change Module.finrank F (g ⧸ I.toSubmodule) + Module.finrank F I =
                Module.finrank F g at hqI
              omega
            rw [hn_eq2, hk_eq1]
            by_cases hcod2 : Module.finrank F (g ⧸ C.toSubmodule) = 2
            · have h2 := (finrank_derivedSeries_le_one_of_central_codim_two C hC_central hcod2).2
              omega
            · have hcod1 : Module.finrank F (g ⧸ C.toSubmodule) ≤ 1 := by omega
              have hC_le_Z : C.toSubmodule ≤ (LieAlgebra.center F g).toSubmodule :=
                fun z hz => hC_central z hz
              have hZ_cod1 : Module.finrank F (g ⧸ (LieAlgebra.center F g).toSubmodule) ≤ 1 := by
                have hqC := Submodule.finrank_quotient_add_finrank C.toSubmodule
                have hqZ :=
                  Submodule.finrank_quotient_add_finrank (LieAlgebra.center F g).toSubmodule
                have hmono := Submodule.finrank_mono hC_le_Z
                omega
              exfalso
              exact habel (isLieAbelian_of_center_codim_le_one hZ_cod1)
        · have hcodim_ge2 : 2 ≤ Module.finrank F (I.toSubmodule ⧸ J_in_I) := by omega
          have hgen_sub2 : LieSubalgebra.lieSpan F I {x : I | finBreadth F x ≤ n - 2} = ⊤ := by
            by_contra hne_top
            let L := LieSubalgebra.lieSpan F I {x : I | finBreadth F x ≤ n - 2}
            let ι2 := Option ι
            let S_cov2 : ι2 → LieSubalgebra F I := Option.rec L H_sub
            have hcard_S2 : Fintype.card ι2 = Fintype.card F + 1 := by
              simp [ι2, hcard]
            have hprop_S2 : ∀ j : ι2, S_cov2 j ≠ ⊤ := by
              rintro (_ | i)
              · exact hne_top
              · exact hH_sub_ne i
            have hcov_S2 : (⋃ j : ι2, SetLike.coe (S_cov2 j)) = Set.univ := by
              ext x
              simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
              by_cases hxJ : x ∈ J_I
              · exact ⟨some i₁, by simp [S_cov2, H_sub, hxJ]⟩
              · by_cases hxK : ∃ j : ι', x ∈ K j.1
                · obtain ⟨j, hj⟩ := hxK
                  exact ⟨some j.1, by simp [S_cov2, H_sub, j.2, hj]⟩
                · push Not at hxK
                  exact ⟨none, LieSubalgebra.subset_lieSpan (hbr_outside x hxJ hxK)⟩
            have hcodim2 := covering_eq_card_add_one_codim_one hcard_S2 S_cov2 hprop_S2 hcov_S2
            have hJI_codim1 : Module.finrank F (I ⧸ J_I.toSubmodule) = 1 := by
              have h := hcodim2 (some i₁)
              have hsub_eq : (S_cov2 (some i₁)).toSubmodule = J_I.toSubmodule := by
                simp only [S_cov2, H_sub, ↓reduceIte]
              have heq_f := LinearEquiv.finrank_eq
                (Submodule.Quotient.equiv (S_cov2 (some i₁)).toSubmodule J_I.toSubmodule
                  (LinearEquiv.refl F I) (by
                    rw [LinearEquiv.refl_toLinearMap, Submodule.map_id]; exact hsub_eq))
              omega
            change Module.finrank F (I.toSubmodule ⧸ J_in_I) = 1 at hJI_codim1
            omega
          have hIH := ih (Module.finrank F I) hdim_I_lt (n := n - 1) (k := n - 2)
            (by omega) hcard H_sub hH_sub_ne hcov_sub hgen_sub2 rfl
          have hlem24 := finrank_derivedSeries_le_breadth_add I hI_codim ha_notI
          have harith := tri_arith_step_ge_two n hn2
          omega

/-- **Theorem 5.1**: Let `g` be a nilpotent Lie algebra over a finite field `F`, and let `n ≤ k + 1`
be non-negative integers. Suppose that `{x ∈ g | n ≤ b(x)}` can be covered by `|F|` proper Lie
subalgebras of `g`, and `{x ∈ g | b(x) ≤ k}` generates `g`. Then `dim [g, g] ≤ (n-1)(n-2)/2 + k`. -/
theorem derivedDim_le_of_card_covering_and_gen [LieRing.IsNilpotent g] [Fintype F]
    {n k : ℕ} (hnk : n ≤ k + 1)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Fintype.card F)
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤)
    (hcov : ∀ x : g, (n : ℕ∞) ≤ breadth F x → ∃ i, x ∈ H i)
    (hgen : LieSubalgebra.lieSpan F g {x : g | breadth F x ≤ (k : ℕ∞)} = ⊤) :
    derivedDim F g ≤ (((n - 1) * (n - 2) / 2 + k : ℕ) : ℕ∞) := by
  by_contra hgt
  push Not at hgt
  let M := (n - 1) * (n - 2) / 2 + k
  have hm : ((M + 1 : ℕ) : ℕ∞) ≤ derivedDim F g := Order.add_one_le_of_lt hgt
  obtain ⟨g₀, hfin_g₀, hder_g₀, hprop_g₀, hgen_g₀⟩ :=
    exists_finiteDimensional_reduction_of_covering_and_gen hm H hprop
      {x : g | breadth F x ≤ (k : ℕ∞)} hgen
  have : LieRing.IsNilpotent g₀ := isNilpotent_subalgebra g₀
  let H₀ : ι → LieSubalgebra F g₀ := fun i => (H i).comap g₀.incl
  have hcov_g₀ : ∀ x : g₀, n ≤ finBreadth F x → ∃ i, x ∈ H₀ i := by
    intro x hx
    have h1 : (n : ℕ∞) ≤ breadth F x := by
      rw [breadth_eq_finBreadth]; exact Nat.cast_le.mpr hx
    exact hcov (x : g) (h1.trans (breadth_subalgebra_le x))
  have hgen_g₀' : LieSubalgebra.lieSpan F g₀ {x : g₀ | finBreadth F x ≤ k} = ⊤ := by
    refine le_top.antisymm ?_
    rw [← hgen_g₀, LieSubalgebra.lieSpan_le]
    intro x hx
    have h2 : breadth F x ≤ (k : ℕ∞) := (breadth_subalgebra_le x).trans hx
    rw [breadth_eq_finBreadth] at h2
    exact LieSubalgebra.subset_lieSpan (Nat.cast_le.mp h2)
  have hbound := finrank_derivedSeries_le_of_card_covering_and_gen hnk hcard H₀ hprop_g₀
    hcov_g₀ hgen_g₀'
  omega

/-- **Theorem 1.3**: Let `g` be a nilpotent Lie algebra over `𝔽₂` (`|F| = 2`) with
`dim [g, g] > n(n - 1)/2`. Then `{x ∈ g | n ≤ b(x)}` cannot be covered by two proper Lie
subalgebras `H₁, H₂` of `g` such that `H₂` has codimension at least `2` in `g`. -/
theorem not_covering_two_codim_ge_two_of_fintype_card_eq_two [LieRing.IsNilpotent g]
    [Fintype F] (hF : Fintype.card F = 2) {n : ℕ}
    (hder : ((n * (n - 1) / 2 : ℕ) : ℕ∞) < derivedDim F g)
    (H₁ H₂ : LieSubalgebra F g) (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤)
    (hcodim₂ : ¬ FiniteDimensional F (g ⧸ H₂.toSubmodule) ∨
      2 ≤ Module.finrank F (g ⧸ H₂.toSubmodule)) :
    ¬ ∀ x : g, (n : ℕ∞) ≤ breadth F x → x ∈ H₁ ∨ x ∈ H₂ := by
  intro hcov
  have hm : ((n * (n - 1) / 2 + 1 : ℕ) : ℕ∞) ≤ derivedDim F g := Order.add_one_le_of_lt hder
  obtain ⟨S₁, hS₁⟩ := exists_finset_finrank_derivedSeries_ge (F := F) (g := g) hm
  have hex_y₁ : ∃ y₁ : g, y₁ ∉ H₁ := by
    by_contra hall
    push Not at hall
    exact hH₁ (le_top.antisymm (fun x _ => hall x))
  obtain ⟨y₁, hy₁_not⟩ := hex_y₁
  have hex_y₂ : ∃ y₂a y₂b : g, y₂a ∉ H₂ ∧ ∀ r : F, y₂b - r • y₂a ∉ H₂ := by
    let Q := g ⧸ H₂.toSubmodule
    have hQ_nt : Nontrivial Q := (Submodule.Quotient.nontrivial_iff (p := H₂.toSubmodule)).mpr
      (fun htop => hH₂ (LieSubalgebra.toSubmodule_injective htop))
    obtain ⟨q₁, hq₁_ne⟩ := exists_ne (0 : Q)
    have hspan_ne : (F ∙ q₁) ≠ ⊤ := by
      intro htop
      rcases hcodim₂ with hinf | hge2
      · apply hinf
        have hfin1 : FiniteDimensional F (F ∙ q₁) := inferInstance
        have hfin_top : FiniteDimensional F (⊤ : Submodule F Q) := htop ▸ hfin1
        exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := F) (M := Q))
      · have hfin1 : Module.finrank F (F ∙ q₁) = 1 := finrank_span_singleton (K := F) hq₁_ne
        have htop_eq : Module.finrank F (⊤ : Submodule F Q) =
            Module.finrank F (g ⧸ H₂.toSubmodule) :=
          LinearEquiv.finrank_eq (Submodule.topEquiv (R := F) (M := Q))
        have h1 : Module.finrank F (g ⧸ H₂.toSubmodule) = 1 := by
          rw [← htop_eq, ← htop, hfin1]
        omega
    obtain ⟨q₂, hq₂_notMem⟩ : ∃ q₂ : Q, q₂ ∉ F ∙ q₁ := by
      by_contra hall
      push Not at hall
      exact hspan_ne ((Submodule.eq_top_iff' (p := F ∙ q₁)).mpr hall)
    obtain ⟨y₂a, hy₂a⟩ := Submodule.Quotient.mk_surjective H₂.toSubmodule q₁
    obtain ⟨y₂b, hy₂b⟩ := Submodule.Quotient.mk_surjective H₂.toSubmodule q₂
    refine ⟨y₂a, y₂b, fun hm_a => hq₁_ne (hy₂a ▸ (Submodule.Quotient.mk_eq_zero _).mpr hm_a), ?_⟩
    intro r hm_b
    apply hq₂_notMem
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    have hq0 : q₂ - r • q₁ = 0 := by
      rw [← hy₂a, ← hy₂b, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero]
      exact hm_b
    exact (sub_eq_zero.mp hq0).symm
  obtain ⟨y₂a, y₂b, hy₂a_not, hy₂b_not⟩ := hex_y₂
  classical
  let S : Finset g := S₁ ∪ {y₁, y₂a, y₂b}
  let g₀ := LieSubalgebra.lieSpan F g (S : Set g)
  have hfin_g₀ : FiniteDimensional F g₀ := finiteDimensional_lieSpan_of_finite S.finite_toSet
  have : LieRing.IsNilpotent g₀ := isNilpotent_subalgebra g₀
  have hS_mem : ∀ z ∈ S, z ∈ g₀ := fun z hz => LieSubalgebra.subset_lieSpan hz
  have hder_g₀ : n * (n - 1) / 2 + 1 ≤ Module.finrank F (LieAlgebra.derivedSeries F g₀ 1) := by
    have hsub : LieSubalgebra.lieSpan F g (S₁ : Set g) ≤ g₀ :=
      LieSubalgebra.lieSpan_mono (Finset.coe_subset.mpr Finset.subset_union_left)
    let L₀ : LieSubalgebra F g₀ := (LieSubalgebra.lieSpan F g (S₁ : Set g)).comap g₀.incl
    have heq_rank : Module.finrank F (LieAlgebra.derivedSeries F L₀ 1) =
        Module.finrank F
          (LieAlgebra.derivedSeries F (LieSubalgebra.lieSpan F g (S₁ : Set g)) 1) := by
      let ψ : (LieAlgebra.derivedSeries F L₀ 1).toSubmodule →ₗ[F]
          (LieAlgebra.derivedSeries F (LieSubalgebra.lieSpan F g (S₁ : Set g)) 1).toSubmodule :=
        { toFun := fun z => ⟨⟨z.1.1.1, z.1.2⟩, by
            have hw : z.1 ∈ (LieAlgebra.derivedSeries F L₀ 1 : Submodule F L₀) := z.2
            rw [LieAlgebra.coe_derivedSeries_one_eq] at hw
            refine Submodule.span_induction (R := F)
              (p := fun w _ => (⟨w.1.1, w.2⟩ : LieSubalgebra.lieSpan F g (S₁ : Set g)) ∈
                (LieAlgebra.derivedSeries F (LieSubalgebra.lieSpan F g (S₁ : Set g)) 1 :
                  Submodule F (LieSubalgebra.lieSpan F g (S₁ : Set g))))
              ?_ (Submodule.zero_mem _) (fun _ _ _ _ hu hv => Submodule.add_mem _ hu hv)
              (fun r _ _ hu => Submodule.smul_mem _ r hu) hw
            rintro _ ⟨a, b, rfl⟩
            rw [LieAlgebra.coe_derivedSeries_one_eq]
            exact Submodule.subset_span ⟨⟨a.1.1, a.2⟩, ⟨b.1.1, b.2⟩, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hbij : Function.Bijective ψ :=
        ⟨fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun u => (u.1 : g)) hab))),
         fun ⟨⟨x, hx⟩, hz⟩ => by
          have hu : (⟨x, hx⟩ : LieSubalgebra.lieSpan F g (S₁ : Set g)) ∈
              (LieAlgebra.derivedSeries F (LieSubalgebra.lieSpan F g (S₁ : Set g)) 1 :
                Submodule F (LieSubalgebra.lieSpan F g (S₁ : Set g))) := hz
          have mem_of_span : ∀ {w : LieSubalgebra.lieSpan F g (S₁ : Set g)},
              w ∈ Submodule.span F {z : LieSubalgebra.lieSpan F g (S₁ : Set g) |
                ∃ a b, ⁅a, b⁆ = z} →
              w ∈ (LieAlgebra.derivedSeries F (LieSubalgebra.lieSpan F g (S₁ : Set g)) 1 :
                Submodule F (LieSubalgebra.lieSpan F g (S₁ : Set g))) :=
            fun hw => (SetLike.ext_iff.mp (LieAlgebra.coe_derivedSeries_one_eq F _) _).mpr hw
          rw [LieAlgebra.coe_derivedSeries_one_eq] at hu
          refine Submodule.span_induction (R := F)
            (p := fun w hw => ∃ a, ψ a = ⟨w, mem_of_span hw⟩)
            ?_ ⟨⟨0, Submodule.zero_mem _⟩, rfl⟩
            (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ =>
              ⟨⟨w₁.1 + w₂.1, Submodule.add_mem _ w₁.2 w₂.2⟩,
                Subtype.ext (Subtype.ext (congrArg₂ (· + ·)
                  (congrArg (fun u => (u.1 : g)) hw₁) (congrArg (fun u => (u.1 : g)) hw₂)))⟩)
            (fun r _ _ ⟨w, hw⟩ =>
              ⟨⟨r • w.1, Submodule.smul_mem _ r w.2⟩,
                Subtype.ext (Subtype.ext (congrArg (r • ·)
                  (congrArg (fun u => (u.1 : g)) hw)))⟩) hu
          rintro _ ⟨a, b, rfl⟩
          refine ⟨⟨⁅(⟨⟨a.1, hsub a.2⟩, a.2⟩ : L₀), (⟨⟨b.1, hsub b.2⟩, b.2⟩ : L₀)⁆, ?_⟩, rfl⟩
          change ⁅(⟨⟨a.1, hsub a.2⟩, a.2⟩ : L₀), (⟨⟨b.1, hsub b.2⟩, b.2⟩ : L₀)⁆ ∈
            (LieAlgebra.derivedSeries F L₀ 1 : Submodule F L₀)
          rw [LieAlgebra.coe_derivedSeries_one_eq]
          exact Submodule.subset_span ⟨⟨⟨a.1, hsub a.2⟩, a.2⟩, ⟨⟨b.1, hsub b.2⟩, b.2⟩, rfl⟩⟩
      exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ hbij)
    exact hS₁.trans (heq_rank ▸ finrank_derivedSeries_le_of_le L₀)
  let K₁ : LieSubalgebra F g₀ := H₁.comap g₀.incl
  let K₂ : LieSubalgebra F g₀ := H₂.comap g₀.incl
  have hy₁_g₀ : y₁ ∈ g₀ := hS_mem y₁ (by simp [S])
  have hy₂a_g₀ : y₂a ∈ g₀ := hS_mem y₂a (by simp [S])
  have hy₂b_g₀ : y₂b ∈ g₀ := hS_mem y₂b (by simp [S])
  have hK₁ : K₁ ≠ ⊤ := by
    intro htop
    have hm : (⟨y₁, hy₁_g₀⟩ : g₀) ∈ (⊤ : LieSubalgebra F g₀) := trivial
    rw [← htop] at hm
    exact hy₁_not hm
  have hK₂ : K₂ ≠ ⊤ := by
    intro htop
    have hm : (⟨y₂a, hy₂a_g₀⟩ : g₀) ∈ (⊤ : LieSubalgebra F g₀) := trivial
    rw [← htop] at hm
    exact hy₂a_not hm
  have hK₂_codim : 2 ≤ Module.finrank F (g₀ ⧸ K₂.toSubmodule) := by
    by_contra hlt2
    have hle1 : Module.finrank F (g₀ ⧸ K₂.toSubmodule) ≤ 1 := by omega
    have hpos : 0 < Module.finrank F (g₀ ⧸ K₂.toSubmodule) := by
      by_contra h0
      have hz : Module.finrank F (g₀ ⧸ K₂.toSubmodule) = 0 := by omega
      have hsub : Subsingleton (g₀ ⧸ K₂.toSubmodule) := Module.finrank_zero_iff.mp hz
      exact hK₂ (LieSubalgebra.toSubmodule_injective
        ((Submodule.Quotient.subsingleton_iff (p := K₂.toSubmodule)).mp hsub))
    have h1 : Module.finrank F (g₀ ⧸ K₂.toSubmodule) = 1 := by omega
    obtain ⟨v, hv⟩ := exists_span_eq_top_of_finrank_eq_one' h1
    let qa : g₀ ⧸ K₂.toSubmodule := Submodule.Quotient.mk ⟨y₂a, hy₂a_g₀⟩
    let qb : g₀ ⧸ K₂.toSubmodule := Submodule.Quotient.mk ⟨y₂b, hy₂b_g₀⟩
    have hqa_ne : qa ≠ 0 := fun h0 =>
      hy₂a_not ((Submodule.Quotient.mk_eq_zero K₂.toSubmodule).mp h0)
    obtain ⟨ra, hra⟩ := hv qa
    obtain ⟨rb, hrb⟩ := hv qb
    have hra0 : ra ≠ 0 := fun h0 => hqa_ne (by rw [← hra, h0, zero_smul])
    let r : F := rb * ra⁻¹
    have hdiff_q : qb - r • qa = 0 := by
      rw [← hrb, ← hra, smul_smul, mul_assoc, inv_mul_cancel₀ hra0, mul_one, sub_self]
    have hdiff_mem : (⟨y₂b, hy₂b_g₀⟩ : g₀) - r • ⟨y₂a, hy₂a_g₀⟩ ∈ K₂.toSubmodule :=
      (Submodule.Quotient.mk_eq_zero K₂.toSubmodule).mp hdiff_q
    exact hy₂b_not r hdiff_mem
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    let H_pair : Bool → LieSubalgebra F g₀ := fun b => cond b K₁ K₂
    obtain ⟨x, hx⟩ := covering_not_card_le (by simp [hF] : Fintype.card Bool ≤ Fintype.card F)
      H_pair (fun b => by cases b <;> simp [H_pair, hK₁, hK₂])
    rcases hcov (x : g) (by simp) with h1 | h2
    · exact hx (Set.mem_iUnion.mpr ⟨true, h1⟩)
    · exact hx (Set.mem_iUnion.mpr ⟨false, h2⟩)
  have hcov_g₀ : ∀ x : g₀, n ≤ finBreadth F x → x ∈ K₁ ∨ x ∈ K₂ := by
    intro x hx
    have h1 : (n : ℕ∞) ≤ breadth F x := by
      rw [breadth_eq_finBreadth]; exact Nat.cast_le.mpr hx
    exact hcov (x : g) (h1.trans (breadth_subalgebra_le x))
  have hgen_g₀ : LieSubalgebra.lieSpan F g₀ {x : g₀ | finBreadth F x ≤ n - 1} = ⊤ := by
    by_contra hne_top
    let L := LieSubalgebra.lieSpan F g₀ {x : g₀ | finBreadth F x ≤ n - 1}
    have hL_ne : L ≠ ⊤ := hne_top
    let H3 : Fin 3 → LieSubalgebra F g₀ := ![L, K₁, K₂]
    have hcard3 : Fintype.card (Fin 3) = Fintype.card F + 1 := by simp [hF]
    have hprop3 : ∀ i : Fin 3, H3 i ≠ ⊤ := by
      intro i
      fin_cases i <;> simp [H3, hL_ne, hK₁, hK₂]
    have hcov3 : (⋃ i : Fin 3, (H3 i : Set g₀)) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
      by_cases h1 : x ∈ K₁
      · exact ⟨1, h1⟩
      · by_cases h2 : x ∈ K₂
        · exact ⟨2, h2⟩
        · have hle : finBreadth F x ≤ n - 1 := by
            by_contra hgt
            rcases hcov_g₀ x (by omega) with hk1 | hk2
            · exact h1 hk1
            · exact h2 hk2
          exact ⟨0, LieSubalgebra.subset_lieSpan hle⟩
    have hcodim3 := covering_eq_card_add_one_codim_one hcard3 H3 hprop3 hcov3
    have hK₂_1 : Module.finrank F (g₀ ⧸ K₂.toSubmodule) = 1 := by
      have h2 := hcodim3 2
      dsimp [H3] at h2
      exact h2
    omega
  let H_pair : Bool → LieSubalgebra F g₀ := fun b => cond b K₁ K₂
  have hbound := finrank_derivedSeries_le_of_card_covering_and_gen (n := n) (k := n - 1)
    (by omega) (by simp [hF] : Fintype.card Bool = Fintype.card F)
    H_pair (fun b => by cases b <;> simp [H_pair, hK₁, hK₂])
    (fun x hx => by
      rcases hcov_g₀ x hx with h1 | h2
      · exact ⟨true, h1⟩
      · exact ⟨false, h2⟩)
    hgen_g₀
  have harith : (n - 1) * (n - 2) / 2 + (n - 1) = n * (n - 1) / 2 := by
    have h := tri_arith_step_ge_two (n + 1) (by omega)
    simpa using h
  omega

/-- **Remark 5.1**: Theorem 1.2 (`|F| ≠ 2`) follows directly from Theorem 5.1 by adding the
proper subalgebra generated by `{x | b(x) ≤ n - 1}` when it is proper. -/
theorem not_covering_card_sub_one_of_theorem_five_one [LieRing.IsNilpotent g]
    [Fintype F] (hF : Fintype.card F ≠ 2) {n : ℕ}
    (hder : ((n * (n - 1) / 2 : ℕ) : ℕ∞) < derivedDim F g)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Fintype.card F - 1)
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤) :
    ¬ ∀ x : g, (n : ℕ∞) ≤ breadth F x → ∃ i, x ∈ H i := by
  intro hcov
  have hF3 : 3 ≤ Fintype.card F := by
    have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hm : ((1 : ℕ) : ℕ∞) ≤ derivedDim F g := Order.add_one_le_of_lt hder
    obtain ⟨g₀, hfin_g₀, _, hprop_g₀⟩ :=
      exists_finiteDimensional_reduction_of_covering hm H hprop
    obtain ⟨x, hx⟩ := covering_not_card_le (by omega : Fintype.card ι ≤ Fintype.card F)
      (fun i => (H i).comap g₀.incl) hprop_g₀
    obtain ⟨i, hi⟩ := hcov (x : g) (by simp)
    exact hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let L : LieSubalgebra F g := LieSubalgebra.lieSpan F g {x : g | breadth F x ≤ ((n - 1 : ℕ) : ℕ∞)}
  by_cases hL : L = ⊤
  · have hι_ne : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let ι' := Option ι
    let H' : ι' → LieSubalgebra F g := Option.rec (H (Classical.arbitrary ι)) H
    have hcard' : Fintype.card ι' = Fintype.card F := by
      simp [ι', hcard]; omega
    have hprop' : ∀ j : ι', H' j ≠ ⊤ := by
      rintro (_ | i)
      · exact hprop _
      · exact hprop i
    have hcov' : ∀ x : g, (n : ℕ∞) ≤ breadth F x → ∃ j : ι', x ∈ H' j := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      exact ⟨some i, hi⟩
    have hbound := derivedDim_le_of_card_covering_and_gen (n := n) (k := n - 1)
      (by omega) hcard' H' hprop' hcov' hL
    have harith : (n - 1) * (n - 2) / 2 + (n - 1) = n * (n - 1) / 2 := by
      have h := tri_arith_step_ge_two (n + 1) (by omega)
      simpa using h
    rw [harith] at hbound
    exact not_lt_of_ge hbound hder
  · let ι' := Option ι
    let H' : ι' → LieSubalgebra F g := Option.rec L H
    have hcard' : Fintype.card ι' = Fintype.card F := by
      simp [ι', hcard]; omega
    have hprop' : ∀ j : ι', H' j ≠ ⊤ := by
      rintro (_ | i)
      · exact hL
      · exact hprop i
    have hcov' : ∀ x : g, (n : ℕ∞) ≤ breadth F x → ∃ j : ι', x ∈ H' j := by
      intro x hx
      obtain ⟨i, hi⟩ := hcov x hx
      exact ⟨some i, hi⟩
    have hgen' : LieSubalgebra.lieSpan F g {x : g | breadth F x ≤ ((n - 1 : ℕ) : ℕ∞)} = ⊤ := by
      by_contra hne_top
      have hm : ((n * (n - 1) / 2 + 1 : ℕ) : ℕ∞) ≤ derivedDim F g := Order.add_one_le_of_lt hder
      obtain ⟨g₀, hfin_g₀, _, hprop_g₀⟩ :=
        exists_finiteDimensional_reduction_of_covering hm H' hprop'
      obtain ⟨x, hx⟩ := covering_not_card_le (le_of_eq hcard')
        (fun j => (H' j).comap g₀.incl) hprop_g₀
      by_cases hxn : (n : ℕ∞) ≤ breadth F (x : g)
      · obtain ⟨j, hj⟩ := hcov' (x : g) hxn
        exact hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
      · have hlt : breadth F (x : g) < (n : ℕ∞) := lt_of_not_ge hxn
        have hle_n1 : breadth F (x : g) ≤ ((n - 1 : ℕ) : ℕ∞) := by
          rcases eq_top_or_lt_top (breadth F (x : g)) with htop | hlt_top
          · rw [htop] at hlt; exact False.elim (not_lt_of_ge le_top hlt)
          · obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
            rw [← hm_eq] at hlt ⊢
            exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
        exact hx (Set.mem_iUnion.mpr ⟨none, LieSubalgebra.subset_lieSpan hle_n1⟩)
    have hbound := derivedDim_le_of_card_covering_and_gen (n := n) (k := n - 1)
      (by omega) hcard' H' hprop' hcov' hgen'
    have harith : (n - 1) * (n - 2) / 2 + (n - 1) = n * (n - 1) / 2 := by
      have h := tri_arith_step_ge_two (n + 1) (by omega)
      simpa using h
    rw [harith] at hbound
    exact not_lt_of_ge hbound hder

end FiniteFieldTheorems

end Papers.arxiv_1901_09540
