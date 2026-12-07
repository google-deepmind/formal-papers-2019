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
public import Papers.arxiv_1901_09540.FiniteFieldTheorems
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup

/-!
# Main Theorems and Conjectures (Theorems 1.1, 1.2, Conjectures 1.1, 1.2)

Formalization of the headline theorems and conjectures of Alexander Skutin's *Proof of a Conjecture
of Wiegold for nilpotent Lie algebras* (`arXiv:1901.09540`).

## Main declarations

- `Papers.arxiv_1901_09540.WiegoldPGroupConjecture`: Wiegold's conjecture for finite `p`-groups
  (**Conjecture 1.1**).
- `Papers.arxiv_1901_09540.WiegoldNilpotentLieConjecture`: Wiegold's conjecture for nilpotent Lie
  algebras over an arbitrary field (**Conjecture 1.2**).
- `Papers.arxiv_1901_09540.not_covering_finite_of_infinite`: over an infinite field `F`, if
  `dim [g, g] > n(n - 1)/2`, `{x ∈ g | n ≤ b(x)}` cannot be covered by finitely many proper Lie
  subalgebras (**Theorem 1.1**).
- `Papers.arxiv_1901_09540.not_covering_card_sub_one_of_finite`: over a finite field `F ≠ 𝔽₂`,
  if `dim [g, g] > n(n - 1)/2`, `{x ∈ g | n ≤ b(x)}` cannot be covered by `|F| - 1` proper Lie
  subalgebras (**Theorem 1.2**).
- `Papers.arxiv_1901_09540.wiegoldNilpotentLieConjecture_holds`: complete confirmation of
  **Conjecture 1.2** over every field `F`.

## Source correspondence

- `main.tex`, Section 1: Conjecture 1.1 (lines 39–43), Conjecture 1.2
  (lines 53–57), Theorem 1.1 (lines 61–65), Theorem 1.2 (lines 67–71); Section 3: Proof of
  Theorem 1.1 (lines 137–141); Section 4: Proof of Theorem 1.2 (lines 143–145).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1901_09540

section InfiniteFieldHelpers

private theorem exists_notMem_iUnion_submodule_of_infinite {F : Type*} {V : Type*}
    [Field F] [Infinite F] [AddCommGroup V] [Module F V] {ι : Type*} [Finite ι]
    (S : ι → Submodule F V) (hprop : ∀ i, S i ≠ ⊤) :
    ∃ x : V, x ∉ ⋃ i, (S i : Set V) := by
  classical
  have hfin_inst := Fintype.ofFinite ι
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m := ⟨_, rfl⟩
  induction m generalizing ι hfin_inst with
  | zero =>
      have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
      refine ⟨0, ?_⟩
      simp
  | succ m ih =>
      by_contra hall
      push Not at hall
      have hcov : ∀ x : V, ∃ i, x ∈ S i := fun x => Set.mem_iUnion.mp (hall x)
      have hι_ne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hι_ne
      have hex_y : ∃ y : V, y ∉ S i₀ := by
        by_contra hy
        push Not at hy
        exact hprop i₀ ((Submodule.eq_top_iff' (p := S i₀)).mpr hy)
      obtain ⟨y, hy⟩ := hex_y
      let ι' := {i : ι // i ≠ i₀}
      have hcard_ι' : Fintype.card ι' = m := by
        have heq : Fintype.card ι' = (Finset.univ.erase i₀).card := by
          rw [← Finset.filter_ne']
          exact Fintype.card_subtype (· ≠ i₀)
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
        omega
      obtain ⟨x, hx⟩ :=
        ih (ι := ι') (hfin_inst := inferInstance)
          (fun i : ι' => S i.1) (fun i => hprop i.1) hcard_ι'
      have hx_i₀ : x ∈ S i₀ := by
        obtain ⟨i, hxi⟩ := hcov x
        by_cases hi : i = i₀
        · exact hi ▸ hxi
        · exact False.elim (hx (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩))
      have hnot_i₀ : ∀ c : F, y + c • x ∉ S i₀ := by
        intro c hc
        apply hy
        have : y = (y + c • x) - c • x := by abel
        rw [this]
        exact (S i₀).sub_mem hc ((S i₀).smul_mem c hx_i₀)
      let f : F → ι' := fun c =>
        let h := hcov (y + c • x)
        ⟨Classical.choose h, fun heq => hnot_i₀ c (heq ▸ Classical.choose_spec h)⟩
      have hf_mem : ∀ c : F, y + c • x ∈ S (f c).1 := fun c =>
        Classical.choose_spec (hcov (y + c • x))
      obtain ⟨c₁, c₂, hc₁₂, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
      let j := f c₁
      have hm₁ : y + c₁ • x ∈ S j.1 := hf_mem c₁
      have hm₂ : y + c₂ • x ∈ S j.1 := by
        have := hf_mem c₂
        rwa [← hfeq] at this
      have hdiff : (c₁ - c₂) • x ∈ S j.1 := by
        have : (c₁ - c₂) • x = (y + c₁ • x) - (y + c₂ • x) := by rw [sub_smul]; abel
        rw [this]
        exact (S j.1).sub_mem hm₁ hm₂
      have hx_j : x ∈ S j.1 := ((S j.1).smul_mem_iff (sub_ne_zero.mpr hc₁₂)).mp hdiff
      exact hx (Set.mem_iUnion.mpr ⟨j, hx_j⟩)

private theorem tri_arith_step_infinite (n : ℕ) (hn : 1 ≤ n) :
    (n - 1) + (n - 1) * (n - 2) / 2 = n * (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m - 1 = m := by omega
  have h2 : 1 + m - 2 = m - 1 := by omega
  rw [h1, h2]
  have hmul : (1 + m) * m = 2 * m + m * (m - 1) := by
    cases m with
    | zero => simp
    | succ k =>
        have : k + 1 - 1 = k := by omega
        rw [this]
        ring
  rw [hmul, Nat.mul_add_div (by omega : 0 < 2), add_comm]

end InfiniteFieldHelpers

section MainTheorems

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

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

private theorem finBreadth_subalgebra_eq (g₀ : LieSubalgebra F g)
    [FiniteDimensional F g₀] (x : g₀) :
    finBreadth F x = finBreadthIn g₀ (x : g) := by
  rw [finBreadth_eq_finrank_range, finBreadthIn_eq_finrank_range]
  have hle : (LinearMap.range (LieAlgebra.ad F g₀ x : g₀ →ₗ[F] g₀)).map g₀.incl.toLinearMap ≤
      LinearMap.range (adIn g₀ (x : g)) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨y, ?_⟩
    rw [adIn_apply]
    rfl
  have hge : LinearMap.range (adIn g₀ (x : g)) ≤
      (LinearMap.range (LieAlgebra.ad F g₀ x : g₀ →ₗ[F] g₀)).map g₀.incl.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    refine ⟨⁅x, y⁆, ⟨y, rfl⟩, ?_⟩
    rw [adIn_apply]
    rfl
  have heq_sub := le_antisymm hle hge
  have heq := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective g₀.incl.toLinearMap Subtype.coe_injective
      (LinearMap.range (LieAlgebra.ad F g₀ x : g₀ →ₗ[F] g₀)))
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

private theorem breadth_subalgebra_le (g₀ : LieSubalgebra F g) [FiniteDimensional F g₀] (x : g₀) :
    breadth F x ≤ breadth F (x : g) := by
  rw [breadth_eq_finBreadth, finBreadth_subalgebra_eq g₀ x, ← breadthIn_eq_finBreadthIn]
  exact breadthIn_le_breadth g₀ (x : g)

/-- Finite-dimensional inductive core of **Theorem 1.1**: over an infinite field `F`, if
`{x ∈ g | n ≤ b(x)}` is covered by finitely many proper Lie subalgebras of a finite-dimensional
nilpotent Lie algebra `g`, then `dim [g, g] ≤ n(n - 1)/2`. -/
theorem finrank_derivedSeries_le_of_finite_covering_of_infinite [FiniteDimensional F g]
    [LieRing.IsNilpotent g] [Infinite F] {n : ℕ} {ι : Type*} [Finite ι]
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤)
    (hcov : ∀ x : g, n ≤ finBreadth F x → ∃ i, x ∈ H i) :
    Module.finrank F (LieAlgebra.derivedSeries F g 1) ≤ n * (n - 1) / 2 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank F g = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing g n ι with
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
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨x, hx⟩ := exists_notMem_iUnion_submodule_of_infinite
          (fun i => (H i : Submodule F g))
          (fun i htop => hprop i (LieSubalgebra.toSubmodule_injective htop))
        obtain ⟨i, hxi⟩ := hcov x (Nat.zero_le _)
        exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)
      have hex_ideal : ∀ i : ι, ∃ J : LieIdeal F g,
          H i ≤ J.toLieSubalgebra ∧ Module.finrank F (g ⧸ J.toSubmodule) = 1 :=
        fun i => exists_codim_one_ideal_ge (hprop i)
      let H₀ : ι → LieIdeal F g := fun i => Classical.choose (hex_ideal i)
      have hH₀_ge : ∀ i, H i ≤ (H₀ i).toLieSubalgebra :=
        fun i => (Classical.choose_spec (hex_ideal i)).1
      have hH₀_codim : ∀ i, Module.finrank F (g ⧸ (H₀ i).toSubmodule) = 1 :=
        fun i => (Classical.choose_spec (hex_ideal i)).2
      obtain ⟨I, hI_codim, hI_ne⟩ := exists_codim_one_ideal_notMem_of_infinite habel H₀
      let K : ι → LieSubalgebra F I := fun i => (H₀ i).toLieSubalgebra.comap I.toLieSubalgebra.incl
      have hK_ne : ∀ i, K i ≠ ⊤ := by
        intro i htop
        have hI_le : I.toSubmodule ≤ (H₀ i).toSubmodule := by
          intro x hx
          have : (⟨x, hx⟩ : I) ∈ (⊤ : LieSubalgebra F I) := trivial
          rw [← htop] at this
          exact this
        have hqI := Submodule.finrank_quotient_add_finrank I.toSubmodule
        have hqH := Submodule.finrank_quotient_add_finrank (H₀ i).toSubmodule
        have h1 := hI_codim
        have h2 := hH₀_codim i
        exact hI_ne i (LieSubmodule.toSubmodule_injective
          (Submodule.eq_of_le_of_finrank_eq hI_le (by omega)))
      have hfin_I : FiniteDimensional F I := inferInstance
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
          have hle_g : finBreadth F x ≤ finBreadth F (x : g) :=
            (finBreadth_ideal_eq I x).trans_le
              (finBreadthIn_le_finBreadth I.toLieSubalgebra (x : g))
          obtain ⟨i, hi⟩ := hcov (x : g) (hx.trans hle_g)
          exact ⟨i, hH₀_ge i hi⟩
        have : LieRing.IsNilpotent I := isNilpotent_subalgebra I.toLieSubalgebra
        exact ih (Module.finrank F I) hdim_I_lt K hK_ne hcov_I rfl
      · let J_I : LieSubalgebra F I := J.toLieSubalgebra.comap I.toLieSubalgebra.incl
        have hJI_ne : J_I ≠ ⊤ := by
          intro htop
          apply hJI
          refine le_antisymm hJ_le_I fun x hx => ?_
          have : (⟨x, hx⟩ : I) ∈ (⊤ : LieSubalgebra F I) := trivial
          rw [← htop] at this
          exact this
        let ι' := Option ι
        let H_sub : ι' → LieSubalgebra F I := Option.rec J_I K
        have hH_sub_ne : ∀ j : ι', H_sub j ≠ ⊤ := by
          rintro (_ | i)
          · exact hJI_ne
          · exact hK_ne i
        have hcov_sub : ∀ x : I, n - 1 ≤ finBreadth F x → ∃ j : ι', x ∈ H_sub j := by
          intro x hx
          by_cases hxJ : x ∈ J_I
          · exact ⟨none, hxJ⟩
          · by_cases hxK : ∃ i, x ∈ K i
            · obtain ⟨i, hi⟩ := hxK
              exact ⟨some i, hi⟩
            · push Not at hxK
              have hx_br_g : finBreadth F (x : g) ≤ n - 1 := by
                by_contra hge
                obtain ⟨i, hi⟩ := hcov (x : g) (by omega)
                exact hxK i (hH₀_ge i hi)
              have hx_ne : finBreadthIn I.toLieSubalgebra (x : g) ≠ finBreadth F (x : g) := by
                intro heq
                apply hxJ
                change (x : g) ∈ J
                exact LieSubmodule.subset_lieSpan ⟨x.2, heq⟩
              have hx_le := finBreadthIn_le_finBreadth I.toLieSubalgebra (x : g)
              have hx_eq : finBreadth F x = finBreadthIn I.toLieSubalgebra (x : g) :=
                finBreadth_ideal_eq I x
              omega
        have : LieRing.IsNilpotent I := isNilpotent_subalgebra I.toLieSubalgebra
        have hIH := ih (Module.finrank F I) hdim_I_lt H_sub hH_sub_ne hcov_sub rfl
        let S_all : Option ι → Submodule F g :=
          Option.rec I.toSubmodule (fun i => (H₀ i).toSubmodule)
        have hS_prop : ∀ j : Option ι, S_all j ≠ ⊤ := by
          rintro (_ | i)
          · intro htop
            have hqI := Submodule.finrank_quotient_add_finrank I.toSubmodule
            have h1 := hI_codim
            have htop' : I.toSubmodule = ⊤ := htop
            have hfin_eq : Module.finrank F I.toSubmodule = Module.finrank F g := by
              rw [htop', finrank_top]
            omega
          · intro htop
            have hqH := Submodule.finrank_quotient_add_finrank (H₀ i).toSubmodule
            have h2 := hH₀_codim i
            have htop' : (H₀ i).toSubmodule = ⊤ := htop
            have hfin_eq : Module.finrank F (H₀ i).toSubmodule = Module.finrank F g := by
              rw [htop', finrank_top]
            omega
        obtain ⟨a, ha⟩ := exists_notMem_iUnion_submodule_of_infinite S_all hS_prop
        have ha_notI : a ∉ I := fun hm => ha (Set.mem_iUnion.mpr ⟨none, hm⟩)
        have ha_notH : ∀ i, a ∉ H₀ i := fun i hm => ha (Set.mem_iUnion.mpr ⟨some i, hm⟩)
        have ha_br : finBreadth F a ≤ n - 1 := by
          by_contra hge
          obtain ⟨i, hi⟩ := hcov a (by omega)
          exact ha_notH i (hH₀_ge i hi)
        have hlem24 := finrank_derivedSeries_le_breadth_add I hI_codim ha_notI
        have harith := tri_arith_step_infinite n hn1
        have hsub2 : n - 1 - 1 = n - 2 := by omega
        rw [hsub2] at hIH
        omega

/-- **Theorem 1.1**: Let `g` be a nilpotent Lie algebra over an infinite field `F` with
`dim [g, g] > n(n - 1)/2` for some non-negative integer `n`. Then the set of elements of `g` of
breadth at least `n` cannot be covered by finitely many proper Lie subalgebras of `g`. -/
theorem not_covering_finite_of_infinite [LieRing.IsNilpotent g] [Infinite F] {n : ℕ}
    (hder : ((n * (n - 1) / 2 : ℕ) : ℕ∞) < derivedDim F g)
    {ι : Type*} [Finite ι] (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤) :
    ¬ ∀ x : g, (n : ℕ∞) ≤ breadth F x → ∃ i, x ∈ H i := by
  intro hcov
  have hm : ((n * (n - 1) / 2 + 1 : ℕ) : ℕ∞) ≤ derivedDim F g := Order.add_one_le_of_lt hder
  obtain ⟨g₀, hfin_g₀, hder_g₀, hprop_g₀⟩ :=
    exists_finiteDimensional_reduction_of_covering hm H hprop
  have : LieRing.IsNilpotent g₀ := isNilpotent_subalgebra g₀
  let H₀ : ι → LieSubalgebra F g₀ := fun i => (H i).comap g₀.incl
  have hcov_g₀ : ∀ x : g₀, n ≤ finBreadth F x → ∃ i, x ∈ H₀ i := by
    intro x hx
    have h1 : (n : ℕ∞) ≤ breadth F x := by
      rw [breadth_eq_finBreadth]; exact Nat.cast_le.mpr hx
    exact hcov (x : g) (h1.trans (breadth_subalgebra_le g₀ x))
  have hbound := finrank_derivedSeries_le_of_finite_covering_of_infinite H₀ hprop_g₀ hcov_g₀
  omega

/-- **Theorem 1.2**: Let `g` be a nilpotent Lie algebra over a finite field `F ≠ 𝔽₂` with
`dim [g, g] > n(n - 1)/2` for some non-negative integer `n`. Then the set of elements of `g` of
breadth at least `n` cannot be covered by `|F| - 1` proper Lie subalgebras of `g`. -/
theorem not_covering_card_sub_one_of_finite [LieRing.IsNilpotent g] [Fintype F]
    (hF : Fintype.card F ≠ 2) {n : ℕ}
    (hder : ((n * (n - 1) / 2 : ℕ) : ℕ∞) < derivedDim F g)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Fintype.card F - 1)
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤) :
    ¬ ∀ x : g, (n : ℕ∞) ≤ breadth F x → ∃ i, x ∈ H i :=
  not_covering_card_sub_one_of_theorem_five_one hF hder hcard H hprop

/-- **Conjecture 1.1 (Wiegold's conjecture for finite `p`-groups)**: Let `G` be a finite `p`-group
and let `|G'| > p^{n(n - 1)/2}` for some non-negative integer `n`. Then `G` is generated by the
elements `x ∈ G` of breadth `b(x) ≥ n`, where `|G : C_G(x)| = p^{b(x)}`. (Note: stated in the
paper's introduction as background context; proved in `arXiv:1804.01745`.) -/
def WiegoldPGroupConjecture.{u} : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type u) [Group G] [Finite G],
    IsPGroup p G →
    ∀ n : ℕ, p ^ (n * (n - 1) / 2) < Nat.card (commutator G) →
    Subgroup.closure
      {x : G | ∃ b : ℕ, n ≤ b ∧ (Subgroup.centralizer ({x} : Set G)).index = p ^ b} = ⊤

@[simp]
theorem wiegoldPGroupConjecture_iff.{u} :
    WiegoldPGroupConjecture.{u} ↔
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type u) [Group G] [Finite G],
        IsPGroup p G →
        ∀ n : ℕ, p ^ (n * (n - 1) / 2) < Nat.card (commutator G) →
        Subgroup.closure
          {x : G | ∃ b : ℕ, n ≤ b ∧ (Subgroup.centralizer ({x} : Set G)).index = p ^ b} = ⊤ :=
  Iff.rfl

/-- **Conjecture 1.2 (Wiegold's conjecture for nilpotent Lie algebras)**: Let `g` be a nilpotent
Lie algebra over a field `F` and let `dim g' > n(n - 1)/2` for some non-negative integer `n`.
Then `g` is generated by the elements of breadth at least `n`. -/
def WiegoldNilpotentLieConjecture.{u, v} : Prop :=
  ∀ (F : Type u) (g : Type v) [Field F] [LieRing g] [LieAlgebra F g] [LieRing.IsNilpotent g]
    (n : ℕ), ((n * (n - 1) / 2 : ℕ) : ℕ∞) < derivedDim F g →
    LieSubalgebra.lieSpan F g {x : g | (n : ℕ∞) ≤ breadth F x} = ⊤

@[simp]
theorem wiegoldNilpotentLieConjecture_iff.{u, v} :
    WiegoldNilpotentLieConjecture.{u, v} ↔
      ∀ (F : Type u) (g : Type v) [Field F] [LieRing g] [LieAlgebra F g] [LieRing.IsNilpotent g]
        (n : ℕ), ((n * (n - 1) / 2 : ℕ) : ℕ∞) < derivedDim F g →
        LieSubalgebra.lieSpan F g {x : g | (n : ℕ∞) ≤ breadth F x} = ⊤ :=
  Iff.rfl

/-- **Confirmation of Conjecture 1.2**: Every nilpotent Lie algebra `g` over an arbitrary field `F`
with `dim [g, g] > n(n - 1)/2` is generated as a Lie algebra by `{x ∈ g | n ≤ b(x)}`. -/
theorem wiegoldNilpotentLieConjecture_holds : WiegoldNilpotentLieConjecture := by
  intro F g _ _ _ _ n hder
  by_contra hne_top
  let L : LieSubalgebra F g := LieSubalgebra.lieSpan F g {x : g | (n : ℕ∞) ≤ breadth F x}
  have hcov_L : ∀ x : g, (n : ℕ∞) ≤ breadth F x → x ∈ L :=
    fun x hx => LieSubalgebra.subset_lieSpan hx
  rcases finite_or_infinite F with hfinF | hinfF
  · have := Fintype.ofFinite F
    by_cases hF2 : Fintype.card F = 2
    · have hm : ((n * (n - 1) / 2 + 1 : ℕ) : ℕ∞) ≤ derivedDim F g := Order.add_one_le_of_lt hder
      obtain ⟨g₀, hfin_g₀, hder_g₀, hprop_g₀⟩ :=
        exists_finiteDimensional_reduction_of_covering hm (fun _ : Unit => L) (fun _ => hne_top)
      have : LieRing.IsNilpotent g₀ := isNilpotent_subalgebra g₀
      let L₀ : LieSubalgebra F g₀ := L.comap g₀.incl
      have hL₀ : L₀ ≠ ⊤ := hprop_g₀ ()
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        apply hL₀
        refine le_top.antisymm fun x _ => ?_
        exact hcov_L (x : g) (by simp)
      by_cases hcodim2 : 2 ≤ Module.finrank F (g₀ ⧸ L₀.toSubmodule)
      · exact not_covering_two_codim_ge_two_of_fintype_card_eq_two hF2 hder L L hne_top hne_top
          (by
            by_cases hfd : FiniteDimensional F (g ⧸ L.toSubmodule)
            · refine Or.inr ?_
              by_contra hlt2
              have hle1 : Module.finrank F (g ⧸ L.toSubmodule) ≤ 1 := by omega
              have hpos : 0 < Module.finrank F (g ⧸ L.toSubmodule) := by
                by_contra h0
                have hz : Module.finrank F (g ⧸ L.toSubmodule) = 0 := by omega
                have hsub : Subsingleton (g ⧸ L.toSubmodule) := Module.finrank_zero_iff.mp hz
                exact hne_top (LieSubalgebra.toSubmodule_injective
                  ((Submodule.Quotient.subsingleton_iff (p := L.toSubmodule)).mp hsub))
              have h1 : Module.finrank F (g ⧸ L.toSubmodule) = 1 := by omega
              have hnt : Nontrivial (g ⧸ L.toSubmodule) :=
                Module.nontrivial_of_finrank_pos
                  (by omega : 0 < Module.finrank F (g ⧸ L.toSubmodule))
              obtain ⟨v, hv⟩ := exists_ne (0 : g ⧸ L.toSubmodule)
              have hspan_v : (F ∙ v) = ⊤ :=
                Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans h1.symm)
              obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective L.toSubmodule v
              have hcodim_L₀ : Module.finrank F (g₀ ⧸ L₀.toSubmodule) ≤ 1 := by
                have hqL₀ := Submodule.finrank_quotient_add_finrank L₀.toSubmodule
                have hpos0 : 0 < Module.finrank F (g₀ ⧸ L₀.toSubmodule) := by
                  by_contra h0
                  have hz : Module.finrank F (g₀ ⧸ L₀.toSubmodule) = 0 := by omega
                  have hsub : Subsingleton (g₀ ⧸ L₀.toSubmodule) := Module.finrank_zero_iff.mp hz
                  exact hL₀ (LieSubalgebra.toSubmodule_injective
                    ((Submodule.Quotient.subsingleton_iff (p := L₀.toSubmodule)).mp hsub))
                by_contra hge2'
                have h2' : 2 ≤ Module.finrank F (g₀ ⧸ L₀.toSubmodule) := by omega
                have hnt0 : Nontrivial (g₀ ⧸ L₀.toSubmodule) :=
                  (Submodule.Quotient.nontrivial_iff (p := L₀.toSubmodule)).mpr
                    (fun htop => hL₀ (LieSubalgebra.toSubmodule_injective htop))
                obtain ⟨q₁, hq₁_ne⟩ := exists_ne (0 : g₀ ⧸ L₀.toSubmodule)
                have hsp1 : (F ∙ q₁) ≠ ⊤ := by
                  intro htop
                  have hf1 : Module.finrank F (F ∙ q₁) = 1 :=
                    finrank_span_singleton (K := F) hq₁_ne
                  rw [htop, finrank_top] at hf1
                  omega
                obtain ⟨q₂, hq₂_not⟩ : ∃ q₂ : g₀ ⧸ L₀.toSubmodule, q₂ ∉ F ∙ q₁ := by
                  by_contra hall
                  push Not at hall
                  exact hsp1 ((Submodule.eq_top_iff' (p := F ∙ q₁)).mpr hall)
                obtain ⟨x₁, hx₁⟩ := Submodule.Quotient.mk_surjective L₀.toSubmodule q₁
                obtain ⟨x₂, hx₂⟩ := Submodule.Quotient.mk_surjective L₀.toSubmodule q₂
                have hm₁ : Submodule.Quotient.mk (p := L.toSubmodule) (x₁ : g) ∈ (F ∙ v) := by
                  rw [hspan_v]; trivial
                have hm₂ : Submodule.Quotient.mk (p := L.toSubmodule) (x₂ : g) ∈ (F ∙ v) := by
                  rw [hspan_v]; trivial
                obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp hm₁
                obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp hm₂
                have hr₁_ne : r₁ ≠ 0 := by
                  intro hr0
                  apply hq₁_ne
                  rw [← hx₁, Submodule.Quotient.mk_eq_zero]
                  change (x₁ : g) ∈ L.toSubmodule
                  rw [← Submodule.Quotient.mk_eq_zero, ← hr₁, hr0, zero_smul]
                let c : F := r₂ * r₁⁻¹
                have hdiff_L : (x₂ : g) - c • (x₁ : g) ∈ L.toSubmodule := by
                  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
                    Submodule.Quotient.mk_smul, ← hr₁, ← hr₂, smul_smul, mul_assoc,
                    inv_mul_cancel₀ hr₁_ne, mul_one, sub_self]
                apply hq₂_not
                rw [Submodule.mem_span_singleton]
                refine ⟨c, ?_⟩
                have hq0 : q₂ - c • q₁ = 0 := by
                  rw [← hx₁, ← hx₂, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
                    Submodule.Quotient.mk_eq_zero]
                  exact hdiff_L
                exact (sub_eq_zero.mp hq0).symm
              exact Nat.not_le_of_gt (Nat.lt_succ_of_le hcodim_L₀) hcodim2
            · exact Or.inl hfd)
          (fun x hx => Or.inl (hcov_L x hx))
      · have hpos0 : 0 < Module.finrank F (g₀ ⧸ L₀.toSubmodule) := by
          by_contra h0
          have hz : Module.finrank F (g₀ ⧸ L₀.toSubmodule) = 0 := by omega
          have hsub : Subsingleton (g₀ ⧸ L₀.toSubmodule) := Module.finrank_zero_iff.mp hz
          exact hL₀ (LieSubalgebra.toSubmodule_injective
            ((Submodule.Quotient.subsingleton_iff (p := L₀.toSubmodule)).mp hsub))
        have hcodim1 : Module.finrank F (g₀ ⧸ L₀.toSubmodule) = 1 := by omega
        obtain ⟨a, ha_not⟩ : ∃ a : g₀, a ∉ L₀ := by
          by_contra hall
          push Not at hall
          exact hL₀ (le_top.antisymm fun x _ => hall x)
        have hspan_top : F ∙ a ⊔ L₀.toSubmodule = ⊤ := by
          have hdisj : Disjoint (F ∙ a) L₀.toSubmodule := by
            rw [disjoint_comm, Submodule.disjoint_span_singleton]
            intro ha_in
            exact False.elim (ha_not ha_in)
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ a) L₀.toSubmodule
          rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (fun (h0 : a = 0) =>
            ha_not (h0 ▸ L₀.zero_mem))] at hmod
          have hqh := Submodule.finrank_quotient_add_finrank L₀.toSubmodule
          exact Submodule.eq_top_of_finrank_eq (by omega)
        have houtside_br : ∀ x : g₀, x ∉ L₀ → finBreadth F x ≤ n - 1 := by
          intro x hx_not
          by_contra hgt
          have h1 : (n : ℕ∞) ≤ breadth F x := by
            rw [breadth_eq_finBreadth]; exact Nat.cast_le.mpr (by omega)
          exact hx_not (hcov_L (x : g) (h1.trans (breadth_subalgebra_le g₀ x)))
        have hgen_g₀ : LieSubalgebra.lieSpan F g₀ {x : g₀ | finBreadth F x ≤ n - 1} = ⊤ := by
          let M := LieSubalgebra.lieSpan F g₀ {x : g₀ | finBreadth F x ≤ n - 1}
          have ha_M : a ∈ M := LieSubalgebra.subset_lieSpan (houtside_br a ha_not)
          refine le_top.antisymm fun y _ => ?_
          have hym : y ∈ F ∙ a ⊔ L₀.toSubmodule := by rw [hspan_top]; trivial
          rcases Submodule.mem_sup.mp hym with ⟨_, hu, z, hz, rfl⟩
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
          have haz_not : a + z ∉ L₀ := by
            intro hm
            apply ha_not
            have : a = (a + z) - z := by abel
            rw [this]
            exact L₀.sub_mem hm hz
          have haz_M : a + z ∈ M := LieSubalgebra.subset_lieSpan (houtside_br (a + z) haz_not)
          have hz_M : z ∈ M := by
            have : z = (a + z) - a := by abel
            rw [this]
            exact M.sub_mem haz_M ha_M
          exact M.add_mem (M.smul_mem r ha_M) hz_M
        have hbound := finrank_derivedSeries_le_of_card_covering_and_gen (n := n) (k := n - 1)
          (by omega) (by simp [hF2] : Fintype.card Bool = Fintype.card F)
          (fun _ : Bool => L₀) (fun _ => hL₀)
          (fun x hx => by
            refine ⟨true, ?_⟩
            by_contra hx_not
            have := houtside_br x hx_not
            omega)
          hgen_g₀
        have harith : (n - 1) * (n - 2) / 2 + (n - 1) = n * (n - 1) / 2 := by
          have h := tri_arith_step_infinite n hn1
          omega
        omega
    · have hF3 : 3 ≤ Fintype.card F := by
        have hF2' : 2 ≤ Fintype.card F := Fintype.one_lt_card
        omega
      exact not_covering_card_sub_one_of_finite hF2 hder
        (by simp : Fintype.card (Fin (Fintype.card F - 1)) = Fintype.card F - 1)
        (fun _ => L) (fun _ => hne_top) (fun x hx => ⟨⟨0, by omega⟩, hcov_L x hx⟩)
  · exact not_covering_finite_of_infinite hder
      (fun _ : Unit => L) (fun _ => hne_top) (fun x hx => ⟨(), hcov_L x hx⟩)

end MainTheorems

end Papers.arxiv_1901_09540
