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

import Mathlib.Data.Finset.Union

/-!
# Finite-Dimensional Subalgebra Reduction for Nilpotent Lie Algebras

Reduction from arbitrary (possibly infinite-dimensional) nilpotent Lie algebras over a field `F`
to finitely generated, hence finite-dimensional, Lie subalgebras preserving lower bounds on
`dim [g, g]`, properness of a finite family of subalgebras, and a generating set of bounded
breadth.

## Main declarations

- `Papers.arxiv_1901_09540.exists_finset_finrank_derivedSeries_ge`: if `m ≤ derivedDim F g`,
  there is a finite set `S : Finset g` whose generated subalgebra `g₀` has `m ≤ dim [g₀, g₀]`.
- `Papers.arxiv_1901_09540.exists_finset_subset_lieSpan_mem`: any element in `lieSpan F g K`
  lies in `lieSpan F g T` for some finite subset `T ⊆ K`.
- `Papers.arxiv_1901_09540.exists_finiteDimensional_reduction_of_covering`: finite-dimensional
  subalgebra reduction preserving `m ≤ dim [g₀, g₀]` and properness of finitely many subalgebras.
- `Papers.arxiv_1901_09540.exists_finiteDimensional_reduction_of_covering_and_gen`:
  finite-dimensional subalgebra reduction also preserving a generating set `K` of `g`.

## Source correspondence

- `main.tex`, Sections 3–5 (lines 139, 145, 167: "Considering a
  sufficiently large finite-dimensional subalgebra in `g`, we can assume that `g` is
  finite-dimensional").

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_1901_09540

section FiniteReduction

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

private def derivedSubmoduleOfSubalgebra (g₀ : LieSubalgebra F g) : Submodule F g :=
  (LieAlgebra.derivedSeries F g₀ 1).toSubmodule.map g₀.incl.toLinearMap

private theorem finrank_derivedSubmoduleOfSubalgebra (g₀ : LieSubalgebra F g) :
    Module.finrank F (derivedSubmoduleOfSubalgebra g₀) =
      Module.finrank F (LieAlgebra.derivedSeries F g₀ 1) := by
  let f : (LieAlgebra.derivedSeries F g₀ 1).toSubmodule →ₗ[F] g :=
    g₀.incl.toLinearMap.comp (LieAlgebra.derivedSeries F g₀ 1).toSubmodule.subtype
  have hinj : Function.Injective f := fun a b hab => by
    ext
    exact Subtype.ext_iff.mp (Subtype.coe_injective hab)
  have hrange : LinearMap.range f = derivedSubmoduleOfSubalgebra g₀ := by
    ext y
    simp [f, derivedSubmoduleOfSubalgebra]
  rw [← hrange]
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hinj)).symm

private theorem derivedSubmoduleOfSubalgebra_le (g₀ : LieSubalgebra F g) :
    derivedSubmoduleOfSubalgebra g₀ ≤ (LieAlgebra.derivedSeries F g 1).toSubmodule := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ (LieAlgebra.derivedSeries F g₀ 1 : Submodule F g₀) := hz
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hz'
  change (z : g) ∈ (LieAlgebra.derivedSeries F g 1 : Submodule F g)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨a, b, rfl⟩
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨(a : g), (b : g), rfl⟩
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    exact Submodule.smul_mem _ r hu

private theorem derivedSubmoduleOfSubalgebra_mono {g₀ g₁ : LieSubalgebra F g} (hle : g₀ ≤ g₁) :
    derivedSubmoduleOfSubalgebra g₀ ≤ derivedSubmoduleOfSubalgebra g₁ := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ (LieAlgebra.derivedSeries F g₀ 1 : Submodule F g₀) := hz
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hz'
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
  · rintro _ ⟨a, b, rfl⟩
    refine ⟨⁅(⟨(a : g), hle a.2⟩ : g₁), (⟨(b : g), hle b.2⟩ : g₁)⁆, ?_, rfl⟩
    change ⁅(⟨(a : g), hle a.2⟩ : g₁), (⟨(b : g), hle b.2⟩ : g₁)⁆ ∈
      (LieAlgebra.derivedSeries F g₁ 1 : Submodule F g₁)
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨⟨(a : g), hle a.2⟩, ⟨(b : g), hle b.2⟩, rfl⟩
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    exact Submodule.add_mem _ hu hv
  · intro r u _ hu
    exact Submodule.smul_mem _ r hu

private theorem finrank_derivedSeries_le_of_lieSubalgebra_le {L M : LieSubalgebra F g}
    [FiniteDimensional F M] (hle : L ≤ M) :
    Module.finrank F (LieAlgebra.derivedSeries F L 1) ≤
      Module.finrank F (LieAlgebra.derivedSeries F M 1) := by
  have : FiniteDimensional F L :=
    FiniteDimensional.of_injective (Submodule.inclusion (show (L : Submodule F g) ≤ M from hle))
      (Submodule.inclusion_injective _)
  have hfin_M : FiniteDimensional F (derivedSubmoduleOfSubalgebra M) := by
    unfold derivedSubmoduleOfSubalgebra
    infer_instance
  rw [← finrank_derivedSubmoduleOfSubalgebra L, ← finrank_derivedSubmoduleOfSubalgebra M]
  exact Submodule.finrank_mono (derivedSubmoduleOfSubalgebra_mono hle)

private theorem exists_finset_mem_derivedSubmoduleOfSubalgebra
    {v : g} (hv : v ∈ (LieAlgebra.derivedSeries F g 1 : Submodule F g)) :
    ∃ T : Finset g, v ∈ derivedSubmoduleOfSubalgebra (LieSubalgebra.lieSpan F g (T : Set g)) := by
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a, b, rfl⟩
    classical
    let T : Finset g := {a, b}
    let g₀ := LieSubalgebra.lieSpan F g (T : Set g)
    have ha : a ∈ g₀ := LieSubalgebra.subset_lieSpan (by simp [T])
    have hb : b ∈ g₀ := LieSubalgebra.subset_lieSpan (by simp [T])
    refine ⟨T, ⟨⁅(⟨a, ha⟩ : g₀), (⟨b, hb⟩ : g₀)⁆, ?_, rfl⟩⟩
    change ⁅(⟨a, ha⟩ : g₀), (⟨b, hb⟩ : g₀)⁆ ∈
      (LieAlgebra.derivedSeries F g₀ 1 : Submodule F g₀)
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  · exact ⟨∅, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨T₁, hx⟩ ⟨T₂, hy⟩
    classical
    refine ⟨T₁ ∪ T₂, (derivedSubmoduleOfSubalgebra (LieSubalgebra.lieSpan F g
      ((T₁ ∪ T₂ : Finset g) : Set g))).add_mem ?_ ?_⟩
    · exact derivedSubmoduleOfSubalgebra_mono
        (LieSubalgebra.lieSpan_mono (by simp)) hx
    · exact derivedSubmoduleOfSubalgebra_mono
        (LieSubalgebra.lieSpan_mono (by simp)) hy
  · rintro r x _ ⟨T, hx⟩
    exact ⟨T, (derivedSubmoduleOfSubalgebra _).smul_mem r hx⟩

/-- If `m ≤ derivedDim F g`, there is a finite subset `S : Finset g` whose generated Lie
subalgebra `g₀` has `m ≤ dim [g₀, g₀]`. -/
theorem exists_finset_finrank_derivedSeries_ge [LieRing.IsNilpotent g] {m : ℕ}
    (hm : (m : ℕ∞) ≤ derivedDim F g) :
    ∃ S : Finset g, m ≤ Module.finrank F
      (LieAlgebra.derivedSeries F (LieSubalgebra.lieSpan F g (S : Set g)) 1) := by
  classical
  induction m with
  | zero => exact ⟨∅, Nat.zero_le _⟩
  | succ m ih =>
      obtain ⟨S₀, hS₀⟩ := ih ((Nat.cast_le.mpr (Nat.le_succ m)).trans hm)
      let g₀ := LieSubalgebra.lieSpan F g (S₀ : Set g)
      have hS₀' : m ≤ Module.finrank F (LieAlgebra.derivedSeries F g₀ 1) := hS₀
      have hfin_g₀ : FiniteDimensional F g₀ :=
        finiteDimensional_lieSpan_of_finite S₀.finite_toSet
      by_cases hge : m + 1 ≤ Module.finrank F (LieAlgebra.derivedSeries F g₀ 1)
      · exact ⟨S₀, hge⟩
      · have heq_m : Module.finrank F (LieAlgebra.derivedSeries F g₀ 1) = m := by omega
        let W₀ := derivedSubmoduleOfSubalgebra g₀
        have hfin_W₀ : FiniteDimensional F W₀ := by
          unfold W₀ derivedSubmoduleOfSubalgebra
          infer_instance
        have hW₀_le : W₀ ≤ (LieAlgebra.derivedSeries F g 1).toSubmodule :=
          derivedSubmoduleOfSubalgebra_le g₀
        have hW₀_ne : W₀ ≠ (LieAlgebra.derivedSeries F g 1).toSubmodule := by
          intro heq
          have hfin_D : FiniteDimensional F (LieAlgebra.derivedSeries F g 1) := by
            change FiniteDimensional F (LieAlgebra.derivedSeries F g 1).toSubmodule
            rw [← heq]
            exact hfin_W₀
          rw [derivedDim_eq_finrank_of_finite] at hm
          have hle_m : Module.finrank F (LieAlgebra.derivedSeries F g 1) ≤ m := by
            change Module.finrank F (LieAlgebra.derivedSeries F g 1).toSubmodule ≤ m
            rw [← heq, finrank_derivedSubmoduleOfSubalgebra, heq_m]
          have hm' := Nat.cast_le.mp hm
          omega
        obtain ⟨v, hv_D, hv_not_W₀⟩ :
            ∃ v ∈ (LieAlgebra.derivedSeries F g 1).toSubmodule, v ∉ W₀ := by
          by_contra hall
          push Not at hall
          exact hW₀_ne (le_antisymm hW₀_le hall)
        obtain ⟨T, hv_T⟩ := exists_finset_mem_derivedSubmoduleOfSubalgebra hv_D
        let S₁ := S₀ ∪ T
        let g₁ := LieSubalgebra.lieSpan F g (S₁ : Set g)
        have hfin_g₁ : FiniteDimensional F g₁ :=
          finiteDimensional_lieSpan_of_finite S₁.finite_toSet
        let W₁ := derivedSubmoduleOfSubalgebra g₁
        have hfin_W₁ : FiniteDimensional F W₁ := by
          unfold W₁ derivedSubmoduleOfSubalgebra
          infer_instance
        have hW₀_le_W₁ : W₀ ≤ W₁ :=
          derivedSubmoduleOfSubalgebra_mono (LieSubalgebra.lieSpan_mono (by simp [S₁]))
        have hv_W₁ : v ∈ W₁ :=
          derivedSubmoduleOfSubalgebra_mono (LieSubalgebra.lieSpan_mono (by simp [S₁])) hv_T
        have hlt_fin : Module.finrank F W₀ < Module.finrank F W₁ := by
          refine lt_of_le_of_ne (Submodule.finrank_mono hW₀_le_W₁) fun heq => hv_not_W₀ ?_
          rw [Submodule.eq_of_le_of_finrank_eq hW₀_le_W₁ heq]
          exact hv_W₁
        rw [finrank_derivedSubmoduleOfSubalgebra, heq_m,
          finrank_derivedSubmoduleOfSubalgebra] at hlt_fin
        have hS₁' : m + 1 ≤ Module.finrank F (LieAlgebra.derivedSeries F g₁ 1) := by omega
        exact ⟨S₁, hS₁'⟩

/-- Every element of `LieSubalgebra.lieSpan F g K` lies in the Lie subalgebra generated by some
finite subset `T ⊆ K`. -/
theorem exists_finset_subset_lieSpan_mem {K : Set g} {x : g}
    (hx : x ∈ LieSubalgebra.lieSpan F g K) :
    ∃ T : Finset g, (T : Set g) ⊆ K ∧ x ∈ LieSubalgebra.lieSpan F g (T : Set g) := by
  classical
  let L : LieSubalgebra F g :=
    { carrier := {y : g |
        ∃ T : Finset g, (T : Set g) ⊆ K ∧ y ∈ LieSubalgebra.lieSpan F g (T : Set g)}
      zero_mem' := ⟨∅, by simp, zero_mem _⟩
      add_mem' := by
        rintro a b ⟨T₁, hT₁, ha⟩ ⟨T₂, hT₂, hb⟩
        refine ⟨T₁ ∪ T₂, ?_, add_mem ?_ ?_⟩
        · intro z hz
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz₁ | hz₂
          · exact hT₁ (Finset.mem_coe.mpr hz₁)
          · exact hT₂ (Finset.mem_coe.mpr hz₂)
        · exact LieSubalgebra.lieSpan_mono (by simp) ha
        · exact LieSubalgebra.lieSpan_mono (by simp) hb
      smul_mem' := by
        rintro r a ⟨T, hT, ha⟩
        exact ⟨T, hT, Submodule.smul_mem _ r ha⟩
      lie_mem' := by
        rintro a b ⟨T₁, hT₁, ha⟩ ⟨T₂, hT₂, hb⟩
        refine ⟨T₁ ∪ T₂, ?_, LieSubalgebra.lie_mem _ ?_ ?_⟩
        · intro z hz
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz₁ | hz₂
          · exact hT₁ (Finset.mem_coe.mpr hz₁)
          · exact hT₂ (Finset.mem_coe.mpr hz₂)
        · exact LieSubalgebra.lieSpan_mono (by simp) ha
        · exact LieSubalgebra.lieSpan_mono (by simp) hb }
  have hK_le : K ⊆ L := by
    intro y hy
    refine ⟨{y}, ?_, LieSubalgebra.subset_lieSpan (by simp)⟩
    intro z hz
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
    rwa [hz]
  exact LieSubalgebra.lieSpan_le.mpr hK_le hx

/-- Finite-dimensional subalgebra reduction for nilpotent Lie algebras with a finite family of
proper subalgebras. -/
theorem exists_finiteDimensional_reduction_of_covering [LieRing.IsNilpotent g] {m : ℕ}
    (hm : (m : ℕ∞) ≤ derivedDim F g) {ι : Type*} [Finite ι]
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤) :
    ∃ g₀ : LieSubalgebra F g,
      FiniteDimensional F g₀ ∧
      m ≤ Module.finrank F (LieAlgebra.derivedSeries F g₀ 1) ∧
      ∀ i, (H i).comap g₀.incl ≠ ⊤ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S₁, hS₁⟩ := exists_finset_finrank_derivedSeries_ge (F := F) (g := g) hm
  have hex_not : ∀ i : ι, ∃ y : g, y ∉ H i := by
    intro i
    by_contra hall
    push Not at hall
    exact hprop i (le_top.antisymm (fun x _ => hall x))
  let y_of : ι → g := fun i => Classical.choose (hex_not i)
  have hy_not : ∀ i, y_of i ∉ H i := fun i => Classical.choose_spec (hex_not i)
  let S := S₁ ∪ Finset.univ.image y_of
  let g₀ := LieSubalgebra.lieSpan F g (S : Set g)
  have hfin_g₀ : FiniteDimensional F g₀ := finiteDimensional_lieSpan_of_finite S.finite_toSet
  refine ⟨g₀, hfin_g₀, ?_, ?_⟩
  · have hsub : LieSubalgebra.lieSpan F g (S₁ : Set g) ≤ g₀ :=
      LieSubalgebra.lieSpan_mono (by simp [S])
    exact hS₁.trans (finrank_derivedSeries_le_of_lieSubalgebra_le hsub)
  · intro i htop
    have hym : y_of i ∈ g₀ :=
      LieSubalgebra.subset_lieSpan (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hmem : (⟨y_of i, hym⟩ : g₀) ∈ (⊤ : LieSubalgebra F g₀) := trivial
    rw [← htop] at hmem
    exact hy_not i hmem

/-- Finite-dimensional subalgebra reduction for nilpotent Lie algebras with a finite family of
proper subalgebras and a generating set `K`. -/
theorem exists_finiteDimensional_reduction_of_covering_and_gen [LieRing.IsNilpotent g] {m : ℕ}
    (hm : (m : ℕ∞) ≤ derivedDim F g) {ι : Type*} [Finite ι]
    (H : ι → LieSubalgebra F g) (hprop : ∀ i, H i ≠ ⊤)
    (K : Set g) (hgen : LieSubalgebra.lieSpan F g K = ⊤) :
    ∃ g₀ : LieSubalgebra F g,
      FiniteDimensional F g₀ ∧
      m ≤ Module.finrank F (LieAlgebra.derivedSeries F g₀ 1) ∧
      (∀ i, (H i).comap g₀.incl ≠ ⊤) ∧
      LieSubalgebra.lieSpan F g₀ {x : g₀ | (x : g) ∈ K} = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S₁, hS₁⟩ := exists_finset_finrank_derivedSeries_ge (F := F) (g := g) hm
  have hex_not : ∀ i : ι, ∃ y : g, y ∉ H i := by
    intro i
    by_contra hall
    push Not at hall
    exact hprop i (le_top.antisymm (fun x _ => hall x))
  let y_of : ι → g := fun i => Classical.choose (hex_not i)
  have hy_not : ∀ i, y_of i ∉ H i := fun i => Classical.choose_spec (hex_not i)
  let S := S₁ ∪ Finset.univ.image y_of
  have hex_T : ∀ s : g,
      ∃ T : Finset g, (T : Set g) ⊆ K ∧ s ∈ LieSubalgebra.lieSpan F g (T : Set g) :=
    fun s => exists_finset_subset_lieSpan_mem (by rw [hgen]; trivial)
  let T_of : g → Finset g := fun s => Classical.choose (hex_T s)
  have hT_sub : ∀ s, (T_of s : Set g) ⊆ K := fun s => (Classical.choose_spec (hex_T s)).1
  have hT_mem : ∀ s, s ∈ LieSubalgebra.lieSpan F g (T_of s : Set g) :=
    fun s => (Classical.choose_spec (hex_T s)).2
  let T : Finset g := S.biUnion T_of
  have hT_K : (T : Set g) ⊆ K := by
    intro z hz
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hz) with ⟨s, _, hzs⟩
    exact hT_sub s (Finset.mem_coe.mpr hzs)
  let g₀ := LieSubalgebra.lieSpan F g (T : Set g)
  have hfin_g₀ : FiniteDimensional F g₀ := finiteDimensional_lieSpan_of_finite T.finite_toSet
  have hS_le : ∀ s ∈ S, s ∈ g₀ := by
    intro s hs
    have hsub : LieSubalgebra.lieSpan F g (T_of s : Set g) ≤ g₀ :=
      LieSubalgebra.lieSpan_mono (by
        intro z hz
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_coe.mp hz⟩))
    exact hsub (hT_mem s)
  refine ⟨g₀, hfin_g₀, ?_, ?_, ?_⟩
  · have hsub₁ : LieSubalgebra.lieSpan F g (S₁ : Set g) ≤ g₀ :=
      LieSubalgebra.lieSpan_le.mpr
        (fun s hs => hS_le s (Finset.mem_union_left _ (Finset.mem_coe.mp hs)))
    exact hS₁.trans (finrank_derivedSeries_le_of_lieSubalgebra_le hsub₁)
  · intro i htop
    have hym : y_of i ∈ g₀ :=
      hS_le (y_of i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hmem : (⟨y_of i, hym⟩ : g₀) ∈ (⊤ : LieSubalgebra F g₀) := trivial
    rw [← htop] at hmem
    exact hy_not i hmem
  · let L₀ := LieSubalgebra.lieSpan F g₀ {x : g₀ | (x : g) ∈ K}
    have hg₀_le : g₀ ≤ L₀.map g₀.incl := by
      refine LieSubalgebra.lieSpan_le.mpr fun t ht => ?_
      have ht_g₀ : t ∈ g₀ := LieSubalgebra.subset_lieSpan ht
      have ht_K : t ∈ K := hT_K ht
      exact ⟨⟨t, ht_g₀⟩, LieSubalgebra.subset_lieSpan ht_K, rfl⟩
    refine le_top.antisymm fun x _ => ?_
    rcases hg₀_le x.2 with ⟨z, hz, hzx⟩
    have : z = x := Subtype.ext hzx
    rwa [← this]

end FiniteReduction

end Papers.arxiv_1901_09540
