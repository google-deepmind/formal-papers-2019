module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Ankita Sarkar, Nupur Kumari,
   Akash Rupela, Piyush Gupta, Balaji Krishnamurthy, "Multimapper: Data Density Sensitive
   Topological Visualization", arXiv:1903.02755 (v2), https://arxiv.org/abs/1903.02755v2, DOI:
   https://doi.org/10.1109/ICDMW.2018.00153. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_02755.Basic

/-!
# Simplicial Homology Functoriality and Tower Betti Numbers

This module formalizes `ZMod 2` simplicial chain maps, boundary commutation, homology
functoriality for simplicial maps, and persistent homology functors and Betti numbers on towers
and Multiscale Mapper, under standard Lean axioms.

## Main declarations

- `simplicialBetti`: degree-`m` simplicial Betti number `dim_{ZMod 2} H_m(K; ZMod 2)`.
- `simplicialMapZModTwoChainCell`, `simplicialMapZModTwoChainMap`,
  `zmodTwoBoundary_comp_simplicialMapZModTwoChainMap`, `simplicialMapZModTwoChainComplexMap`,
  `simplicialMapZModTwoHomologyMap`: `ZMod 2` chain complex and homology functoriality for
  arbitrary simplicial maps `PreAbstractSimplicialComplex.SimplicialMap`.
- `towerHomologyFunctor`, `multiscaleMapperHomologyFunctor`, `towerBetti`,
  `multiscaleMapperBetti`: persistent homology functors `{ε // r ≤ ε} ⥤ ModuleCat (ZMod 2)` and
  scalewise Betti numbers `β_m^ε` for simplicial towers and `multiscaleMapper f T`.

## Source correspondence

Supports Section `sec:det bad`, Subsection  ("Our Algorithm:
Clustering-Independent Version") of `main.tex`
(`arXiv:1903.02755v2`), providing the persistent homology and Betti-number pipeline on Multiscale
Mapper.
-/

public section

namespace Papers.arxiv_1903_02755

universe u v w

/-! ### Simplicial Betti numbers and `SimplicialMap` homology functoriality -/

section SimplicialHomologyAndTowers

open CategoryTheory

/-- Degree-`m` simplicial Betti number `β_m(K) = dim_{Z/2Z} H_m(K; Z/2Z)`. -/
noncomputable def simplicialBetti {V : Type*} (K : PreAbstractSimplicialComplex V)
    (m : ℕ) : ℕ :=
  Module.finrank (ZMod 2) ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V m).obj K)

theorem simplicialBetti_def {V : Type*} (K : PreAbstractSimplicialComplex V) (m : ℕ) :
    simplicialBetti K m =
      Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V m).obj K) := by
  rfl

@[simp] theorem simplicialBetti_bot (V : Type*) (m : ℕ) :
    simplicialBetti (⊥ : PreAbstractSimplicialComplex V) m = 0 :=
  PreAbstractSimplicialComplex.finrank_zmodTwoHomology_bot V m

@[simp] theorem simplicialBetti_ofVertex_zero {V : Type*} (v : V) :
    simplicialBetti (PreAbstractSimplicialComplex.ofVertex v) 0 = 1 :=
  PreAbstractSimplicialComplex.finrank_zmodTwoHomology_ofVertex_zero v

theorem simplicialBetti_eq_rank_of_finite {V : Type*} {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (m : ℕ) :
    (simplicialBetti K m : Cardinal) =
      Module.rank (ZMod 2) ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V m).obj K) := by
  have : FiniteDimensional (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V m).obj K) :=
    PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite hK m
  rw [simplicialBetti_def, Module.finrank_eq_rank]

/-- Image of a single `k`-simplex under a simplicial map `ξ : K → L` in `ZMod 2`-chains: sends
`σ` to `[ξ(σ)]` if `ξ` is injective on `σ`, and `0` if `σ` degenerates under `ξ`. -/
noncomputable def simplicialMapZModTwoChainCell {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) {k : ℕ} (σ : K.Simplex k) :
    L.ZModTwoChain k :=
  if h : (σ.1.image ξ).card = k + 1 then
    Finsupp.single ⟨σ.1.image ξ, ξ.map_face σ.2.1, h⟩ 1
  else 0

theorem simplicialMapZModTwoChainCell_def {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) {k : ℕ} (σ : K.Simplex k) :
    simplicialMapZModTwoChainCell ξ σ =
      if h : (σ.1.image ξ).card = k + 1 then
        Finsupp.single ⟨σ.1.image ξ, ξ.map_face σ.2.1, h⟩ 1
      else 0 := by
  rfl

theorem simplicialMapZModTwoChainCell_of_injOn {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) {k : ℕ} {σ : K.Simplex k}
    (hcard : (σ.1.image ξ).card = k + 1) :
    simplicialMapZModTwoChainCell ξ σ =
      Finsupp.single ⟨σ.1.image ξ, ξ.map_face σ.2.1, hcard⟩ 1 := by
  rw [simplicialMapZModTwoChainCell_def, dite_eq_left hcard]

theorem simplicialMapZModTwoChainCell_of_not_injOn {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) {k : ℕ} {σ : K.Simplex k}
    (hnot : ¬ Set.InjOn ξ (σ.1 : Set α)) :
    simplicialMapZModTwoChainCell ξ σ = 0 := by
  have hne : (σ.1.image ξ).card ≠ k + 1 := fun heq ↦
    hnot (Finset.card_image_iff.mp (heq.trans σ.2.2.symm))
  rw [simplicialMapZModTwoChainCell_def, dite_eq_right hne]

/-- Induced `ZMod 2`-linear chain map `C_k(K) →ₗ C_k(L)` associated to a simplicial map `ξ`. -/
noncomputable def simplicialMapZModTwoChainMap {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (k : ℕ) :
    K.ZModTwoChain k →ₗ[ZMod 2] L.ZModTwoChain k :=
  Finsupp.linearCombination (ZMod 2) (simplicialMapZModTwoChainCell ξ)

theorem simplicialMapZModTwoChainMap_def {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (k : ℕ) :
    simplicialMapZModTwoChainMap ξ k =
      Finsupp.linearCombination (ZMod 2) (simplicialMapZModTwoChainCell ξ) := by
  rfl

@[simp] theorem simplicialMapZModTwoChainMap_single {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (k : ℕ)
    (σ : K.Simplex k) (a : ZMod 2) :
    simplicialMapZModTwoChainMap ξ k (Finsupp.single σ a) =
      a • simplicialMapZModTwoChainCell ξ σ := by
  rw [simplicialMapZModTwoChainMap_def, Finsupp.linearCombination_single]

@[simp] theorem simplicialMapZModTwoChainMap_id {α : Type*} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) (k : ℕ) :
    simplicialMapZModTwoChainMap (PreAbstractSimplicialComplex.SimplicialMap.id K) k =
      LinearMap.id := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  have himg : σ.1.image (PreAbstractSimplicialComplex.SimplicialMap.id K) = σ.1 := by simp
  have hcard : (σ.1.image (PreAbstractSimplicialComplex.SimplicialMap.id K)).card = k + 1 := by
    rw [himg, σ.2.2]
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    simplicialMapZModTwoChainMap_single, one_smul, LinearMap.id_apply]
  rw [simplicialMapZModTwoChainCell_of_injOn _ hcard]
  congr 1
  exact Subtype.ext himg

theorem simplicialMapZModTwoChainMap_comp {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ}
    (η : PreAbstractSimplicialComplex.SimplicialMap L P)
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (k : ℕ) :
    (simplicialMapZModTwoChainMap η k).comp (simplicialMapZModTwoChainMap ξ k) =
      simplicialMapZModTwoChainMap (η.comp ξ) k := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    simplicialMapZModTwoChainMap_single, one_smul]
  by_cases hξ : Set.InjOn ξ (σ.1 : Set α)
  · have hξcard : (σ.1.image ξ).card = k + 1 := (Finset.card_image_iff.mpr hξ).trans σ.2.2
    rw [simplicialMapZModTwoChainCell_of_injOn ξ hξcard,
      simplicialMapZModTwoChainMap_single, one_smul]
    by_cases hη : Set.InjOn η ((σ.1.image ξ : Finset β) : Set β)
    · have hcompInj : Set.InjOn (η.comp ξ) (σ.1 : Set α) := by
        intro x hx y hy hxy
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
          PreAbstractSimplicialComplex.SimplicialMap.comp_apply] at hxy
        exact hξ hx hy (hη (Finset.mem_coe.mpr (Finset.mem_image_of_mem ξ hx))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem ξ hy)) hxy)
      have himg : (σ.1.image ξ).image η = σ.1.image (η.comp ξ) := by
        rw [Finset.image_image, PreAbstractSimplicialComplex.SimplicialMap.coe_comp]
      have hcompCard : (σ.1.image (η.comp ξ)).card = k + 1 :=
        (Finset.card_image_iff.mpr hcompInj).trans σ.2.2
      have hηcard : ((σ.1.image ξ).image η).card = k + 1 := by
        rw [himg]; exact hcompCard
      rw [simplicialMapZModTwoChainCell_of_injOn η hηcard,
        simplicialMapZModTwoChainCell_of_injOn (η.comp ξ) hcompCard]
      congr 1
      exact Subtype.ext himg
    · have hnot : ¬ Set.InjOn (η.comp ξ) (σ.1 : Set α) := fun hcomp ↦ hη fun x hx y hy hxy ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rw [← PreAbstractSimplicialComplex.SimplicialMap.comp_apply (f := ξ),
          ← PreAbstractSimplicialComplex.SimplicialMap.comp_apply (f := ξ)] at hxy
        exact congrArg ξ (hcomp ha hb hxy)
      rw [simplicialMapZModTwoChainCell_of_not_injOn η hη,
        simplicialMapZModTwoChainCell_of_not_injOn (η.comp ξ) hnot]
  · have hnot : ¬ Set.InjOn (η.comp ξ) (σ.1 : Set α) := fun hcomp ↦
      hξ fun x hx y hy hxy ↦ hcomp hx hy (by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
          PreAbstractSimplicialComplex.SimplicialMap.comp_apply, hxy])
    rw [simplicialMapZModTwoChainCell_of_not_injOn ξ hξ, map_zero,
      simplicialMapZModTwoChainCell_of_not_injOn (η.comp ξ) hnot]

theorem simplicialMapZModTwoChainMap_inclusion {α : Type*} [DecidableEq α]
    {L K : PreAbstractSimplicialComplex α} (h : L ≤ K) (k : ℕ) :
    simplicialMapZModTwoChainMap (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) k =
      PreAbstractSimplicialComplex.zmodTwoChainMap h k := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  have himg : σ.1.image (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) = σ.1 := by simp
  have hcard :
      (σ.1.image (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)).card = k + 1 := by
    rw [himg, σ.2.2]
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    simplicialMapZModTwoChainMap_single, one_smul,
    PreAbstractSimplicialComplex.zmodTwoChainMap_single]
  rw [simplicialMapZModTwoChainCell_of_injOn _ hcard]
  congr 1
  exact Subtype.ext himg

/-- Boundary commutation `∂_k ∘ C_{k+1}(ξ) = C_k(ξ) ∘ ∂_k` for simplicial maps over `ZMod 2`. -/
theorem zmodTwoBoundary_comp_simplicialMapZModTwoChainMap {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (k : ℕ) :
    (L.zmodTwoBoundary k).comp (simplicialMapZModTwoChainMap ξ (k + 1)) =
      (simplicialMapZModTwoChainMap ξ k).comp (K.zmodTwoBoundary k) := by
  classical
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    simplicialMapZModTwoChainMap_single, one_smul,
    PreAbstractSimplicialComplex.zmodTwoBoundary_single]
  rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def K σ, map_sum]
  simp only [simplicialMapZModTwoChainMap_single, one_smul]
  have hle : (σ.1.image ξ).card ≤ k + 2 := Finset.card_image_le.trans_eq σ.2.2
  rcases Nat.lt_trichotomy (σ.1.image ξ).card (k + 1) with hlt | heq1 | hgt1
  · have hnot : ¬ Set.InjOn ξ (σ.1 : Set α) := fun h ↦ by
      have := (Finset.card_image_iff.mpr h).trans σ.2.2; omega
    rw [simplicialMapZModTwoChainCell_of_not_injOn ξ hnot, map_zero]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hnotv :
        ¬ Set.InjOn ξ ((PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).1 : Set α) :=
      fun h ↦ by
        have hc := (Finset.card_image_iff.mpr h).trans
          (PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).2.2
        have hsub : ((PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).1.image ξ).card ≤
            (σ.1.image ξ).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
        omega
    exact simplicialMapZModTwoChainCell_of_not_injOn ξ hnotv
  · have hnot : ¬ Set.InjOn ξ (σ.1 : Set α) := fun h ↦ by
      have := (Finset.card_image_iff.mpr h).trans σ.2.2; omega
    rw [simplicialMapZModTwoChainCell_of_not_injOn ξ hnot, map_zero]
    symm
    obtain ⟨u, hu, w, hw, hξuw, huw⟩ := by
      simpa [Set.InjOn, not_forall] using hnot
    let τ : L.Simplex k := ⟨σ.1.image ξ, ξ.map_face σ.2.1, heq1⟩
    have herase_eq : ∀ {a b : α}, a ∈ σ.1 → b ∈ σ.1 → a ≠ b → ξ a = ξ b →
        (σ.1.erase a).image ξ = σ.1.image ξ := fun {a b} ha hb hab hξab ↦ by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      refine ⟨fun ⟨x, ⟨_, hxσ⟩, hxy⟩ ↦ ⟨x, hxσ, hxy⟩, fun ⟨x, hxσ, hxy⟩ ↦ ?_⟩
      by_cases hxa : x = a
      · exact ⟨b, ⟨hab.symm, hb⟩, by rw [← hξab, ← hxa, hxy]⟩
      · exact ⟨x, ⟨hxa, hxσ⟩, hxy⟩
    have hsum : ∀ v ∈ σ.1.attach,
        simplicialMapZModTwoChainCell ξ (PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2) =
          if v = ⟨u, hu⟩ ∨ v = ⟨w, hw⟩ then Finsupp.single τ 1 else 0 := fun v _ ↦ by
      by_cases hvu : v = ⟨u, hu⟩
      · subst hvu
        have himg : (PreAbstractSimplicialComplex.Simplex.eraseVertex σ hu).1.image ξ =
            σ.1.image ξ := herase_eq hu hw huw hξuw
        have hcard : ((PreAbstractSimplicialComplex.Simplex.eraseVertex σ hu).1.image ξ).card =
            k + 1 := by rw [himg, heq1]
        rw [ite_eq_left (Or.inl rfl), simplicialMapZModTwoChainCell_of_injOn ξ hcard]
        congr 1; exact Subtype.ext himg
      · by_cases hvw : v = ⟨w, hw⟩
        · subst hvw
          have himg : (PreAbstractSimplicialComplex.Simplex.eraseVertex σ hw).1.image ξ =
              σ.1.image ξ := herase_eq hw hu (Ne.symm huw) hξuw.symm
          have hcard :
              ((PreAbstractSimplicialComplex.Simplex.eraseVertex σ hw).1.image ξ).card =
                k + 1 := by rw [himg, heq1]
          rw [ite_eq_left (Or.inr rfl), simplicialMapZModTwoChainCell_of_injOn ξ hcard]
          congr 1; exact Subtype.ext himg
        · rw [ite_eq_right (not_or.mpr ⟨hvu, hvw⟩)]
          refine simplicialMapZModTwoChainCell_of_not_injOn ξ fun hInj ↦ ?_
          have hu' : u ∈ (PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ hvu (Subtype.ext h.symm), hu⟩
          have hw' : w ∈ (PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).1 :=
            Finset.mem_erase.mpr ⟨fun h ↦ hvw (Subtype.ext h.symm), hw⟩
          exact huw (hInj hu' hw' hξuw)
    rw [Finset.sum_congr rfl hsum]
    have hsub : ({⟨u, hu⟩, ⟨w, hw⟩} : Finset {x // x ∈ σ.1}) ⊆ σ.1.attach := by
      intro x _; exact Finset.mem_attach _ x
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ite_eq_right (not_or.mpr hx))]
    have hpne : (⟨u, hu⟩ : {x // x ∈ σ.1}) ≠ ⟨w, hw⟩ := fun h ↦ huw (congrArg Subtype.val h)
    rw [Finset.sum_pair hpne, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl),
      ← Finsupp.single_add]
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, Finsupp.single_zero]
  · have h_eq : (σ.1.image ξ).card = k + 2 := by omega
    have hInj : Set.InjOn ξ (σ.1 : Set α) := Finset.card_image_iff.mp (h_eq.trans σ.2.2.symm)
    let σ' : L.Simplex (k + 1) := ⟨σ.1.image ξ, ξ.map_face σ.2.1, h_eq⟩
    rw [simplicialMapZModTwoChainCell_of_injOn ξ h_eq,
      PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul,
      PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def L σ']
    refine (Finset.sum_bij (fun v _ ↦ ⟨ξ v.1, Finset.mem_image_of_mem ξ v.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun v₁ _ v₂ _ h ↦ Subtype.ext (hInj v₁.2 v₂.2 (congrArg Subtype.val h)))
      (fun w _ ↦ by
        obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp w.2
        exact ⟨⟨v, hv⟩, Finset.mem_attach _ _, Subtype.ext hvw⟩)
      (fun v _ ↦ ?_)).symm
    have hInjv :
        Set.InjOn ξ ((PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).1 : Set α) :=
      hInj.mono (Finset.coe_subset.mpr (Finset.erase_subset v.1 σ.1))
    have hcardv : ((PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).1.image ξ).card =
        k + 1 :=
      (Finset.card_image_iff.mpr hInjv).trans
        (PreAbstractSimplicialComplex.Simplex.eraseVertex σ v.2).2.2
    rw [simplicialMapZModTwoChainCell_of_injOn ξ hcardv]
    congr 1
    apply Subtype.ext
    ext y
    simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, σ', Finset.mem_image,
      Finset.mem_erase]
    refine ⟨fun ⟨x, ⟨hxne, hxσ⟩, hxy⟩ ↦
      ⟨fun hy ↦ hxne (hInj hxσ v.2 (hxy.trans hy)), x, hxσ, hxy⟩, ?_⟩
    rintro ⟨hyne, x, hxσ, rfl⟩
    exact ⟨x, ⟨fun hxv ↦ hyne (congrArg ξ hxv), hxσ⟩, rfl⟩

/-- Chain complex morphism `K.zmodTwoChainComplex ⟶ L.zmodTwoChainComplex` induced by `ξ`. -/
noncomputable def simplicialMapZModTwoChainComplexMap {α β : Type u} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) :
    K.zmodTwoChainComplex ⟶ L.zmodTwoChainComplex :=
  ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (simplicialMapZModTwoChainMap ξ k)) fun k ↦ by
    simp only [PreAbstractSimplicialComplex.zmodTwoChainComplex_d]
    exact congrArg ModuleCat.ofHom (zmodTwoBoundary_comp_simplicialMapZModTwoChainMap ξ k)

theorem simplicialMapZModTwoChainComplexMap_def {α β : Type u} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) :
    simplicialMapZModTwoChainComplexMap ξ =
      ChainComplex.ofHom (fun k ↦ ModuleCat.ofHom (simplicialMapZModTwoChainMap ξ k))
        (fun k ↦ by
          simp only [PreAbstractSimplicialComplex.zmodTwoChainComplex_d]
          exact congrArg ModuleCat.ofHom
            (zmodTwoBoundary_comp_simplicialMapZModTwoChainMap ξ k)) := by
  rfl

@[simp] theorem simplicialMapZModTwoChainComplexMap_f {α β : Type u} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (k : ℕ) :
    (simplicialMapZModTwoChainComplexMap ξ).f k =
      ModuleCat.ofHom (simplicialMapZModTwoChainMap ξ k) := by rfl

@[simp] theorem simplicialMapZModTwoChainComplexMap_id {α : Type u} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    simplicialMapZModTwoChainComplexMap (PreAbstractSimplicialComplex.SimplicialMap.id K) =
      𝟙 K.zmodTwoChainComplex := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  rw [simplicialMapZModTwoChainComplexMap_f, HomologicalComplex.id_f,
    simplicialMapZModTwoChainMap_id]
  rfl

@[simp] theorem simplicialMapZModTwoChainComplexMap_comp {α β γ : Type u} [DecidableEq β]
    [DecidableEq γ] {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ}
    (η : PreAbstractSimplicialComplex.SimplicialMap L P)
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) :
    simplicialMapZModTwoChainComplexMap ξ ≫ simplicialMapZModTwoChainComplexMap η =
      simplicialMapZModTwoChainComplexMap (η.comp ξ) := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  rw [HomologicalComplex.comp_f]
  exact ModuleCat.hom_ext (simplicialMapZModTwoChainMap_comp η ξ k)

theorem simplicialMapZModTwoChainComplexMap_inclusion {α : Type u} [DecidableEq α]
    {L K : PreAbstractSimplicialComplex α} (h : L ≤ K) :
    simplicialMapZModTwoChainComplexMap (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) =
      PreAbstractSimplicialComplex.zmodTwoChainComplexMap h := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  rw [simplicialMapZModTwoChainComplexMap_f,
    PreAbstractSimplicialComplex.zmodTwoChainComplexMap_f,
    simplicialMapZModTwoChainMap_inclusion]

/-- Induced `ZMod 2`-linear homology morphism `H_m(K; ZMod 2) ⟶ H_m(L; ZMod 2)` for `ξ`. -/
noncomputable def simplicialMapZModTwoHomologyMap {α β : Type u} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (m : ℕ) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor α m).obj K ⟶
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor β m).obj L :=
  HomologicalComplex.homologyMap (simplicialMapZModTwoChainComplexMap ξ) m

theorem simplicialMapZModTwoHomologyMap_def {α β : Type u} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (m : ℕ) :
    simplicialMapZModTwoHomologyMap ξ m =
      HomologicalComplex.homologyMap (simplicialMapZModTwoChainComplexMap ξ) m := by rfl

@[simp] theorem simplicialMapZModTwoHomologyMap_id {α : Type u} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) (m : ℕ) :
    simplicialMapZModTwoHomologyMap (PreAbstractSimplicialComplex.SimplicialMap.id K) m =
      𝟙 ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor α m).obj K) := by
  rw [simplicialMapZModTwoHomologyMap_def, simplicialMapZModTwoChainComplexMap_id,
    HomologicalComplex.homologyMap_id]
  rfl

@[simp] theorem simplicialMapZModTwoHomologyMap_comp {α β γ : Type u} [DecidableEq β]
    [DecidableEq γ] {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ}
    (η : PreAbstractSimplicialComplex.SimplicialMap L P)
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (m : ℕ) :
    simplicialMapZModTwoHomologyMap ξ m ≫ simplicialMapZModTwoHomologyMap η m =
      simplicialMapZModTwoHomologyMap (η.comp ξ) m := by
  rw [simplicialMapZModTwoHomologyMap_def, simplicialMapZModTwoHomologyMap_def,
    simplicialMapZModTwoHomologyMap_def]
  refine (HomologicalComplex.homologyMap_comp _ _ m).symm.trans ?_
  rw [simplicialMapZModTwoChainComplexMap_comp]

theorem simplicialMapZModTwoHomologyMap_inclusion {α : Type u} [DecidableEq α]
    {L K : PreAbstractSimplicialComplex α} (h : L ≤ K) (m : ℕ) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor α m).map (homOfLE h) =
      simplicialMapZModTwoHomologyMap
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) m := by
  rw [PreAbstractSimplicialComplex.zmodTwoHomologyFunctor_map,
    simplicialMapZModTwoHomologyMap_def, simplicialMapZModTwoChainComplexMap_inclusion]

/-- Degree-`m` persistent homology functor `{ε // r ≤ ε} ⥤ ModuleCat (ZMod 2)` of a simplicial
tower `T`. -/
@[expose] noncomputable def towerHomologyFunctor {r : ℝ} (T : SimplicialComplexTower.{v} r)
    (m : ℕ) : {ε : ℝ // r ≤ ε} ⥤ ModuleCat.{v} (ZMod 2) where
  obj ε := (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (T.obj ε).Vertex m).obj
    (T.obj ε).complex
  map {ε ε'} h := @simplicialMapZModTwoHomologyMap _ _ (T.obj ε').decEq _ _ (T.map h.le) m
  map_id ε := by
    let _ := (T.obj ε).decEq
    have hid_eq :
        SimplicialComplexHom.id (T.obj ε) =
          @PreAbstractSimplicialComplex.SimplicialMap.id (T.obj ε).Vertex (T.obj ε).decEq
            (T.obj ε).complex := by
      refine DFunLike.ext _ _ fun a ↦ ?_
      rw [SimplicialComplexHom.id_apply, PreAbstractSimplicialComplex.SimplicialMap.id_apply]
    change @simplicialMapZModTwoHomologyMap _ _ (T.obj ε).decEq _ _ (T.map (le_refl ε.1)) m = _
    rw [T.map_id ε, hid_eq]
    exact @simplicialMapZModTwoHomologyMap_id _ (T.obj ε).decEq (T.obj ε).complex m
  map_comp {ε₁ ε₂ ε₃} f g := by
    let _ := (T.obj ε₂).decEq
    let _ := (T.obj ε₃).decEq
    have hcomp_eq :
        @PreAbstractSimplicialComplex.SimplicialMap.comp _ _ _ (T.obj ε₂).decEq
          (T.obj ε₃).decEq _ _ _ (T.map g.le) (T.map f.le) =
          SimplicialComplexHom.comp (T.map g.le) (T.map f.le) := by
      refine DFunLike.ext _ _ fun a ↦ ?_
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, SimplicialComplexHom.comp_apply]
    change @simplicialMapZModTwoHomologyMap _ _ (T.obj ε₃).decEq _ _ (T.map (f.le.trans g.le)) m =
      @simplicialMapZModTwoHomologyMap _ _ (T.obj ε₂).decEq _ _ (T.map f.le) m ≫
        @simplicialMapZModTwoHomologyMap _ _ (T.obj ε₃).decEq _ _ (T.map g.le) m
    rw [simplicialMapZModTwoHomologyMap_comp, hcomp_eq, T.map_comp f.le g.le]

@[simp] theorem towerHomologyFunctor_obj {r : ℝ} (T : SimplicialComplexTower.{v} r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) :
    (towerHomologyFunctor T m).obj ε =
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (T.obj ε).Vertex m).obj
        (T.obj ε).complex := by rfl

@[simp] theorem towerHomologyFunctor_map {r : ℝ} (T : SimplicialComplexTower.{v} r) (m : ℕ)
    {ε ε' : {ε : ℝ // r ≤ ε}} (h : ε ⟶ ε') :
    (towerHomologyFunctor T m).map h =
      @simplicialMapZModTwoHomologyMap _ _ (T.obj ε').decEq _ _ (T.map h.le) m := by rfl

/-- Degree-`m` persistent homology functor of `multiscaleMapper f T`. -/
noncomputable def multiscaleMapperHomologyFunctor {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (m : ℕ) :
    {ε : ℝ // r ≤ ε} ⥤ ModuleCat.{max v u} (ZMod 2) :=
  towerHomologyFunctor (multiscaleMapper f T) m

theorem multiscaleMapperHomologyFunctor_def {r : ℝ} {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (m : ℕ) :
    multiscaleMapperHomologyFunctor f T m =
      towerHomologyFunctor (multiscaleMapper f T) m := by
  rfl

@[simp] theorem multiscaleMapperHomologyFunctor_obj {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) :
    (multiscaleMapperHomologyFunctor f T m).obj ε =
      (towerHomologyFunctor (multiscaleMapper f T) m).obj ε := by rfl

/-- Degree-`m` Betti number `β_m^ε` of a simplicial tower `T` at scale `ε`. -/
noncomputable def towerBetti {r : ℝ} (T : SimplicialComplexTower.{v} r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) : ℕ :=
  Module.finrank (ZMod 2) ((towerHomologyFunctor T m).obj ε)

theorem towerBetti_def {r : ℝ} (T : SimplicialComplexTower.{v} r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) :
    towerBetti T m ε = Module.finrank (ZMod 2) ((towerHomologyFunctor T m).obj ε) := by rfl

theorem towerBetti_eq_simplicialBetti {r : ℝ} (T : SimplicialComplexTower.{v} r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) :
    towerBetti T m ε = simplicialBetti (T.obj ε).complex m := by rfl

/-- Degree-`m` Betti number `β_m^ε` of `multiscaleMapper f T` at scale `ε`. -/
noncomputable def multiscaleMapperBetti {r : ℝ} {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) : ℕ :=
  towerBetti (multiscaleMapper f T) m ε

theorem multiscaleMapperBetti_def {r : ℝ} {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (m : ℕ) (ε : {ε : ℝ // r ≤ ε}) :
    multiscaleMapperBetti f T m ε = towerBetti (multiscaleMapper f T) m ε := by rfl

/-- At every scale `ε`, `multiscaleMapperBetti` equals the simplicial Betti number of `mapper`. -/
theorem multiscaleMapperBetti_eq_simplicialBetti_mapper {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (m : ℕ)
    (ε : {ε : ℝ // r ≤ ε}) :
    multiscaleMapperBetti f T m ε =
      simplicialBetti (mapper f (T.obj ε).sets).toPreAbstractSimplicialComplex m := by
  rw [multiscaleMapperBetti_def, towerBetti_eq_simplicialBetti,
    multiscaleMapper_complex_eq_mapper]
  rfl

end SimplicialHomologyAndTowers

end Papers.arxiv_1903_02755
