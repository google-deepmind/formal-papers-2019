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

public import Papers.arxiv_1903_02755.MultiscalePersistence
public import Papers.arxiv_1903_02755.ReebSpace

/-!
# Homological Violation Criteria for Detecting a Bad Mapper

This module proves soundness and completeness criteria linking disconnected cluster intersections
`C_u ∩ C_v` to `β₀ > 1` for cover nerves, Mapper complexes, and persistent Betti mode estimators on
Multiscale Mapper, under standard Lean axioms.

## Main declarations

- `simplicialBetti_zero_le_one_of_isOpenCover`: soundness (`β₀ ≤ 1` for the nerve of any open cover
  of a connected space).
- `not_connectedSpace_of_one_lt_simplicialBetti_mapper`,
  `not_contractibleSpace_of_one_lt_simplicialBetti_mapper`,
  `edge_violation_of_one_lt_persistentMultiscaleBetti`: persistent `β₀ > 1` on `C_u ∩ C_v` detects a
  genuine non-contractibility violation and Reeb-space mismatch against `mapperEdgeComplex`.
- `two_le_simplicialBetti_mapper_of_disconnected`,
  `two_le_persistentMultiscaleBetti_of_disconnected`,
  `simplicialBetti_zero_eq_two_of_two_connected_components`: completeness (`2 ≤ β₀` whenever
  `C_u ∩ C_v` is disconnected, and exact computation `β₀ = 2` on a two-component space).

## Source correspondence

Formalizes Section `sec:det bad`, Subsection  ("Our Algorithm:
Clustering-Independent Version") of `main.tex` (`arXiv:1903.02755v2`).
-/

public section

namespace Papers.arxiv_1903_02755

open scoped ContinuousMap

/-! ### Soundness and completeness of `β₀ > 1` on cluster overlaps -/

section HomologicalViolationCriteria

open CategoryTheory

/-- Equivalence between `H₀(K; ZMod 2)` and `C₀(K) / im(∂₀)`. -/
private noncomputable def zmodTwoHomologyZeroEquiv {V : Type*}
    (K : PreAbstractSimplicialComplex V) :
    ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj K) ≃ₗ[ZMod 2]
      K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0) :=
  let S := K.zmodTwoChainComplex.sc 0
  have hg0 : S.g = 0 := K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
  have hker : LinearMap.ker S.g.hom = ⊤ := by ext x; simp [hg0]
  let eK : LinearMap.ker S.g.hom ≃ₗ[ZMod 2] K.ZModTwoChain 0 := LinearEquiv.ofTop _ hker
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  have hrange : (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
      LinearMap.range (K.zmodTwoBoundary 0) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
      ShortComplex.moduleCatToCycles]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      have aux : ∀ (p : ℕ), p = 1 → ∀ (y' : K.zmodTwoChainComplex.X p),
          (K.zmodTwoChainComplex.d p 0).hom y' ∈ LinearMap.range (K.zmodTwoBoundary 0) := by
        rintro _ rfl y'; exact ⟨y', rfl⟩
      exact aux _ hprev y
    · rintro ⟨z, rfl⟩
      have aux : ∀ (p : ℕ), p = 1 → ∃ y : K.zmodTwoChainComplex.X p,
          (K.zmodTwoChainComplex.d p 0).hom y = K.zmodTwoBoundary 0 z := by
        rintro _ rfl; exact ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := aux _ hprev
      refine ⟨⟨(S.f.hom y : K.ZModTwoChain 0), by simp [hg0]⟩, ⟨y, Subtype.ext rfl⟩, hy⟩
  (S.moduleCatHomologyIso.toLinearEquiv).trans (Submodule.Quotient.equiv _ _ eK hrange)

private theorem zmodTwoChain_eq_sum_single {V : Type*} (K : PreAbstractSimplicialComplex V)
    (c : K.ZModTwoChain 0) :
    c = ∑ v ∈ c.support, c v • Finsupp.single v (1 : ZMod 2) := by
  conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem boundary_edge_diff_mem_range {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {a b : V} (hab : a ≠ b) (he : ({a, b} : Finset V) ∈ K)
    (ha : ({a} : Finset V) ∈ K) (hb : ({b} : Finset V) ∈ K) :
    Finsupp.single (⟨{a}, ha, Finset.card_singleton a⟩ : K.Simplex 0) (1 : ZMod 2) -
        Finsupp.single (⟨{b}, hb, Finset.card_singleton b⟩ : K.Simplex 0) 1 ∈
      LinearMap.range (K.zmodTwoBoundary 0) := by
  classical
  let e : K.Simplex 1 := ⟨{a, b}, he, Finset.card_pair hab⟩
  refine ⟨Finsupp.single e 1, ?_⟩
  rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul,
    PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def]
  let sa : {x // x ∈ ({a, b} : Finset V)} := ⟨a, Finset.mem_insert_self a {b}⟩
  let sb : {x // x ∈ ({a, b} : Finset V)} :=
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hsa_ne : sa ≠ sb := fun h ↦ hab (congrArg Subtype.val h)
  have hattach : ({a, b} : Finset V).attach = {sa, sb} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp hx).imp Subtype.ext
      (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
  change (∑ v ∈ ({a, b} : Finset V).attach,
      Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex e v.2) (1 : ZMod 2)) = _
  rw [hattach, Finset.sum_pair hsa_ne]
  have hEa : PreAbstractSimplicialComplex.Simplex.eraseVertex e sa.2 =
      ⟨{b}, hb, Finset.card_singleton b⟩ := by
    apply Subtype.ext; ext x
    simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, e, sa,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact absurd rfl hx
      · rfl
    · rintro rfl
      exact ⟨hab.symm, Or.inr rfl⟩
  have hEb : PreAbstractSimplicialComplex.Simplex.eraseVertex e sb.2 =
      ⟨{a}, ha, Finset.card_singleton a⟩ := by
    apply Subtype.ext; ext x
    simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, e, sb,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl
      exact ⟨hab, Or.inl rfl⟩
  rw [hEa, hEb, sub_eq_add_neg, add_comm]
  congr 1
  rw [← Finsupp.single_neg]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg]

/-- **Soundness (`β₀ ≤ 1`)**: the nerve of any open cover of a connected space has `β₀ ≤ 1`. -/
theorem simplicialBetti_zero_le_one_of_isOpenCover {S ι : Type*} [TopologicalSpace S]
    [ConnectedSpace S] (W : ι → Set S) (hopen : IsOpenCover W) (hW : ∀ i, (W i).Nonempty) :
    simplicialBetti (coverNerve W hW).toPreAbstractSimplicialComplex 0 ≤ 1 := by
  classical
  let K := (coverNerve W hW).toPreAbstractSimplicialComplex
  rw [simplicialBetti_def, (zmodTwoHomologyZeroEquiv K).finrank_eq]
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := S)
  obtain ⟨i₀, hi₀⟩ := hopen.exists_mem x₀
  have hmem_sing : ∀ i : ι, ({i} : Finset ι) ∈ K := fun i ↦
    (coverNerve W hW).singleton_mem i
  let v₀ : K.Simplex 0 := ⟨{i₀}, hmem_sing i₀, Finset.card_singleton i₀⟩
  let q := Submodule.mkQ (LinearMap.range (K.zmodTwoBoundary 0))
  let P : ι → Prop := fun i ↦
    q (Finsupp.single ⟨{i}, hmem_sing i, Finset.card_singleton i⟩ 1) = q (Finsupp.single v₀ 1)
  have hstep : ∀ {i j : ι}, (W i ∩ W j).Nonempty → P i → P j := by
    rintro i j ⟨x, hxi, hxj⟩ hPi
    by_cases hij : i = j
    · subst hij; exact hPi
    · have hijK : ({i, j} : Finset ι) ∈ K := by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_coverNerve_iff]
        refine ⟨Finset.insert_nonempty i {j}, x, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hxi
        · rw [Finset.mem_singleton.mp hk]; exact hxj
      have hdiff := boundary_edge_diff_mem_range hij hijK (hmem_sing i) (hmem_sing j)
      have hqeq : q (Finsupp.single ⟨{j}, hmem_sing j, Finset.card_singleton j⟩ 1) =
          q (Finsupp.single ⟨{i}, hmem_sing i, Finset.card_singleton i⟩ 1) := by
        rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.neg_mem_iff _).mp
          (by simpa [neg_sub] using hdiff))
      exact hqeq.trans hPi
  let U : Set S := ⋃ (i : ι) (_ : P i), W i
  let V : Set S := ⋃ (i : ι) (_ : ¬ P i), W i
  have hU_open : IsOpen U := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hopen.isOpen i
  have hV_open : IsOpen V := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hopen.isOpen i
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun x hxU hxV ↦ by
    simp only [U, Set.mem_iUnion, exists_prop] at hxU
    simp only [V, Set.mem_iUnion, exists_prop] at hxV
    obtain ⟨i, hPi, hxi⟩ := hxU
    obtain ⟨j, hnPj, hxj⟩ := hxV
    exact hnPj (hstep ⟨x, hxi, hxj⟩ hPi)
  have huniv : U ∪ V = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_iUnion, exists_prop]
    obtain ⟨i, hxi⟩ := hopen.exists_mem x
    by_cases hPi : P i
    · exact Or.inl ⟨i, hPi, hxi⟩
    · exact Or.inr ⟨i, hPi, hxi⟩
  have hU_clopen : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp ?_, hU_open⟩
    have hVc : Uᶜ = V := by
      ext x; constructor
      · intro hx; exact (huniv ▸ Set.mem_univ x).resolve_left hx
      · intro hxU hx; exact Set.disjoint_left.mp hdisj hx hxU
    rw [hVc]; exact hV_open
  have hU_ne : U.Nonempty := ⟨x₀, Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨rfl, hi₀⟩⟩⟩
  have hU_univ : U = Set.univ := hU_clopen.eq_univ hU_ne
  have hP_all : ∀ i : ι, P i := fun i ↦ by
    obtain ⟨x, hxi⟩ := hW i
    have hxU : x ∈ U := hU_univ ▸ Set.mem_univ x
    simp only [U, Set.mem_iUnion, exists_prop] at hxU
    obtain ⟨j, hPj, hxj⟩ := hxU
    exact hstep ⟨x, hxj, hxi⟩ hPj
  let φ : ZMod 2 →ₗ[ZMod 2] (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
    LinearMap.toSpanSingleton (ZMod 2) _ (q (Finsupp.single v₀ 1))
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨∑ v ∈ c.support, c v, ?_⟩
    simp only [φ, LinearMap.toSpanSingleton_apply, Finset.sum_smul]
    conv_rhs => rw [zmodTwoChain_eq_sum_single K c]
    change _ = q (∑ v ∈ c.support, c v • Finsupp.single v 1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul]
    congr 1
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp v.2.2
    have hv_eq : v = ⟨{i}, hmem_sing i, Finset.card_singleton i⟩ := Subtype.ext hi
    rw [hv_eq]
    exact (hP_all i).symm
  calc
    Module.finrank (ZMod 2) (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0))
        ≤ Module.finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = 1 := CommSemiring.finrank_self (ZMod 2)

/-- If `β₀(M(A, U, f)) > 1` for an open cover `U` of `Set.range f` on a locally path-connected
space `A`, then `A` is disconnected. -/
theorem not_connectedSpace_of_one_lt_simplicialBetti_mapper {A Z : Type*} [TopologicalSpace A]
    [TopologicalSpace Z] [LocallyPathConnectedSpace A] {f : A → Z} (hf : Continuous f)
    (U : CoverOn (Set.range f)) (hopen : ∀ i : U.Idx, IsOpen (U.sets i))
    (hbetti : 1 < simplicialBetti (mapper f U.sets).toPreAbstractSimplicialComplex 0) :
    ¬ ConnectedSpace A := fun _ ↦ by
  have hcov : IsOpenCover (pullbackCover f U.sets) :=
    isOpenCover_pullbackCover hf hopen U.isCoverOf
  have hle := simplicialBetti_zero_le_one_of_isOpenCover (pullbackCover f U.sets) hcov
    (pullbackCover_nonempty f U.sets)
  rw [coverNerve_def] at hle
  rw [mapper_def] at hbetti
  omega

/-- If `β₀(M(A, U, f)) > 1` for an open cover `U`, then `A` is not contractible. -/
theorem not_contractibleSpace_of_one_lt_simplicialBetti_mapper {A Z : Type*} [TopologicalSpace A]
    [TopologicalSpace Z] [LocallyPathConnectedSpace A] {f : A → Z} (hf : Continuous f)
    (U : CoverOn (Set.range f)) (hopen : ∀ i : U.Idx, IsOpen (U.sets i))
    (hbetti : 1 < simplicialBetti (mapper f U.sets).toPreAbstractSimplicialComplex 0) :
    ¬ ContractibleSpace A := fun _ ↦
  not_connectedSpace_of_one_lt_simplicialBetti_mapper hf U hopen hbetti
    (connectedSpace_of_contractibleSpace (A := A))

/-- Multiscale `β₀ > 1` criterion (Section 4.2): when the persistent mode estimator `β₀ = k > 1`
on an overlap `Cu ∩ Cv`, `↥(Cu ∩ Cv)` is non-contractible and its Reeb space is not homotopy
equivalent to the single Mapper edge. -/
theorem edge_violation_of_one_lt_persistentMultiscaleBetti {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (f : X → Z) {Cu Cv : Set X}
    (hfS : Continuous (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)))
    [LocallyPathConnectedSpace ↥(Cu ∩ Cv)]
    {r : ℝ} (T' : CoverTower (Set.range (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X))) r)
    (hopen : ∀ (ε : {ε : ℝ // r ≤ ε}) (i : (T'.obj ε).Idx), IsOpen ((T'.obj ε).sets i))
    {E : Finset {ε : ℝ // r ≤ ε}} {k : ℕ} (hk : 1 < k)
    (hpers : IsPersistentMultiscaleBetti
      (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) T' E 0 k) :
    ¬ ContractibleSpace ↥(Cu ∩ Cv) ∧
      IsEmpty (ReebSpace (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) ≃ₕ
        mapperEdgeComplex.Realization) := by
  let fS := f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)
  rw [isPersistentMultiscaleBetti_def, isPersistentBetti_def] at hpers
  obtain ⟨ε, _, hε⟩ := hpers.1
  have hbetti :
      1 < simplicialBetti (mapper fS (T'.obj ε).sets).toPreAbstractSimplicialComplex 0 := by
    rw [← multiscaleMapperBetti_eq_simplicialBetti_mapper fS T' 0 ε, multiscaleMapperBetti_def, hε]
    exact hk
  have hnconn : ¬ ConnectedSpace ↥(Cu ∩ Cv) :=
    not_connectedSpace_of_one_lt_simplicialBetti_mapper hfS (T'.obj ε) (hopen ε) hbetti
  refine ⟨fun _ ↦ hnconn (connectedSpace_of_contractibleSpace), ⟨fun e ↦ ?_⟩⟩
  have : ContractibleSpace (ReebSpace fS) := e.contractibleSpace
  have hconnR : ConnectedSpace (ReebSpace fS) := connectedSpace_of_contractibleSpace
  exact hnconn ((connectedSpace_reebSpace_iff fS).mp hconnR)

/-- Helper: a nontrivial clopen split of `A` yields `2 ≤ β₀` for any finite-faced connected cover
nerve. -/
private theorem two_le_simplicialBetti_of_clopen_split {A ι : Type*} [TopologicalSpace A]
    {G : Set A} (hG_clopen : IsClopen G) (hG_ne : G.Nonempty) (hGc_ne : Gᶜ.Nonempty)
    (C : ι → Set A) (hC_cov : ⋃ i, C i = Set.univ) (hC_ne : ∀ i, (C i).Nonempty)
    (hC_conn : ∀ i, IsConnected (C i))
    (hfin : (coverNerve C hC_ne).faces.Finite) :
    2 ≤ simplicialBetti (coverNerve C hC_ne).toPreAbstractSimplicialComplex 0 := by
  classical
  let K := (coverNerve C hC_ne).toPreAbstractSimplicialComplex
  have hfinK : K.faces.Finite := hfin
  have : FiniteDimensional (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor ι 0).obj K) :=
    PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite hfinK 0
  rw [simplicialBetti_def, (zmodTwoHomologyZeroEquiv K).finrank_eq]
  have : FiniteDimensional (ZMod 2)
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
    Module.Finite.equiv (zmodTwoHomologyZeroEquiv K)
  have hsplit : ∀ i : ι, C i ⊆ G ∨ C i ⊆ Gᶜ := fun i ↦ by
    by_cases hCG : (C i ∩ G).Nonempty
    · exact Or.inl ((hC_conn i).isPreconnected.subset_isClopen hG_clopen hCG)
    · refine Or.inr fun x hx hxG ↦ hCG ⟨x, hx, hxG⟩
  let ψ : K.ZModTwoChain 0 →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun v ↦
      let i := (Finset.card_eq_one.mp v.2.2).choose
      if C i ⊆ G then (1, 0) else (0, 1)
  have hψ_sing : ∀ {i : ι} (hi : ({i} : Finset ι) ∈ K),
      ψ (Finsupp.single ⟨{i}, hi, Finset.card_singleton i⟩ 1) =
        if C i ⊆ G then (1, 0) else (0, 1) := fun {i} hi ↦ by
    simp only [ψ, Finsupp.linearCombination_single, one_smul]
    have hm : (Finset.card_eq_one.mp
        (⟨{i}, hi, Finset.card_singleton i⟩ : K.Simplex 0).2.2).choose = i :=
      Finset.singleton_injective (Finset.card_eq_one.mp
        (⟨{i}, hi, Finset.card_singleton i⟩ : K.Simplex 0).2.2).choose_spec.symm
    rw [hm]
  have hker : LinearMap.range (K.zmodTwoBoundary 0) ≤ LinearMap.ker ψ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single σ a =>
      rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, map_smul,
        PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def, map_sum, smul_eq_zero]
      right
      obtain ⟨i, j, hij, hσ⟩ := Finset.card_eq_two.mp σ.2.2
      have hσK : ({i, j} : Finset ι) ∈ K := hσ ▸ σ.2.1
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_coverNerve_iff] at hσK
      obtain ⟨x, hx⟩ := hσK.2
      have hxi : x ∈ C i := Set.mem_iInter₂.mp hx i (Finset.mem_insert_self i {j})
      have hxj : x ∈ C j :=
        Set.mem_iInter₂.mp hx j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hiK : ({i} : Finset ι) ∈ K := (coverNerve C hC_ne).singleton_mem i
      have hjK : ({j} : Finset ι) ∈ K := (coverNerve C hC_ne).singleton_mem j
      have hsame : (C i ⊆ G) ↔ (C j ⊆ G) := by
        rcases hsplit i with hiG | hiGc <;> rcases hsplit j with hjG | hjGc
        · exact ⟨fun _ ↦ hjG, fun _ ↦ hiG⟩
        · exact absurd (hiG hxi) (hjGc hxj)
        · exact absurd (hjG hxj) (hiGc hxi)
        · exact ⟨fun h ↦ (hiGc hxi (h hxi)).elim, fun h ↦ (hjGc hxj (h hxj)).elim⟩
      let sa : {z // z ∈ σ.1} := ⟨i, hσ ▸ Finset.mem_insert_self i {j}⟩
      let sb : {z // z ∈ σ.1} :=
        ⟨j, hσ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      have hattach : σ.1.attach = {sa, sb} := by
        ext ⟨z, hz⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hz' : z ∈ ({i, j} : Finset ι) := hσ ▸ hz
        exact (Finset.mem_insert.mp hz').imp Subtype.ext
          (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
      have hpne : sa ≠ sb := fun h ↦ hij (congrArg Subtype.val h)
      have hEi : PreAbstractSimplicialComplex.Simplex.eraseVertex σ sa.2 =
          ⟨{j}, hjK, Finset.card_singleton j⟩ := by
        apply Subtype.ext; ext z
        simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, Finset.mem_erase,
          hσ, Finset.mem_insert, Finset.mem_singleton, sa]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · exact absurd rfl hz
          · rfl
        · rintro rfl
          exact ⟨hij.symm, Or.inr rfl⟩
      have hEj : PreAbstractSimplicialComplex.Simplex.eraseVertex σ sb.2 =
          ⟨{i}, hiK, Finset.card_singleton i⟩ := by
        apply Subtype.ext; ext z
        simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, Finset.mem_erase,
          hσ, Finset.mem_insert, Finset.mem_singleton, sb]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · rfl
          · exact absurd rfl hz
        · rintro rfl
          exact ⟨hij, Or.inl rfl⟩
      rw [hattach, Finset.sum_pair hpne]
      change ψ (Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex σ sa.2) 1) +
        ψ (Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex σ sb.2) 1) = 0
      rw [hEi, hEj, hψ_sing hjK, hψ_sing hiK]
      simp only [hsame]
      by_cases hjG : C j ⊆ G
      · simp only [hjG, ↓reduceIte]; decide
      · simp only [hjG, ↓reduceIte]; decide
  let ψbar := Submodule.liftQ (LinearMap.range (K.zmodTwoBoundary 0)) ψ hker
  obtain ⟨x₁, hx₁G⟩ := hG_ne
  obtain ⟨i₁, hxi₁⟩ := Set.mem_iUnion.mp (hC_cov ▸ Set.mem_univ x₁)
  have hi₁G : C i₁ ⊆ G := (hC_conn i₁).isPreconnected.subset_isClopen hG_clopen ⟨x₁, hxi₁, hx₁G⟩
  obtain ⟨x₂, hx₂Gc⟩ := hGc_ne
  obtain ⟨i₂, hxi₂⟩ := Set.mem_iUnion.mp (hC_cov ▸ Set.mem_univ x₂)
  have hi₂nG : ¬ (C i₂ ⊆ G) := fun hsub ↦ hx₂Gc (hsub hxi₂)
  have hsurj : Function.Surjective ψbar := fun ⟨a, b⟩ ↦ by
    let c : K.ZModTwoChain 0 :=
      a • Finsupp.single ⟨{i₁}, (coverNerve C hC_ne).singleton_mem i₁, Finset.card_singleton i₁⟩ 1 +
      b • Finsupp.single ⟨{i₂}, (coverNerve C hC_ne).singleton_mem i₂, Finset.card_singleton i₂⟩ 1
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    simp only [ψbar, Submodule.liftQ_apply, c, map_add, map_smul,
      hψ_sing ((coverNerve C hC_ne).singleton_mem i₁),
      hψ_sing ((coverNerve C hC_ne).singleton_mem i₂), hi₁G, hi₂nG, ↓reduceIte]
    ext <;> simp
  calc
    2 = Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := by
          rw [Module.finrank_prod, CommSemiring.finrank_self (ZMod 2)]
    _ ≤ Module.finrank (ZMod 2) (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
          LinearMap.finrank_le_finrank_of_surjective hsurj

/-- **Completeness**: if `Cu ∩ Cv` is disconnected and `mapper fS U'.sets` has finitely many faces,
then `2 ≤ β₀(mapper fS U'.sets)`. -/
theorem two_le_simplicialBetti_mapper_of_disconnected {X Z : Type*} [TopologicalSpace X]
    {f : X → Z} {Cu Cv : Set X} (hdisc : Nontrivial (ConnectedComponents ↥(Cu ∩ Cv)))
    (U' : CoverOn (Set.range (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X))))
    (hfin : (mapper (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) U'.sets).faces.Finite) :
    2 ≤ simplicialBetti
      (mapper (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) U'.sets).toPreAbstractSimplicialComplex 0 := by
  let fS := f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)
  have hnconn : ¬ ConnectedSpace ↥(Cu ∩ Cv) :=
    not_connectedSpace_of_nontrivial_connectedComponents hdisc
  have hneS : Nonempty ↥(Cu ∩ Cv) := by
    obtain ⟨c, _⟩ := hdisc
    obtain ⟨x, _⟩ := Quotient.mk_surjective c
    exact ⟨x⟩
  have hnpre : ¬ IsPreconnected (Set.univ : Set ↥(Cu ∩ Cv)) := fun hpre ↦
    hnconn (@ConnectedSpace.mk _ _ ⟨hpre⟩ hneS)
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnpre
  push Not at hnpre
  obtain ⟨U, V, hU_closed, hV_closed, hUV_cov, hUV_disj, hnU, hnV⟩ := hnpre
  have hG_ne : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hnV (fun x hx ↦ (hUV_cov hx).elim (fun hxU ↦ (h ▸ hxU).elim) id)
  have hV_ne : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hnU (fun x hx ↦ (hUV_cov hx).elim id (fun hxV ↦ (h ▸ hxV).elim))
  have hVc : Uᶜ = V := by
    ext x
    constructor
    · intro hxU
      exact (hUV_cov (Set.mem_univ x)).resolve_left hxU
    · intro hxV hxU
      have : x ∈ (Set.univ ∩ (U ∩ V) : Set ↥(Cu ∩ Cv)) := ⟨Set.mem_univ x, hxU, hxV⟩
      rw [hUV_disj] at this
      exact this
  have hG_clopen : IsClopen U := ⟨hU_closed, isClosed_compl_iff.mp (hVc ▸ hV_closed)⟩
  have hGc_ne : Uᶜ.Nonempty := hVc ▸ hV_ne
  have hfin' : (coverNerve (pullbackCover fS U'.sets)
      (pullbackCover_nonempty fS U'.sets)).faces.Finite := by
    rwa [coverNerve_def, ← mapper_def]
  rw [mapper_def, ← coverNerve_def]
  exact two_le_simplicialBetti_of_clopen_split hG_clopen hG_ne hGc_ne
    (pullbackCover fS U'.sets) (iUnion_pullbackCover_eq_univ U'.isCoverOf)
    (pullbackCover_nonempty fS U'.sets)
    (fun idx ↦ by
      rw [pullbackCover_apply]; exact (isPathConnected_pathComponentSet _ _).isConnected)
    hfin'

/-- Multiscale completeness: if `Cu ∩ Cv` is disconnected and every grid scale produces a
finite-faced Mapper complex, then every persistent Betti mode `k` satisfies `2 ≤ k`. -/
theorem two_le_persistentMultiscaleBetti_of_disconnected {X Z : Type*} [TopologicalSpace X]
    (f : X → Z) {Cu Cv : Set X} (hdisc : Nontrivial (ConnectedComponents ↥(Cu ∩ Cv)))
    {r : ℝ} (T' : CoverTower (Set.range (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X))) r)
    {E : Finset {ε : ℝ // r ≤ ε}}
    (hfin : ∀ ε ∈ E, (mapper (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) (T'.obj ε).sets).faces.Finite)
    {k : ℕ}
    (hpers : IsPersistentMultiscaleBetti
      (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) T' E 0 k) :
    2 ≤ k := by
  rw [isPersistentMultiscaleBetti_def, isPersistentBetti_def] at hpers
  obtain ⟨ε, hε, rfl⟩ := hpers.1
  rw [← multiscaleMapperBetti_def, multiscaleMapperBetti_eq_simplicialBetti_mapper]
  exact two_le_simplicialBetti_mapper_of_disconnected hdisc (T'.obj ε) (hfin ε hε)

/-- Exact two-component computation: if `A` is the disjoint union of two open connected subsets
`U₀, U₁` and `W` is an open cover of `A` by nonempty connected sets, then `β₀(nerve(W)) = 2`. -/
theorem simplicialBetti_zero_eq_two_of_two_connected_components {A ι : Type*} [TopologicalSpace A]
    {U₀ U₁ : Set A} (hU₀_open : IsOpen U₀) (hU₁_open : IsOpen U₁) (hdisj : Disjoint U₀ U₁)
    (huniv : U₀ ∪ U₁ = Set.univ) (hU₀_conn : IsConnected U₀) (hU₁_conn : IsConnected U₁)
    (W : ι → Set A) (hopen : IsOpenCover W) (hW : ∀ i, (W i).Nonempty)
    (hW_conn : ∀ i, IsConnected (W i)) :
    simplicialBetti (coverNerve W hW).toPreAbstractSimplicialComplex 0 = 2 := by
  classical
  let K := (coverNerve W hW).toPreAbstractSimplicialComplex
  rw [simplicialBetti_def, (zmodTwoHomologyZeroEquiv K).finrank_eq]
  have hU₁_eq : U₀ᶜ = U₁ := by
    ext x; constructor
    · intro hx; exact (huniv ▸ Set.mem_univ x).resolve_left hx
    · intro hx₁ hx₀; exact Set.disjoint_left.mp hdisj hx₀ hx₁
  have hU₀_eq : U₁ᶜ = U₀ := by rw [← hU₁_eq, compl_compl]
  have hU₀_clopen : IsClopen U₀ := ⟨isOpen_compl_iff.mp (hU₁_eq ▸ hU₁_open), hU₀_open⟩
  have hU₁_clopen : IsClopen U₁ := ⟨isOpen_compl_iff.mp (hU₀_eq ▸ hU₀_open), hU₁_open⟩
  have hsplit : ∀ i : ι, W i ⊆ U₀ ∨ W i ⊆ U₁ := fun i ↦ by
    by_cases h0 : (W i ∩ U₀).Nonempty
    · exact Or.inl ((hW_conn i).isPreconnected.subset_isClopen hU₀_clopen h0)
    · refine Or.inr fun x hx ↦ (huniv ▸ Set.mem_univ x).resolve_left fun hx₀ ↦ h0 ⟨x, hx, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hU₀_conn.nonempty
  obtain ⟨i₀, hi₀⟩ := hopen.exists_mem x₀
  obtain ⟨x₁, hx₁⟩ := hU₁_conn.nonempty
  obtain ⟨i₁, hi₁⟩ := hopen.exists_mem x₁
  have hi₀U : W i₀ ⊆ U₀ := (hW_conn i₀).isPreconnected.subset_isClopen hU₀_clopen ⟨x₀, hi₀, hx₀⟩
  have hi₁U : W i₁ ⊆ U₁ := (hW_conn i₁).isPreconnected.subset_isClopen hU₁_clopen ⟨x₁, hi₁, hx₁⟩
  let q := Submodule.mkQ (LinearMap.range (K.zmodTwoBoundary 0))
  have hreach_half : ∀ {U_part : Set A} {i_base : ι},
      IsOpen U_part → IsConnected U_part → W i_base ⊆ U_part →
      (∀ i : ι, (W i ∩ U_part).Nonempty → W i ⊆ U_part) →
      ∀ i : ι, W i ⊆ U_part →
        q (Finsupp.single ⟨{i}, (coverNerve W hW).singleton_mem i, Finset.card_singleton i⟩ 1) =
          q (Finsupp.single
            ⟨{i_base}, (coverNerve W hW).singleton_mem i_base, Finset.card_singleton i_base⟩ 1) :=
    fun {U_part} {i_base} hUp_open hUp_conn hbase_sub hkeep i hi_sub ↦ by
      let Q : ι → Prop := fun j ↦
        q (Finsupp.single ⟨{j}, (coverNerve W hW).singleton_mem j, Finset.card_singleton j⟩ 1) =
          q (Finsupp.single
            ⟨{i_base}, (coverNerve W hW).singleton_mem i_base, Finset.card_singleton i_base⟩ 1)
      have hstep : ∀ {a b : ι}, (W a ∩ W b).Nonempty → Q a → Q b := by
        rintro a b ⟨x, hxa, hxb⟩ hQa
        by_cases hab : a = b
        · subst hab; exact hQa
        · have habK : ({a, b} : Finset ι) ∈ K := by
            rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_coverNerve_iff]
            refine ⟨Finset.insert_nonempty a {b}, x, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hk
            · exact hxa
            · rw [Finset.mem_singleton.mp hk]; exact hxb
          have hdiff := boundary_edge_diff_mem_range hab habK
            ((coverNerve W hW).singleton_mem a) ((coverNerve W hW).singleton_mem b)
          have hqeq :
              q (Finsupp.single ⟨{b}, (coverNerve W hW).singleton_mem b,
                  Finset.card_singleton b⟩ 1) =
                q (Finsupp.single ⟨{a}, (coverNerve W hW).singleton_mem a,
                  Finset.card_singleton a⟩ 1) := by
            rw [← sub_eq_zero, ← map_sub]
            exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.neg_mem_iff _).mp
              (by simpa [neg_sub] using hdiff))
          exact hqeq.trans hQa
      let G1 : Set A := ⋃ (j : ι) (_ : W j ⊆ U_part ∧ Q j), W j
      let G2 : Set A := ⋃ (j : ι) (_ : W j ⊆ U_part ∧ ¬ Q j), W j
      have hG1_open : IsOpen G1 := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen.isOpen j
      have hG2_open : IsOpen G2 := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen.isOpen j
      have hcov_U : U_part ⊆ G1 ∪ G2 := fun x hx ↦ by
        obtain ⟨j, hxj⟩ := hopen.exists_mem x
        have hjU : W j ⊆ U_part := hkeep j ⟨x, hxj, hx⟩
        by_cases hQj : Q j
        · exact Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨hjU, hQj⟩, hxj⟩⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨hjU, hQj⟩, hxj⟩⟩)
      have hdisj_G : Disjoint G1 G2 := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [G1, Set.mem_iUnion, exists_prop] at hx1
        simp only [G2, Set.mem_iUnion, exists_prop] at hx2
        obtain ⟨a, ⟨_, hQa⟩, hxa⟩ := hx1
        obtain ⟨b, ⟨_, hnQb⟩, hxb⟩ := hx2
        exact hnQb (hstep ⟨x, hxa, hxb⟩ hQa)
      have hG1_ne : (U_part ∩ G1).Nonempty := by
        obtain ⟨z, hz⟩ := hW i_base
        exact ⟨z, hbase_sub hz,
          Set.mem_iUnion.mpr ⟨i_base, Set.mem_iUnion.mpr ⟨⟨hbase_sub, rfl⟩, hz⟩⟩⟩
      have hsub_G1 : U_part ⊆ G1 := by
        rcases hUp_conn.isPreconnected.subset_or_subset hG1_open hG2_open hdisj_G hcov_U with h | h
        · exact h
        · obtain ⟨z, hzU, hz1⟩ := hG1_ne
          have hz2 := h hzU
          exact absurd hz2 (Set.disjoint_left.mp hdisj_G hz1)
      obtain ⟨z, hz⟩ := hW i
      have hz1 : z ∈ G1 := hsub_G1 (hi_sub hz)
      simp only [G1, Set.mem_iUnion, exists_prop] at hz1
      obtain ⟨j, ⟨_, hQj⟩, hzj⟩ := hz1
      exact hstep ⟨z, hzj, hz⟩ hQj
  have h0_reach : ∀ i : ι, W i ⊆ U₀ →
      q (Finsupp.single ⟨{i}, (coverNerve W hW).singleton_mem i, Finset.card_singleton i⟩ 1) =
        q (Finsupp.single ⟨{i₀}, (coverNerve W hW).singleton_mem i₀, Finset.card_singleton i₀⟩ 1) :=
    hreach_half hU₀_open hU₀_conn hi₀U
      (fun j h ↦ (hW_conn j).isPreconnected.subset_isClopen hU₀_clopen h)
  have h1_reach : ∀ i : ι, W i ⊆ U₁ →
      q (Finsupp.single ⟨{i}, (coverNerve W hW).singleton_mem i, Finset.card_singleton i⟩ 1) =
        q (Finsupp.single ⟨{i₁}, (coverNerve W hW).singleton_mem i₁, Finset.card_singleton i₁⟩ 1) :=
    hreach_half hU₁_open hU₁_conn hi₁U
      (fun j h ↦ (hW_conn j).isPreconnected.subset_isClopen hU₁_clopen h)
  let φ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2]
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
    (LinearMap.toSpanSingleton (ZMod 2) _ (q (Finsupp.single
        ⟨{i₀}, (coverNerve W hW).singleton_mem i₀, Finset.card_singleton i₀⟩ 1))).coprod
      (LinearMap.toSpanSingleton (ZMod 2) _
        (q (Finsupp.single ⟨{i₁}, (coverNerve W hW).singleton_mem i₁, Finset.card_singleton i₁⟩ 1)))
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    let c₀ := c.support.filter fun v : K.Simplex 0 ↦
      ∃ i, v.1 = {i} ∧ W i ⊆ U₀
    let c₁ := c.support.filter fun v : K.Simplex 0 ↦
      ¬ ∃ i, v.1 = {i} ∧ W i ⊆ U₀
    refine ⟨(∑ v ∈ c₀, c v, ∑ v ∈ c₁, c v), ?_⟩
    simp only [φ, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Finset.sum_smul]
    conv_rhs => rw [zmodTwoChain_eq_sum_single K c]
    change _ = q (∑ v ∈ c.support, c v • Finsupp.single v 1)
    rw [map_sum, ← Finset.sum_filter_add_sum_filter_not c.support
      (fun v : K.Simplex 0 ↦ ∃ i, v.1 = {i} ∧ W i ⊆ U₀)]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨i, hi, hiU⟩ := (Finset.mem_filter.mp hv).2
      have hv_eq : v = ⟨{i}, (coverNerve W hW).singleton_mem i, Finset.card_singleton i⟩ :=
        Subtype.ext hi
      rw [map_smul, hv_eq, h0_reach i hiU]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp v.2.2
      have hniU : ¬ (W i ⊆ U₀) := fun hsub ↦ (Finset.mem_filter.mp hv).2 ⟨i, hi, hsub⟩
      have hiU₁ : W i ⊆ U₁ := (hsplit i).resolve_left hniU
      have hv_eq : v = ⟨{i}, (coverNerve W hW).singleton_mem i, Finset.card_singleton i⟩ :=
        Subtype.ext hi
      rw [map_smul, hv_eq, h1_reach i hiU₁]
  have : FiniteDimensional (ZMod 2)
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
    Module.Finite.of_surjective φ hφ_surj
  have hle2 : Module.finrank (ZMod 2)
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) ≤ 2 := by
    calc
      Module.finrank (ZMod 2) (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0))
          ≤ Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) :=
            LinearMap.finrank_le_finrank_of_surjective hφ_surj
      _ = 2 := by rw [Module.finrank_prod, CommSemiring.finrank_self (ZMod 2)]
  let ψ : K.ZModTwoChain 0 →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun v ↦
      let i := (Finset.card_eq_one.mp v.2.2).choose
      if W i ⊆ U₀ then (1, 0) else (0, 1)
  have hψ_sing : ∀ {i : ι} (hi : ({i} : Finset ι) ∈ K),
      ψ (Finsupp.single ⟨{i}, hi, Finset.card_singleton i⟩ 1) =
        if W i ⊆ U₀ then (1, 0) else (0, 1) := fun {i} hi ↦ by
    simp only [ψ, Finsupp.linearCombination_single, one_smul]
    have hm : (Finset.card_eq_one.mp
        (⟨{i}, hi, Finset.card_singleton i⟩ : K.Simplex 0).2.2).choose = i :=
      Finset.singleton_injective (Finset.card_eq_one.mp
        (⟨{i}, hi, Finset.card_singleton i⟩ : K.Simplex 0).2.2).choose_spec.symm
    rw [hm]
  have hker : LinearMap.range (K.zmodTwoBoundary 0) ≤ LinearMap.ker ψ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single σ a =>
      rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, map_smul,
        PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def, map_sum, smul_eq_zero]
      right
      obtain ⟨i, j, hij, hσ⟩ := Finset.card_eq_two.mp σ.2.2
      have hσK : ({i, j} : Finset ι) ∈ K := hσ ▸ σ.2.1
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_coverNerve_iff] at hσK
      obtain ⟨x, hx⟩ := hσK.2
      have hxi : x ∈ W i := Set.mem_iInter₂.mp hx i (Finset.mem_insert_self i {j})
      have hxj : x ∈ W j :=
        Set.mem_iInter₂.mp hx j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hiK : ({i} : Finset ι) ∈ K := (coverNerve W hW).singleton_mem i
      have hjK : ({j} : Finset ι) ∈ K := (coverNerve W hW).singleton_mem j
      have hsame : (W i ⊆ U₀) ↔ (W j ⊆ U₀) := by
        rcases hsplit i with hi0 | hi1 <;> rcases hsplit j with hj0 | hj1
        · exact ⟨fun _ ↦ hj0, fun _ ↦ hi0⟩
        · exact absurd (hi0 hxi) (Set.disjoint_right.mp hdisj (hj1 hxj))
        · exact absurd (hj0 hxj) (Set.disjoint_right.mp hdisj (hi1 hxi))
        · exact ⟨fun h ↦ (Set.disjoint_right.mp hdisj (hi1 hxi) (h hxi)).elim,
            fun h ↦ (Set.disjoint_right.mp hdisj (hj1 hxj) (h hxj)).elim⟩
      let sa : {z // z ∈ σ.1} := ⟨i, hσ ▸ Finset.mem_insert_self i {j}⟩
      let sb : {z // z ∈ σ.1} :=
        ⟨j, hσ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      have hattach : σ.1.attach = {sa, sb} := by
        ext ⟨z, hz⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hz' : z ∈ ({i, j} : Finset ι) := hσ ▸ hz
        exact (Finset.mem_insert.mp hz').imp Subtype.ext
          (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
      have hpne : sa ≠ sb := fun h ↦ hij (congrArg Subtype.val h)
      have hEi : PreAbstractSimplicialComplex.Simplex.eraseVertex σ sa.2 =
          ⟨{j}, hjK, Finset.card_singleton j⟩ := by
        apply Subtype.ext; ext z
        simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, Finset.mem_erase,
          hσ, Finset.mem_insert, Finset.mem_singleton, sa]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · exact absurd rfl hz
          · rfl
        · rintro rfl
          exact ⟨hij.symm, Or.inr rfl⟩
      have hEj : PreAbstractSimplicialComplex.Simplex.eraseVertex σ sb.2 =
          ⟨{i}, hiK, Finset.card_singleton i⟩ := by
        apply Subtype.ext; ext z
        simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, Finset.mem_erase,
          hσ, Finset.mem_insert, Finset.mem_singleton, sb]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · rfl
          · exact absurd rfl hz
        · rintro rfl
          exact ⟨hij, Or.inl rfl⟩
      rw [hattach, Finset.sum_pair hpne]
      change ψ (Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex σ sa.2) 1) +
        ψ (Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex σ sb.2) 1) = 0
      rw [hEi, hEj, hψ_sing hjK, hψ_sing hiK]
      simp only [hsame]
      by_cases hj0 : W j ⊆ U₀
      · simp only [hj0, ↓reduceIte]; decide
      · simp only [hj0, ↓reduceIte]; decide
  let ψbar := Submodule.liftQ (LinearMap.range (K.zmodTwoBoundary 0)) ψ hker
  have hi₁n0 : ¬ (W i₁ ⊆ U₀) := fun hsub ↦
    Set.disjoint_left.mp hdisj (hsub hi₁) hx₁
  have hψ_surj : Function.Surjective ψbar := fun ⟨a, b⟩ ↦ by
    let c : K.ZModTwoChain 0 :=
      a • Finsupp.single ⟨{i₀}, (coverNerve W hW).singleton_mem i₀, Finset.card_singleton i₀⟩ 1 +
      b • Finsupp.single ⟨{i₁}, (coverNerve W hW).singleton_mem i₁, Finset.card_singleton i₁⟩ 1
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    simp only [ψbar, Submodule.liftQ_apply, c, map_add, map_smul,
      hψ_sing ((coverNerve W hW).singleton_mem i₀),
      hψ_sing ((coverNerve W hW).singleton_mem i₁), hi₀U, hi₁n0, ↓reduceIte]
    ext <;> simp
  have hge2 : 2 ≤ Module.finrank (ZMod 2)
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) := by
    calc
      2 = Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := by
            rw [Module.finrank_prod, CommSemiring.finrank_self (ZMod 2)]
      _ ≤ Module.finrank (ZMod 2) (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
            LinearMap.finrank_le_finrank_of_surjective hψ_surj
  omega

end HomologicalViolationCriteria

end Papers.arxiv_1903_02755
