module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00513.SubgroupTotient

import Mathlib.GroupTheory.Perm.Fin

/-!
# Inverses $i^{-1}$ and $\varphi^{-1}$, Brown's Function $\varphi_{-1}$, and Join Liaison

This module formalizes the convolution inverses $i^{-1}(H, L) = [L : H]\mu_G(H, L)$ and
$\varphi^{-1}(H, L) = (\zeta * i^{-1})(H, L) = \sum_{H \le K \le L} [L : K]\mu_G(K, L)$, their
isomorphism and subgroup-restriction invariance, Brown's class function
$\varphi_{-1}(g) = \varphi^{-1}(\langle g \rangle, G)$ with $\sum_{g \in G} \varphi_{-1}(g) = 0$
for $|G| > 1$, the join-complement decomposition of $\varphi^{-1}(K, G)$, and the $F = 1$ liaison
formula from Matthé van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın*
(`arXiv:1907.00513v10`, `main.tex`, Section 6 lines 479–500 and
518–553).

## Main declarations

* **Inverses $i^{-1}$ and $\varphi^{-1}$, isomorphism invariance, and subgroup restriction**:
  - `Papers.arxiv_1907_00513.subgroupIndexInvElem`,
    `Papers.arxiv_1907_00513.subgroupIndexElem_mul_subgroupIndexInvElem`,
    `Papers.arxiv_1907_00513.subgroupIndexInvElem_mul_subgroupIndexElem`: two-sided inverse
    $i^{-1}(H, L) = [L : H]\mu_G(H, L)$.
  - `Papers.arxiv_1907_00513.subgroupTotientInvElem`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_mul_subgroupTotientInvElem`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_mul_subgroupTotientElem`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_apply`: two-sided inverse
    $\varphi^{-1} = \zeta * i^{-1}$ and formula $\sum_{H \le K \le L} [L : K]\mu_G(K, L)$.
  - `Papers.arxiv_1907_00513.subgroupIndexElem_map_mulEquiv`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_map_mulEquiv`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_map_mulEquiv`,
    `Papers.arxiv_1907_00513.subgroupIndexElem_map_subtype`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_map_subtype`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_map_subtype`,
    `Papers.arxiv_1907_00513.subgroupIndexElem_subgroupOf`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_subgroupOf`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_subgroupOf`: isomorphism and subgroup
    restriction invariance.
* **Brown's class function $\varphi_{-1}$ and join-complement decomposition**:
  - `Papers.arxiv_1907_00513.brownPhiInv`,
    `Papers.arxiv_1907_00513.brownPhiInv_eq_sum_filter_mem`,
    `Papers.arxiv_1907_00513.brownPhiInv_conj`,
    `Papers.arxiv_1907_00513.finsum_brownPhiInv_eq_zero_of_one_lt_card`,
    `Papers.arxiv_1907_00513.finsum_brownPhiInv_eq_zero`,
    `Papers.arxiv_1907_00513.sum_univ_brownPhiInv_eq_zero`: Brown's class function
    $\varphi_{-1}(g) = \varphi^{-1}(\langle g \rangle, G)$ and vanishing sum for $|G| > 1$.
  - `Papers.arxiv_1907_00513.sum_Icc_subgroupTotientInvElem_mul_relIndex`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_eq_sum_filter_sup_eq`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top`,
    `Papers.arxiv_1907_00513.subgroupTotientInvElem_top_eq_finsum`,
    `Papers.arxiv_1907_00513.sum_Icc_subgroupMu_mul_index_eq_sum_filter_sup_eq_top`: join
    decomposition (Proposition 6.3), $F = 1$ liaison, and
    `Papers.arxiv_1907_00513.perm_fin_three_nonvacuity` on $S_3$.

## Source correspondence

All references are to `main.tex`, Section 6:
* **Equation (9) (lines 479–485) and Equation (10) (lines 487–491)**:
  `Papers.arxiv_1907_00513.subgroupIndexInvElem`,
  `Papers.arxiv_1907_00513.subgroupIndexElem_mul_subgroupIndexInvElem`,
  `Papers.arxiv_1907_00513.subgroupIndexInvElem_mul_subgroupIndexElem`,
  `Papers.arxiv_1907_00513.subgroupTotientInvElem`,
  `Papers.arxiv_1907_00513.subgroupTotientElem_mul_subgroupTotientInvElem`,
  `Papers.arxiv_1907_00513.subgroupTotientInvElem_mul_subgroupTotientElem`,
  `Papers.arxiv_1907_00513.subgroupTotientInvElem_apply`.
* **Class function $\varphi_{-1}$ and Equation (11) (lines 496–500)**:
  `Papers.arxiv_1907_00513.brownPhiInv`,
  `Papers.arxiv_1907_00513.brownPhiInv_eq_sum_filter_mem`,
  `Papers.arxiv_1907_00513.brownPhiInv_conj`,
  `Papers.arxiv_1907_00513.finsum_brownPhiInv_eq_zero_of_one_lt_card`,
  `Papers.arxiv_1907_00513.finsum_brownPhiInv_eq_zero`,
  `Papers.arxiv_1907_00513.sum_univ_brownPhiInv_eq_zero`.
* **Equation (12) (line 529), Proposition 6.3 (lines 518–545), subgroup restriction invariance
  (line 543), and $F = 1$ liaison (lines 547–552)**:
  `Papers.arxiv_1907_00513.sum_Icc_subgroupTotientInvElem_mul_relIndex`,
  `Papers.arxiv_1907_00513.subgroupIndexElem_map_subtype`,
  `Papers.arxiv_1907_00513.subgroupTotientElem_map_subtype`,
  `Papers.arxiv_1907_00513.subgroupTotientInvElem_map_subtype`,
  `Papers.arxiv_1907_00513.subgroupTotientInvElem_eq_sum_filter_sup_eq`,
  `Papers.arxiv_1907_00513.subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top`,
  `Papers.arxiv_1907_00513.sum_Icc_subgroupMu_mul_index_eq_sum_filter_sup_eq_top`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise SubgroupOrder

/-! ### 1. Inverses `i⁻¹` and `φ⁻¹`, isomorphism invariance, and subgroup restriction -/

section InversesAndRestriction

/-- The convolution inverse `i⁻¹ ∈ W(G)` of `subgroupIndexElem G`, with entry
`i(H, L) * μ_G(H, L) = [L : H] * μ_G(H, L)`. -/
noncomputable def subgroupIndexInvElem (G : Type*) [Group G] [Finite G] :
    IncidenceAlgebra ℤ (Subgroup G) where
  toFun H L := (H.relIndex L : ℤ) * subgroupMu G H L
  eq_zero_of_not_le' H L hnot := by rw [subgroupMu_of_not_le hnot, mul_zero]

/-- Definitional unfolding of `subgroupIndexInvElem`. -/
theorem subgroupIndexInvElem_def (G : Type*) [Group G] [Finite G] :
    ⇑(subgroupIndexInvElem G) =
      fun H L : Subgroup G ↦ (H.relIndex L : ℤ) * subgroupMu G H L := by rfl

/-- Pointwise evaluation of `subgroupIndexInvElem`. -/
@[simp, grind =]
theorem subgroupIndexInvElem_apply {G : Type*} [Group G] [Finite G] (H L : Subgroup G) :
    subgroupIndexInvElem G H L = (H.relIndex L : ℤ) * subgroupMu G H L := by rfl

/-- Pointwise formula `i⁻¹(H, L) = i(H, L) * μ_G(H, L)` for `subgroupIndexInvElem`. -/
theorem subgroupIndexInvElem_eq_subgroupIndexElem_mul_subgroupMu {G : Type*} [Group G] [Finite G]
    (H L : Subgroup G) :
    subgroupIndexInvElem G H L = subgroupIndexElem G H L * subgroupMu G H L := by
  by_cases hHL : H ≤ L
  · rw [subgroupIndexInvElem_apply, subgroupIndexElem_of_le hHL]
  · rw [subgroupIndexInvElem_apply, subgroupIndexElem_of_not_le hHL, subgroupMu_of_not_le hHL,
      mul_zero, zero_mul]

/-- Right inverse identity `i * i⁻¹ = 1` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupIndexElem_mul_subgroupIndexInvElem (G : Type*) [Group G] [Finite G] :
    subgroupIndexElem G * subgroupIndexInvElem G = 1 := by
  refine IncidenceAlgebra.ext fun H L _ ↦ ?_
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  have hsum : ∑ K ∈ Finset.Icc H L, subgroupIndexElem G H K * subgroupIndexInvElem G K L =
      (H.relIndex L : ℤ) * ∑ K ∈ Finset.Icc H L, subgroupMu G K L := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    obtain ⟨hHK, hKL⟩ := Finset.mem_Icc.mp hK
    rw [subgroupIndexElem_of_le hHK, subgroupIndexInvElem_apply, ← mul_assoc, ← Nat.cast_mul,
      Subgroup.relIndex_mul_relIndex H K L hHK hKL]
  rw [hsum, sum_Icc_subgroupMu_left]
  split_ifs with hEq
  · subst hEq
    simp
  · simp

/-- Left inverse identity `i⁻¹ * i = 1` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupIndexInvElem_mul_subgroupIndexElem (G : Type*) [Group G] [Finite G] :
    subgroupIndexInvElem G * subgroupIndexElem G = 1 := by
  refine IncidenceAlgebra.ext fun H L _ ↦ ?_
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  have hsum : ∑ K ∈ Finset.Icc H L, subgroupIndexInvElem G H K * subgroupIndexElem G K L =
      (H.relIndex L : ℤ) * ∑ K ∈ Finset.Icc H L, subgroupMu G H K := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    obtain ⟨hHK, hKL⟩ := Finset.mem_Icc.mp hK
    rw [subgroupIndexInvElem_apply, subgroupIndexElem_of_le hKL,
      mul_right_comm (H.relIndex K : ℤ) (subgroupMu G H K) (K.relIndex L : ℤ),
      ← Nat.cast_mul, Subgroup.relIndex_mul_relIndex H K L hHK hKL]
  rw [hsum, sum_Icc_subgroupMu_right]
  split_ifs with hEq
  · subst hEq
    simp
  · simp

/-- The convolution inverse `φ⁻¹ = ζ * i⁻¹` of `subgroupTotientElem G` in
`IncidenceAlgebra ℤ (Subgroup G)`. -/
noncomputable def subgroupTotientInvElem (G : Type*) [Group G] [Finite G] :
    IncidenceAlgebra ℤ (Subgroup G) :=
  subgroupZetaElem G * subgroupIndexInvElem G

/-- Definitional unfolding of `subgroupTotientInvElem`. -/
theorem subgroupTotientInvElem_def (G : Type*) [Group G] [Finite G] :
    subgroupTotientInvElem G = subgroupZetaElem G * subgroupIndexInvElem G := by rfl

/-- Right inverse identity `φ * φ⁻¹ = 1` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupTotientElem_mul_subgroupTotientInvElem (G : Type*) [Group G] [Finite G] :
    subgroupTotientElem G * subgroupTotientInvElem G = 1 := by
  rw [subgroupTotientElem_def, subgroupTotientInvElem_def, mul_assoc,
    ← mul_assoc (subgroupMuElem G), subgroupMuElem_mul_subgroupZetaElem, one_mul,
    subgroupIndexElem_mul_subgroupIndexInvElem]

/-- Left inverse identity `φ⁻¹ * φ = 1` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupTotientInvElem_mul_subgroupTotientElem (G : Type*) [Group G] [Finite G] :
    subgroupTotientInvElem G * subgroupTotientElem G = 1 := by
  rw [subgroupTotientInvElem_def, subgroupTotientElem_def, mul_assoc,
    ← mul_assoc (subgroupIndexInvElem G), subgroupIndexInvElem_mul_subgroupIndexElem, one_mul,
    subgroupZetaElem_mul_subgroupMuElem]

/-- Interval-sum evaluation `φ⁻¹(H, L) = ∑_{H ≤ K ≤ L} [L : K] * μ_G(K, L)`. -/
@[simp, grind =]
theorem subgroupTotientInvElem_apply {G : Type*} [Group G] [Finite G] (H L : Subgroup G) :
    subgroupTotientInvElem G H L =
      ∑ K ∈ Finset.Icc H L, (K.relIndex L : ℤ) * subgroupMu G K L := by
  rw [subgroupTotientInvElem_def, IncidenceAlgebra.mul_apply]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [subgroupZetaElem_of_le (Finset.mem_Icc.mp hK).1, one_mul, subgroupIndexInvElem_apply]

/-- Diagonal value `φ⁻¹(H, H) = 1` of `subgroupTotientInvElem`. -/
theorem subgroupTotientInvElem_self {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    subgroupTotientInvElem G H H = 1 := by
  simp

private lemma sum_Icc_orderIso {α β M : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [AddCommMonoid M]
    (σ : α ≃o β) (a b : α) (f : β → M) :
    ∑ y ∈ Finset.Icc (σ a) (σ b), f y = ∑ x ∈ Finset.Icc a b, f (σ x) := by
  refine Finset.sum_bij (fun y _ ↦ σ.symm y) ?_ (fun _ _ _ _ h ↦ σ.symm.injective h) ?_
    (fun y _ ↦ by simp)
  · intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
    exact Finset.mem_Icc.mpr ⟨(σ.le_symm_apply).mpr h1, (σ.symm_apply_le).mpr h2⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
    exact ⟨σ x, Finset.mem_Icc.mpr ⟨σ.monotone h1, σ.monotone h2⟩, σ.symm_apply_apply x⟩

private lemma sum_Icc_map_subtype {G M : Type*} [Group G] [Finite G] [AddCommMonoid M]
    (L : Subgroup G) (H K : Subgroup L) (f : Subgroup G → M) :
    ∑ N ∈ Finset.Icc (H.map L.subtype) (K.map L.subtype), f N =
      ∑ P ∈ Finset.Icc H K, f (P.map L.subtype) := by
  let σ := Subgroup.MapSubtype.orderIso L
  have hmap : (Finset.Icc (σ H) (σ K)).map (Function.Embedding.subtype (· ≤ L)) =
      Finset.Icc (H.map L.subtype) (K.map L.subtype) :=
    Finset.map_subtype_embedding_Icc (· ≤ L) (σ H) (σ K) fun _ _ _ _ h2 _ hb ↦ h2.trans hb
  rw [← hmap, Finset.sum_map, sum_Icc_orderIso σ H K]
  rfl

/-- Group isomorphisms preserve `subgroupIndexElem`. -/
theorem subgroupIndexElem_map_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H K : Subgroup G) :
    subgroupIndexElem G' (H.map e.toMonoidHom) (K.map e.toMonoidHom) =
      subgroupIndexElem G H K := by
  have hinj : Function.Injective e.toMonoidHom := e.injective
  simp only [subgroupIndexElem_apply, Subgroup.map_le_map_iff_of_injective hinj,
    Subgroup.relIndex_map_map_of_injective H K hinj]

/-- Subgroup restriction invariance of `subgroupIndexElem` along `L.subtype : L →* G`. -/
theorem subgroupIndexElem_map_subtype {G : Type*} [Group G] (L : Subgroup G)
    (H K : Subgroup L) :
    subgroupIndexElem L H K = subgroupIndexElem G (H.map L.subtype) (K.map L.subtype) := by
  simp only [subgroupIndexElem_apply, Subgroup.map_subtype_le_map_subtype,
    Subgroup.relIndex_map_map_of_injective H K L.subtype_injective]

/-- Group isomorphisms preserve `subgroupTotientElem`. -/
theorem subgroupTotientElem_map_mulEquiv {G G' : Type*} [Group G] [Finite G]
    [Group G'] [Finite G'] (e : G ≃* G') (H K : Subgroup G) :
    subgroupTotientElem G' (H.map e.toMonoidHom) (K.map e.toMonoidHom) =
      subgroupTotientElem G H K := by
  have hinj : Function.Injective e.toMonoidHom := e.injective
  rw [subgroupTotientElem_apply, subgroupTotientElem_apply]
  change ∑ M ∈ Finset.Icc (e.mapSubgroup H) (e.mapSubgroup K), _ = _
  rw [sum_Icc_orderIso e.mapSubgroup H K]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  change ((H.map e.toMonoidHom).relIndex (M.map e.toMonoidHom) : ℤ) *
      subgroupMu G' (M.map e.toMonoidHom) (K.map e.toMonoidHom) = _
  rw [Subgroup.relIndex_map_map_of_injective H M hinj, subgroupMu_map_mulEquiv e M K]

/-- Subgroup restriction invariance of `subgroupTotientElem` along `L.subtype : L →* G`. -/
theorem subgroupTotientElem_map_subtype {G : Type*} [Group G] [Finite G] (L : Subgroup G)
    (H K : Subgroup L) :
    subgroupTotientElem L H K = subgroupTotientElem G (H.map L.subtype) (K.map L.subtype) := by
  rw [subgroupTotientElem_apply, subgroupTotientElem_apply, sum_Icc_map_subtype L H K]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Subgroup.relIndex_map_map_of_injective H M L.subtype_injective,
    subgroupMu_map_subtype L M K]

/-- Group isomorphisms preserve `subgroupTotientInvElem`. -/
theorem subgroupTotientInvElem_map_mulEquiv {G G' : Type*} [Group G] [Finite G]
    [Group G'] [Finite G'] (e : G ≃* G') (H K : Subgroup G) :
    subgroupTotientInvElem G' (H.map e.toMonoidHom) (K.map e.toMonoidHom) =
      subgroupTotientInvElem G H K := by
  have hinj : Function.Injective e.toMonoidHom := e.injective
  rw [subgroupTotientInvElem_apply, subgroupTotientInvElem_apply]
  change ∑ M ∈ Finset.Icc (e.mapSubgroup H) (e.mapSubgroup K), _ = _
  rw [sum_Icc_orderIso e.mapSubgroup H K]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  change ((M.map e.toMonoidHom).relIndex (K.map e.toMonoidHom) : ℤ) *
      subgroupMu G' (M.map e.toMonoidHom) (K.map e.toMonoidHom) = _
  rw [Subgroup.relIndex_map_map_of_injective M K hinj, subgroupMu_map_mulEquiv e M K]

/-- Subgroup restriction invariance of `subgroupTotientInvElem` along `L.subtype : L →* G`. -/
theorem subgroupTotientInvElem_map_subtype {G : Type*} [Group G] [Finite G] (L : Subgroup G)
    (H K : Subgroup L) :
    subgroupTotientInvElem L H K =
      subgroupTotientInvElem G (H.map L.subtype) (K.map L.subtype) := by
  rw [subgroupTotientInvElem_apply, subgroupTotientInvElem_apply, sum_Icc_map_subtype L H K]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Subgroup.relIndex_map_map_of_injective M K L.subtype_injective,
    subgroupMu_map_subtype L M K]

/-- Pullback form of subgroup restriction invariance for `subgroupIndexElem`. -/
theorem subgroupIndexElem_subgroupOf {G : Type*} [Group G] {L H K : Subgroup G}
    (hHL : H ≤ L) (hKL : K ≤ L) :
    subgroupIndexElem L (H.subgroupOf L) (K.subgroupOf L) = subgroupIndexElem G H K := by
  rw [subgroupIndexElem_map_subtype, Subgroup.map_subgroupOf_eq_of_le hHL,
    Subgroup.map_subgroupOf_eq_of_le hKL]

/-- Pullback form of subgroup restriction invariance for `subgroupTotientElem`. -/
theorem subgroupTotientElem_subgroupOf {G : Type*} [Group G] [Finite G] {L H K : Subgroup G}
    (hHL : H ≤ L) (hKL : K ≤ L) :
    subgroupTotientElem L (H.subgroupOf L) (K.subgroupOf L) = subgroupTotientElem G H K := by
  rw [subgroupTotientElem_map_subtype, Subgroup.map_subgroupOf_eq_of_le hHL,
    Subgroup.map_subgroupOf_eq_of_le hKL]

/-- Pullback form of subgroup restriction invariance for `subgroupTotientInvElem`. -/
theorem subgroupTotientInvElem_subgroupOf {G : Type*} [Group G] [Finite G] {L H K : Subgroup G}
    (hHL : H ≤ L) (hKL : K ≤ L) :
    subgroupTotientInvElem L (H.subgroupOf L) (K.subgroupOf L) =
      subgroupTotientInvElem G H K := by
  rw [subgroupTotientInvElem_map_subtype, Subgroup.map_subgroupOf_eq_of_le hHL,
    Subgroup.map_subgroupOf_eq_of_le hKL]

end InversesAndRestriction

/-! ### 2. Brown's class function `φ_{-1}` and join-complement decomposition of `φ⁻¹` -/

section BrownPhiInvAndJoinDecomposition

/-- Brown's integer-valued class function `φ_{-1}(g) := φ⁻¹(⟨g⟩, G)` on a finite group `G`. -/
noncomputable def brownPhiInv (G : Type*) [Group G] [Finite G] (g : G) : ℤ :=
  subgroupTotientInvElem G (Subgroup.zpowers g) ⊤

/-- Definitional unfolding of `brownPhiInv`. -/
theorem brownPhiInv_def (G : Type*) [Group G] [Finite G] (g : G) :
    brownPhiInv G g = subgroupTotientInvElem G (Subgroup.zpowers g) ⊤ := by rfl

/-- At `1 : G`, `brownPhiInv G 1 = φ⁻¹(⊥, ⊤)`. -/
@[simp]
theorem brownPhiInv_one (G : Type*) [Group G] [Finite G] :
    brownPhiInv G 1 = subgroupTotientInvElem G ⊥ ⊤ := by
  rw [brownPhiInv_def, Subgroup.zpowers_one_eq_bot]

/-- Explicit subgroup-sum formula `φ_{-1}(g) = ∑_{H ≤ G, g ∈ H} [G : H] * μ_G(H, G)`. -/
theorem brownPhiInv_eq_sum_filter_mem {G : Type*} [Group G] [Finite G] (g : G) :
    brownPhiInv G g =
      ∑ H ∈ (subgroupFinset G).filter (fun H ↦ g ∈ H), (H.index : ℤ) * subgroupMu G H ⊤ := by
  rw [brownPhiInv_def, subgroupTotientInvElem_apply]
  have hset : Finset.Icc (Subgroup.zpowers g) ⊤ = (subgroupFinset G).filter (fun H ↦ g ∈ H) := by
    ext H
    simp [subgroupFinset_def, Subgroup.zpowers_le]
  rw [hset]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Subgroup.relIndex_top_right]

/-- Group isomorphisms preserve `brownPhiInv`. -/
theorem brownPhiInv_map_mulEquiv {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') (g : G) :
    brownPhiInv G' (e g) = brownPhiInv G g := by
  have hsurj : Function.Surjective e.toMonoidHom := e.surjective
  rw [brownPhiInv_def, brownPhiInv_def, ← subgroupTotientInvElem_map_mulEquiv e,
    e.toMonoidHom.map_zpowers g, MulEquiv.coe_toMonoidHom, Subgroup.map_top_of_surjective _ hsurj]

/-- Conjugation invariance `φ_{-1}(h * g * h⁻¹) = φ_{-1}(g)` making `brownPhiInv G` a class
function on `G`. -/
@[simp]
theorem brownPhiInv_conj {G : Type*} [Group G] [Finite G] (h g : G) :
    brownPhiInv G (h * g * h⁻¹) = brownPhiInv G g :=
  brownPhiInv_map_mulEquiv (MulAut.conj h) g

/-- Conjugate elements of `G` have equal `brownPhiInv` values. -/
theorem brownPhiInv_of_isConj {G : Type*} [Group G] [Finite G] {g₁ g₂ : G}
    (h : IsConj g₁ g₂) :
    brownPhiInv G g₁ = brownPhiInv G g₂ := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h.symm
  exact brownPhiInv_conj u g₂

/-- Full sum evaluation `∑ᶠ g : G, φ_{-1}(g) = δ(⊥, ⊤)` on any finite group `G`. -/
theorem finsum_brownPhiInv (G : Type*) [Group G] [Finite G] :
    (∑ᶠ g : G, brownPhiInv G g) = if (⊥ : Subgroup G) = ⊤ then 1 else 0 := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [finsum_eq_sum_of_fintype]
  have hpart : ∑ g : G, brownPhiInv G g =
      ∑ H ∈ subgroupFinset G, ∑ g ∈ Finset.univ.filter (fun g : G ↦ Subgroup.zpowers g = H),
        brownPhiInv G g :=
    (Finset.sum_fiberwise_of_maps_to (fun g _ ↦ mem_subgroupFinset (Subgroup.zpowers g)) _).symm
  rw [hpart]
  have hfib : ∑ H ∈ subgroupFinset G,
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ Subgroup.zpowers g = H), brownPhiInv G g =
      (subgroupTotientElem G * subgroupTotientInvElem G) ⊥ ⊤ := by
    rw [IncidenceAlgebra.mul_apply, ← subgroupFinset_def]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hconst : ∑ g ∈ Finset.univ.filter (fun g : G ↦ Subgroup.zpowers g = H),
        brownPhiInv G g =
        ((Finset.univ.filter (fun g : G ↦ Subgroup.zpowers g = H)).card : ℤ) *
          subgroupTotientInvElem G H ⊤ := by
      rw [Finset.sum_congr rfl fun g hg ↦ by rw [brownPhiInv_def, (Finset.mem_filter.mp hg).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← subgroupEulerPhi_def, subgroupEulerPhi_eq_card_zpowers]
    congr 2
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfib, subgroupTotientElem_mul_subgroupTotientInvElem, IncidenceAlgebra.one_apply]

/-- For every finite group `G` with `1 < Nat.card G`, `∑ᶠ g : G, brownPhiInv G g = 0`. -/
theorem finsum_brownPhiInv_eq_zero_of_one_lt_card {G : Type*} [Group G] [Finite G]
    (hG : 1 < Nat.card G) :
    (∑ᶠ g : G, brownPhiInv G g) = 0 := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hG
  rw [finsum_brownPhiInv, ite_eq_right bot_ne_top]

/-- For every nontrivial finite group `G`, `∑ᶠ g : G, brownPhiInv G g = 0`. -/
theorem finsum_brownPhiInv_eq_zero {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    (∑ᶠ g : G, brownPhiInv G g) = 0 := by
  rw [finsum_brownPhiInv, ite_eq_right bot_ne_top]

/-- Finite-type sum form of `finsum_brownPhiInv_eq_zero_of_one_lt_card`: for `[Fintype G]` with
`1 < Fintype.card G`, `∑ g : G, brownPhiInv G g = 0`. -/
theorem sum_univ_brownPhiInv_eq_zero {G : Type*} [Group G] [Fintype G]
    (hG : 1 < Fintype.card G) :
    ∑ g : G, brownPhiInv G g = 0 := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_brownPhiInv_eq_zero_of_one_lt_card (by rwa [Nat.card_eq_fintype_card])

/-- Convolution identity `(φ⁻¹ * i)(F, K) = ∑_{F ≤ H ≤ K} φ⁻¹(F, H) * [K : H] = 1` for `F ≤ K`. -/
theorem sum_Icc_subgroupTotientInvElem_mul_relIndex {G : Type*} [Group G] [Finite G]
    {F K : Subgroup G} (hFK : F ≤ K) :
    ∑ H ∈ Finset.Icc F K, subgroupTotientInvElem G F H * (H.relIndex K : ℤ) = 1 := by
  have hmul : subgroupTotientInvElem G * subgroupIndexElem G = subgroupZetaElem G := by
    rw [subgroupTotientInvElem_def, mul_assoc, subgroupIndexInvElem_mul_subgroupIndexElem, mul_one]
  have h := congr_fun (DFunLike.congr_fun hmul F) K
  rw [IncidenceAlgebra.mul_apply, subgroupZetaElem_of_le hFK] at h
  rw [← h]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [subgroupIndexElem_of_le (Finset.mem_Icc.mp hH).2]

/-- General interval join-complement formula for `φ⁻¹`: for `F ≤ K ≤ L` in `Subgroup G`,
`φ⁻¹(K, L) = ∑_{F ≤ H ≤ L, H ⊔ K = L} φ⁻¹(F, H) * [L : H]`. -/
theorem subgroupTotientInvElem_eq_sum_filter_sup_eq {G : Type*} [Group G] [Finite G]
    {F K L : Subgroup G} (hFK : F ≤ K) (hKL : K ≤ L) :
    subgroupTotientInvElem G K L =
      ∑ H ∈ (Finset.Icc F L).filter (fun H ↦ H ⊔ K = L),
        subgroupTotientInvElem G F H * (H.relIndex L : ℤ) := by
  induction hn : (Finset.Icc K L).card using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases hKL.eq_or_lt with rfl | hlt
    · have hfilt : (Finset.Icc F K).filter (fun H ↦ H ⊔ K = K) = Finset.Icc F K :=
        Finset.filter_true_of_mem fun H hH ↦ sup_eq_right.mpr (Finset.mem_Icc.mp hH).2
      rw [subgroupTotientInvElem_self, hfilt, sum_Icc_subgroupTotientInvElem_mul_relIndex hFK]
    · have h1 : ∑ H ∈ Finset.Icc F L, subgroupTotientInvElem G F H * (H.relIndex L : ℤ) = 1 :=
        sum_Icc_subgroupTotientInvElem_mul_relIndex (hFK.trans hKL)
      have hpart : ∑ H ∈ Finset.Icc F L, subgroupTotientInvElem G F H * (H.relIndex L : ℤ) =
          ∑ M ∈ Finset.Icc K L,
            ∑ H ∈ (Finset.Icc F L).filter (fun H ↦ H ⊔ K = M),
              subgroupTotientInvElem G F H * (H.relIndex L : ℤ) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun H hH ↦ Finset.mem_Icc.mpr ⟨le_sup_right, sup_le (Finset.mem_Icc.mp hH).2 hKL⟩)
          _).symm
      rw [h1, Finset.Icc_eq_cons_Ico hKL, Finset.sum_cons] at hpart
      have hIco : ∑ M ∈ Finset.Ico K L,
          ∑ H ∈ (Finset.Icc F L).filter (fun H ↦ H ⊔ K = M),
            subgroupTotientInvElem G F H * (H.relIndex L : ℤ) =
          ∑ M ∈ Finset.Ico K L, subgroupTotientInvElem G K M * (M.relIndex L : ℤ) := by
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        obtain ⟨hKM, hML⟩ := Finset.mem_Ico.mp hM
        have hfset : (Finset.Icc F L).filter (fun H ↦ H ⊔ K = M) =
            (Finset.Icc F M).filter (fun H ↦ H ⊔ K = M) := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨hFH, _⟩, hsup⟩ ↦ ⟨⟨hFH, hsup ▸ le_sup_left⟩, hsup⟩,
            fun ⟨⟨hFH, hHM⟩, hsup⟩ ↦ ⟨⟨hFH, hHM.trans hML.le⟩, hsup⟩⟩
        rw [hfset]
        have hfact : ∑ H ∈ (Finset.Icc F M).filter (fun H ↦ H ⊔ K = M),
            subgroupTotientInvElem G F H * (H.relIndex L : ℤ) =
            (∑ H ∈ (Finset.Icc F M).filter (fun H ↦ H ⊔ K = M),
              subgroupTotientInvElem G F H * (H.relIndex M : ℤ)) * (M.relIndex L : ℤ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hHM : H ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hH).1).2
          rw [mul_assoc, ← Nat.cast_mul, Subgroup.relIndex_mul_relIndex H M L hHM hML.le]
        have hcard_lt : (Finset.Icc K M).card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.Icc_ssubset_Icc_right hKL le_rfl hML)
        rw [hfact, ← ih _ hcard_lt hKM rfl]
      have h2 : ∑ M ∈ Finset.Icc K L, subgroupTotientInvElem G K M * (M.relIndex L : ℤ) = 1 :=
        sum_Icc_subgroupTotientInvElem_mul_relIndex hKL
      rw [Finset.Icc_eq_cons_Ico hKL, Finset.sum_cons, Subgroup.relIndex_self, Nat.cast_one,
        mul_one] at h2
      rw [hIco] at hpart
      linarith

/-- Join-complement formula for `φ⁻¹(K, G)`: for any `F ≤ K` in a finite group `G`,
`φ⁻¹(K, ⊤) = ∑_{F ≤ H ≤ ⊤, H ⊔ K = ⊤} φ⁻¹(F, H) * [G : H]`. -/
theorem subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top {G : Type*} [Group G] [Finite G]
    {F K : Subgroup G} (hFK : F ≤ K) :
    subgroupTotientInvElem G K ⊤ =
      ∑ H ∈ (Finset.Icc F (⊤ : Subgroup G)).filter (fun H ↦ H ⊔ K = ⊤),
        subgroupTotientInvElem G F H * (H.index : ℤ) := by
  rw [subgroupTotientInvElem_eq_sum_filter_sup_eq hFK (le_top : K ≤ ⊤)]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Subgroup.relIndex_top_right]

/-- Finset-free `finsum` formulation of `subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top`. -/
theorem subgroupTotientInvElem_top_eq_finsum {G : Type*} [Group G] [Finite G]
    {F K : Subgroup G} (hFK : F ≤ K) :
    subgroupTotientInvElem G K ⊤ =
      ∑ᶠ H : {H : Subgroup G // F ≤ H ∧ H ⊔ K = ⊤},
        subgroupTotientInvElem G F H.1 * (H.1.index : ℤ) := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top hFK, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij
    (fun H hH ↦ ⟨H, (Finset.mem_Icc.mp (Finset.mem_filter.mp hH).1).1,
      (Finset.mem_filter.mp hH).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun H _ ↦ ⟨H.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨H.2.1, le_top⟩, H.2.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Liaison between overgroups of `K` and join-complements of `K` obtained at `F = ⊥`:
`∑_{K ≤ H ≤ G} μ_G(H, G) * [G : H] = ∑_{H ≤ G, H ⊔ K = G} φ⁻¹(⊥, H) * [G : H]`. -/
theorem sum_Icc_subgroupMu_mul_index_eq_sum_filter_sup_eq_top {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) :
    ∑ H ∈ Finset.Icc K ⊤, subgroupMu G H ⊤ * (H.index : ℤ) =
      ∑ H ∈ (subgroupFinset G).filter (fun H ↦ H ⊔ K = ⊤),
        subgroupTotientInvElem G ⊥ H * (H.index : ℤ) := by
  have hlhs : ∑ H ∈ Finset.Icc K ⊤, subgroupMu G H ⊤ * (H.index : ℤ) =
      subgroupTotientInvElem G K ⊤ := by
    rw [subgroupTotientInvElem_apply]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [Subgroup.relIndex_top_right, mul_comm]
  rw [hlhs, subgroupTotientInvElem_top_eq_sum_filter_sup_eq_top (bot_le : ⊥ ≤ K),
    subgroupFinset_def]

end BrownPhiInvAndJoinDecomposition

/-! ### 3. Non-abelian `S₃` intended-domain non-vacuity check -/

section NonVacuity

/-- Concrete non-vacuity check on the non-abelian finite symmetric group `Equiv.Perm (Fin 3)`
(`S₃` of order `6`), verifying non-cyclicity (`φ(S₃) = 0`), positive `2`-generator totient power,
non-commutativity, and vanishing of `∑ g, φ_{-1}(g)`. -/
theorem perm_fin_three_nonvacuity :
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      ¬ IsCyclic (⊤ : Subgroup (Equiv.Perm (Fin 3))) ∧
      subgroupEulerPhi (Equiv.Perm (Fin 3)) ⊤ = 0 ∧
      0 < ((subgroupTotientElem (Equiv.Perm (Fin 3))) ^ 2) ⊥ ⊤ ∧
      ∑ g : Equiv.Perm (Fin 3), brownPhiInv (Equiv.Perm (Fin 3)) g = 0 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hncyc : ¬ IsCyclic (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
    intro hcyc
    have hcycG : IsCyclic (Equiv.Perm (Fin 3)) :=
      isCyclic_of_surjective Subgroup.topEquiv.toMonoidHom Subgroup.topEquiv.surjective
    obtain ⟨g, hg⟩ := hcycG.exists_generator
    obtain ⟨m, hm⟩ := hg (Equiv.swap 0 1)
    obtain ⟨n, hn⟩ := hg (Equiv.swap 1 2)
    have hne : (Equiv.swap (0 : Fin 3) 1) * (Equiv.swap 1 2) ≠
        (Equiv.swap 1 2) * (Equiv.swap 0 1) := by decide
    rw [← hm, ← hn] at hne
    exact hne (Commute.zpow_zpow_self g m n)
  have hgen2 : 0 < ((subgroupTotientElem (Equiv.Perm (Fin 3))) ^ 2) ⊥ ⊤ := by
    rw [subgroupTotientElem_pow_pos_iff 2 (bot_le : (⊥ : Subgroup (Equiv.Perm (Fin 3))) ≤ ⊤)]
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let c : Equiv.Perm (Fin 3) := finRotate 3
    let tup : Fin 2 → (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
      ![⟨s, Subgroup.mem_top s⟩, ⟨c, Subgroup.mem_top c⟩]
    refine ⟨tup, ?_⟩
    rw [bot_sup_eq, eq_top_iff]
    intro σ _
    set H := Subgroup.closure (Set.range (fun j : Fin 2 ↦ (tup j : Equiv.Perm (Fin 3))))
    have hs : s ∈ H := Subgroup.subset_closure ⟨0, rfl⟩
    have hc : c ∈ H := Subgroup.subset_closure ⟨1, rfl⟩
    have hlist : σ ∈ ([1, s, c, c * c, s * c, c * s] : List (Equiv.Perm (Fin 3))) := by
      fin_cases σ <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hs
    · exact hc
    · exact H.mul_mem hc hc
    · exact H.mul_mem hs hc
    · exact H.mul_mem hc hs
  exact ⟨hcard, hncyc, subgroupEulerPhi_of_not_isCyclic hncyc, hgen2,
    sum_univ_brownPhiInv_eq_zero (by decide)⟩

end NonVacuity

end Papers.arxiv_1907_00513
