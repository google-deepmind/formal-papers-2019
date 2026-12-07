module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Belardo, Zoran Stanić, Thomas
   Zaslavsky, "Total graph of a signed graph", arXiv:1908.02001,
   https://arxiv.org/abs/1908.02001v3. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_1908_02001.TotalImbalance

import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Frustration Number Bounds and Cycle Remark for Total Signed Graphs

This module formalizes Theorem 3.8(v)–(vi) and the
closing Section 3.2 counterexample remark of *"Total graph of a signed graph"* by Francesco Belardo,
Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Frustration number lower bound and equality (Theorem 3.8(v))**:
   - $\nu(\mathcal{T}_*(\Sigma)) \ge \tau(G)$ (`vertexCoverNum_le_frustrationNum_combTotalSignOf`,
     `vertexCoverNum_le_frustrationNum_specTotalSignOf`, and `toNat` / canonical forms).
   - Equality $\nu(\mathcal{T}_S(\Sigma)) = \tau(G)$ when $\Sigma$ is antibalanced
     (`frustrationNum_specTotalSignOf_eq_vertexCoverNum`, `*_toNat`, and canonical forms).
2. **Frustration number upper bound (Theorem 3.8(vi))**:
   - $\nu(\mathcal{T}_S(\Sigma)) \le \tau(G) + \nu(\mathcal{L}_S(\Sigma))$
     (`frustrationNum_specTotalSignOf_le`, `frustrationNum_specTotalSign_le`, and `ENat` forms).
3. **Section 3.2 counterexample remark for $\mathcal{T}_C$**:
   - On any signed cycle $C_m$ of length $m \ge 10$,
     $\tau(C_m) + \nu(\mathcal{L}_C(\Sigma)) < \nu(\mathcal{T}_C(\Sigma))$
     (`vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph`), together with concrete
     witnesses on $C_{10}$ (all-positive and negative-cycle `negCycleSign10`) and $+C_8$.

## Main declarations

* `vertexCoverNum_le_frustrationNum_combTotalSignOf`,
  `vertexCoverNum_le_frustrationNum_specTotalSignOf`,
  `frustrationNum_specTotalSignOf_eq_vertexCoverNum`,
  `frustrationNum_specTotalSignOf_le`.
* `vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph`, `negCycleSign10`, and witnesses.

## Source correspondence

* **Section 3.2 Theorem 3.8(v)–(vi) and Remark (`main.tex` lines 505–572, ,
  )**: all declarations in this module correspond directly to
  Theorem 3.8(v)–(vi) and the closing Section 3.2 remark.

## Formalization Notes

None in Theorem 3.8(v)–(vi) or the Section 3.2 remark.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Auxiliary Helpers and Theorem 3.8(v)–(vi) -/

section Theorem35FrustrationNum

variable {V : Type*}

private lemma units_sq_eq_one (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

private lemma edge_out_adj {G : SimpleGraph V} (e : G.edgeSet) : G.Adj e.1.out.1 e.1.out.2 := by
  have hm := e.2; rwa [← Sym2.mk_fst_out_snd_out e.1] at hm

private lemma totalGraph_tri_isCycle {H : SimpleGraph V} {x y z : V}
    (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x) :
    let c : H.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
    c.IsCycle := by
  intro c; rw [Walk.isCycle_def]
  refine ⟨?_, by simp [c], by simp [c, hyz.ne, hxy.ne.symm, hzx.ne]⟩
  rw [Walk.isTrail_def]
  simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.mem_nil_iff, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, not_false⟩
  · rcases h with (⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩) <;>
      first | exact hxy.ne rfl | exact hzx.ne rfl | exact hyz.ne rfl
  · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hyz.ne rfl; exact hxy.ne rfl]

private lemma typeD_triangle_sign_neg_adj {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    {u v : V} (huv : G.Adj u v) :
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    let c : G.totalGraph.Walk (Sum.inl u) (Sum.inl u) :=
      .cons (totalGraph_adj_inl_inl.mpr huv)
        (.cons (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v) :
            G.totalGraph.Adj (Sum.inl v) (Sum.inr e))
          (.cons (totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v) :
              G.totalGraph.Adj (Sum.inr e) (Sum.inl u)) .nil))
    c.IsCycle ∧ c.sign τ = -1 := by
  intro e c
  refine ⟨totalGraph_tri_isCycle (H := G.totalGraph)
    (totalGraph_adj_inl_inl.mpr huv) (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v))
    (totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v)), ?_⟩
  change τ.get (Sum.inl u) (Sum.inl v) _ *
      (τ.get (Sum.inl v) (Sum.inr e) _ * (τ.get (Sum.inr e) (Sum.inl u) _ * 1)) = -1
  rw [h_inl huv, h_inc (Sym2.mem_mk_right u v), EdgeLabeling.get_comm (Sum.inl u) (Sum.inr e),
    h_inc (Sym2.mem_mk_left u v), mul_one, mul_comm (η.incUnit (Sym2.mem_mk_right u v)),
    η.incUnit_mul_incUnit huv, mul_neg, units_sq_eq_one]

private lemma vertexCoverNum_le_frustrationNum_totalSign [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (totalGraph_adj_inl_inr.mpr h) = η.incUnit h) :
    G.vertexCoverNum ≤ (frustrationNum τ : ℕ∞) := by
  classical
  have : Finite G.edgeSet := Finite.of_injective Subtype.val Subtype.val_injective
  obtain ⟨U, hbal, hcard⟩ := exists_frustrationNum τ
  let S : Finset V := U.image (Sum.elim id fun e ↦ e.1.out.1)
  have hcov : G.IsVertexCover (S : Set V) := fun u v huv ↦ by
    by_contra hnot; rw [not_or] at hnot
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    have huU : Sum.inl u ∉ U := fun h ↦ hnot.1 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    have hvU : Sum.inl v ∉ U := fun h ↦ hnot.2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
    have heU : Sum.inr e ∉ U := fun h ↦ by
      have hm : e.1.out.1 ∈ S := Finset.mem_image.mpr ⟨Sum.inr e, h, rfl⟩
      rcases Sym2.mem_iff.mp (Sym2.out_fst_mem e.1 : e.1.out.1 ∈ s(u, v)) with h1 | h2
      · exact hnot.1 (h1 ▸ hm)
      · exact hnot.2 (h2 ▸ hm)
    let Ucomp : Set (V ⊕ G.edgeSet) := (U : Set (V ⊕ G.edgeSet))ᶜ
    let x_u : Ucomp := ⟨Sum.inl u, huU⟩
    let x_v : Ucomp := ⟨Sum.inl v, hvU⟩
    let x_e : Ucomp := ⟨Sum.inr e, heU⟩
    have h_uv : (G.totalGraph.induce Ucomp).Adj x_u x_v := totalGraph_adj_inl_inl.mpr huv
    have h_ve : (G.totalGraph.induce Ucomp).Adj x_v x_e :=
      totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right u v)
    have h_eu : (G.totalGraph.induce Ucomp).Adj x_e x_u :=
      totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left u v)
    have h1 := hbal _ (totalGraph_tri_isCycle h_uv h_ve h_eu)
    have h2 := (typeD_triangle_sign_neg_adj η τ h_inl h_inc huv).2
    have h3 : (Walk.cons h_uv (Walk.cons h_ve (Walk.cons h_eu Walk.nil))).sign
        (restrictInduce τ Ucomp) = -1 := by
      rw [← h2]; simp only [Walk.sign_cons, Walk.sign_nil, restrictInduce_get]; rfl
    rw [h3] at h1; exact absurd h1 (by decide)
  calc G.vertexCoverNum ≤ (S : Set V).encard := hcov.vertexCoverNum_le
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ (U.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ = (frustrationNum τ : ℕ∞) := congrArg Nat.cast hcard

/-- **Theorem 3.8(v) (Combinatorial Frustration Number Lower Bound)**:
$\nu(\mathcal{T}_C(\Sigma_\eta)) \ge \tau(G)$. -/
theorem vertexCoverNum_le_frustrationNum_combTotalSignOf [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    G.vertexCoverNum ≤ (frustrationNum (combTotalSignOf η) : ℕ∞) :=
  vertexCoverNum_le_frustrationNum_totalSign η (combTotalSignOf η)
    (fun h ↦ combTotalSignOf_get_inl_inl η h) (fun h ↦ combTotalSignOf_get_inl_inr η h)

/-- **Theorem 3.8(v) (Canonical Combinatorial Frustration Number Lower Bound)**:
$\nu(\mathcal{T}_C(\Sigma)) \ge \tau(G)$. -/
theorem vertexCoverNum_le_frustrationNum_combTotalSign [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) : G.vertexCoverNum ≤ (frustrationNum (combTotalSign σ) : ℕ∞) :=
  vertexCoverNum_le_frustrationNum_combTotalSignOf (defaultOrientation σ)

/-- **Theorem 3.8(v) (Spectral Frustration Number Lower Bound)**:
$\nu(\mathcal{T}_S(\Sigma_\eta)) \ge \tau(G)$. -/
theorem vertexCoverNum_le_frustrationNum_specTotalSignOf [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    G.vertexCoverNum ≤ (frustrationNum (specTotalSignOf η) : ℕ∞) :=
  vertexCoverNum_le_frustrationNum_totalSign η (specTotalSignOf η)
    (fun h ↦ specTotalSignOf_get_inl_inl η h) (fun h ↦ specTotalSignOf_get_inl_inr η h)

/-- **Theorem 3.8(v) (Canonical Spectral Frustration Number Lower Bound)**:
$\nu(\mathcal{T}_S(\Sigma)) \ge \tau(G)$. -/
theorem vertexCoverNum_le_frustrationNum_specTotalSign [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) : G.vertexCoverNum ≤ (frustrationNum (specTotalSign σ) : ℕ∞) :=
  vertexCoverNum_le_frustrationNum_specTotalSignOf (defaultOrientation σ)

/-- Natural-number form of `vertexCoverNum_le_frustrationNum_combTotalSignOf`. -/
theorem vertexCoverNum_toNat_le_frustrationNum_combTotalSignOf [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    G.vertexCoverNum.toNat ≤ frustrationNum (combTotalSignOf η) :=
  ENat.toNat_le_of_le_natCast (vertexCoverNum_le_frustrationNum_combTotalSignOf η)

/-- Natural-number form of `vertexCoverNum_le_frustrationNum_combTotalSign`. -/
theorem vertexCoverNum_toNat_le_frustrationNum_combTotalSign [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) : G.vertexCoverNum.toNat ≤ frustrationNum (combTotalSign σ) :=
  vertexCoverNum_toNat_le_frustrationNum_combTotalSignOf (defaultOrientation σ)

/-- Natural-number form of `vertexCoverNum_le_frustrationNum_specTotalSignOf`. -/
theorem vertexCoverNum_toNat_le_frustrationNum_specTotalSignOf [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    G.vertexCoverNum.toNat ≤ frustrationNum (specTotalSignOf η) :=
  ENat.toNat_le_of_le_natCast (vertexCoverNum_le_frustrationNum_specTotalSignOf η)

/-- Natural-number form of `vertexCoverNum_le_frustrationNum_specTotalSign`. -/
theorem vertexCoverNum_toNat_le_frustrationNum_specTotalSign [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) : G.vertexCoverNum.toNat ≤ frustrationNum (specTotalSign σ) :=
  vertexCoverNum_toNat_le_frustrationNum_specTotalSignOf (defaultOrientation σ)

/-- **Theorem 3.8(vi) (Spectral Frustration Number Upper Bound)**:
$\nu(\mathcal{T}_S(\Sigma_\eta)) \le \tau(G) + \nu(\mathcal{L}_S(\Sigma_\eta))$. -/
theorem frustrationNum_specTotalSignOf_le [Finite V] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) :
    frustrationNum (specTotalSignOf η) ≤
      G.vertexCoverNum.toNat + frustrationNum (specLineSignOf η) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Finite G.edgeSet := Finite.of_injective Subtype.val Subtype.val_injective
  have _ : DecidableEq V := Classical.decEq V
  have _ : DecidableEq G.edgeSet := Classical.decEq _
  have _ : DecidableEq (V ⊕ G.edgeSet) := Classical.decEq _
  obtain ⟨s_cov, hs_card, hs_cov⟩ := G.vertexCoverNum_exists
  let C : Finset V := (Set.toFinite s_cov).toFinset
  have hC_card : C.card = G.vertexCoverNum.toNat := by
    have h1 : (C.card : ℕ∞) = G.vertexCoverNum := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hs_card]
    simpa using congrArg ENat.toNat h1
  obtain ⟨B, hB_bal, hB_card⟩ := exists_frustrationNum (specLineSignOf η)
  let Bcomp : Set G.edgeSet := (B : Set G.edgeSet)ᶜ
  obtain ⟨S_sub, hS_sub⟩ := isSwitchingEquiv_iff_exists_switchSet.mp
    (isBalanced_iff_isSwitchingEquiv_allPositive.mp hB_bal)
  let S_E : Finset G.edgeSet := S_sub.image Subtype.val
  let η₁ := η.reorient (S_E : Set G.edgeSet)
  have hη₁_eq : ∀ {e₁ e₂ : G.edgeSet} (he₁ : e₁ ∉ B) (he₂ : e₂ ∉ B)
      (hadj : G.lineGraph.Adj e₁ e₂), (specLineSignOf η₁).get e₁ e₂ hadj = 1 := by
    intro e₁ e₂ he₁ he₂ hadj
    have hx : (G.lineGraph.induce Bcomp).Adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ := hadj
    have hget := congrArg (fun τ : (G.lineGraph.induce Bcomp).EdgeLabeling ℤˣ ↦
      τ.get ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hx) hS_sub
    rw [allPositiveSignature_get, switchSet_get, restrictInduce_get] at hget
    rw [specLineSignOf_reorient, switchSet_get]
    have hmem : ∀ (e : G.edgeSet) (he : e ∉ B),
        e ∈ S_E ↔ (⟨e, he⟩ : Bcomp) ∈ S_sub := fun e he ↦
      ⟨fun h ↦ by obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp h; exact hxS,
        fun h ↦ Finset.mem_image.mpr ⟨⟨e, he⟩, h, rfl⟩⟩
    simpa only [← hmem e₁ he₁, ← hmem e₂ he₂] using hget
  have hconst : ∀ {v : V} {e₁ e₂ : G.edgeSet}, e₁ ∉ B → e₂ ∉ B →
      v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) → η₁.val v e₁ = η₁.val v e₂ := by
    intro v e₁ e₂ he₁ he₂ hv₁ hv₂
    by_cases heq : e₁ = e₂
    · subst heq; rfl
    · have hadj : G.lineGraph.Adj e₁ e₂ := lineGraph_adj_iff_exists.mpr ⟨heq, v, hv₁, hv₂⟩
      have h1 := hη₁_eq he₁ he₂ hadj; rw [specLineSignOf_get_of_mem η₁ hadj hv₁ hv₂] at h1
      have hz := congrArg Units.val h1
      simp only [Units.val_mul, Orientation.coe_incUnit, Units.val_one] at hz
      rcases η₁.eq_one_or_neg_one_of_mem v e₁ hv₁ with h | h <;>
        rcases η₁.eq_one_or_neg_one_of_mem v e₂ hv₂ with g | g <;> simp [h, g] at hz ⊢
  let U_V : Finset V := Finset.univ.filter fun v ↦
    ∃ e : G.edgeSet, e ∉ B ∧ v ∈ (e : Sym2 V) ∧ η₁.val v e = -1
  let η₂ := η₁.switchSet U_V
  have hη₂_pos : ∀ {v : V} {e : G.edgeSet}, e ∉ B → v ∈ (e : Sym2 V) → η₂.val v e = 1 := by
    intro v e he hv; rw [Orientation.switchSet_val]
    rcases η₁.eq_one_or_neg_one_of_mem v e hv with h1 | h1
    · have hnot : v ∉ U_V := fun hm ↦ by
        obtain ⟨e', he', hv', hneg⟩ := (Finset.mem_filter.mp hm).2
        have heq := hconst he he' hv hv'; omega
      simp [hnot, h1]
    · have hvU : v ∈ U_V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hv, h1⟩
      simp [hvU, h1]
  let U : Finset (V ⊕ G.edgeSet) :=
    C.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩
  let Ucomp : Set (V ⊕ G.edgeSet) := (U : Set (V ⊕ G.edgeSet))ᶜ
  have hbal_U : IsBalanced (restrictInduce (specTotalSignOf η₂) Ucomp) := by
    have hall : restrictInduce (specTotalSignOf η₂) Ucomp =
        allPositiveSignature (G.totalGraph.induce Ucomp) := by
      refine EdgeLabeling.ext_get fun x y hxy ↦ ?_
      rw [restrictInduce_get, allPositiveSignature_get]
      rcases x with ⟨u | e₁, hx⟩ <;> rcases y with ⟨v | e₂, hy⟩
      · exfalso; rcases hs_cov (totalGraph_adj_inl_inl.mp hxy) with hu | hv
        · exact hx (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨u, (Set.Finite.mem_toFinset _).mpr hu, rfl⟩)))
        · exact hy (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨v, (Set.Finite.mem_toFinset _).mpr hv, rfl⟩)))
      · have he₂ : e₂ ∉ B := fun h ↦ hy (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨e₂, h, rfl⟩)))
        have hmem : u ∈ (e₂ : Sym2 V) := totalGraph_adj_inl_inr.mp hxy
        change (specTotalSignOf η₂).get (Sum.inl u) (Sum.inr e₂) hmem = 1
        rw [specTotalSignOf_get_inl_inr]
        exact Units.ext (hη₂_pos he₂ hmem)
      · have he₁ : e₁ ∉ B := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨e₁, h, rfl⟩)))
        have hmem : v ∈ (e₁ : Sym2 V) := totalGraph_adj_inr_inl.mp hxy
        change (specTotalSignOf η₂).get (Sum.inr e₁) (Sum.inl v) hmem = 1
        rw [specTotalSignOf_get_inr_inl]
        exact Units.ext (hη₂_pos he₁ hmem)
      · have he₁ : e₁ ∉ B := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨e₁, h, rfl⟩)))
        have he₂ : e₂ ∉ B := fun h ↦ hy (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨e₂, h, rfl⟩)))
        have hl : G.lineGraph.Adj e₁ e₂ := totalGraph_adj_inr_inr_iff_lineGraph.mp hxy
        have ht : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := hxy
        change (specTotalSignOf η₂).get (Sum.inr e₁) (Sum.inr e₂) ht = 1
        rw [specTotalSignOf_get_inr_inr, specLineSignOf_get_of_mem η₂ hl
          (lineGraphCommonVert_mem_left hl) (lineGraphCommonVert_mem_right hl)]
        apply Units.ext; simp only [Units.val_mul, Orientation.coe_incUnit, Units.val_one]
        rw [hη₂_pos he₁ (lineGraphCommonVert_mem_left hl),
          hη₂_pos he₂ (lineGraphCommonVert_mem_right hl), mul_one]
    rw [hall]; exact isBalanced_allPositive _
  have hsw : IsSwitchingEquiv (specTotalSignOf η) (specTotalSignOf η₂) :=
    (isSwitchingEquiv_specTotalSignOf η η₁).trans (by
      rw [specTotalSignOf_switchSet η₁ U_V]
      exact isSwitchingEquiv_iff_exists_switchSet.mpr ⟨U_V.map ⟨Sum.inl, Sum.inl_injective⟩, rfl⟩)
  rw [IsSwitchingEquiv.frustrationNum_eq hsw]
  calc frustrationNum (specTotalSignOf η₂) ≤ U.card := frustrationNum_le_of_isBalanced _ hbal_U
    _ ≤ (C.map ⟨Sum.inl, Sum.inl_injective⟩).card +
          (B.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_union_le _ _
    _ = G.vertexCoverNum.toNat + frustrationNum (specLineSignOf η) := by
        rw [Finset.card_map, Finset.card_map, hC_card, hB_card]

/-- **Theorem 3.8(vi) (Canonical Spectral Frustration Number Upper Bound)**:
$\nu(\mathcal{T}_S(\Sigma)) \le \tau(G) + \nu(\mathcal{L}_S(\Sigma))$. -/
theorem frustrationNum_specTotalSign_le [Finite V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    frustrationNum (specTotalSign σ) ≤ G.vertexCoverNum.toNat + frustrationNum (specLineSign σ) :=
  frustrationNum_specTotalSignOf_le (defaultOrientation σ)

/-- Extended-natural-number form of `frustrationNum_specTotalSignOf_le`. -/
theorem frustrationNum_specTotalSignOf_le_enat [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (frustrationNum (specTotalSignOf η) : ℕ∞) ≤
      G.vertexCoverNum + (frustrationNum (specLineSignOf η) : ℕ∞) := by
  rw [← ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite, ← Nat.cast_add]
  exact Nat.cast_le.mpr (frustrationNum_specTotalSignOf_le η)

/-- Extended-natural-number form of `frustrationNum_specTotalSign_le`. -/
theorem frustrationNum_specTotalSign_le_enat [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    (frustrationNum (specTotalSign σ) : ℕ∞) ≤
      G.vertexCoverNum + (frustrationNum (specLineSign σ) : ℕ∞) :=
  frustrationNum_specTotalSignOf_le_enat (defaultOrientation σ)

/-- **Theorem 3.8(v) (Spectral Equality under Antibalance, `ℕ` form)**: when `σ` is antibalanced,
$\nu(\mathcal{T}_S(\Sigma_\eta)) = \tau(G)$. -/
theorem frustrationNum_specTotalSignOf_eq_vertexCoverNum_toNat [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (hanti : IsAntibalanced σ) :
    frustrationNum (specTotalSignOf η) = G.vertexCoverNum.toNat := by
  classical
  have : Finite G.edgeSet := Finite.of_injective Subtype.val Subtype.val_injective
  have hline0 : frustrationNum (specLineSignOf η) = 0 := by
    rw [IsSwitchingEquiv.frustrationNum_eq
        (isSwitchingEquiv_specLineSignOf η (defaultOrientation σ)),
      frustrationNum_eq_zero_iff]
    exact (isBalanced_specLineSign_iff σ).mpr hanti
  exact le_antisymm ((frustrationNum_specTotalSignOf_le η).trans (by rw [hline0, add_zero]))
    (vertexCoverNum_toNat_le_frustrationNum_specTotalSignOf η)

/-- **Theorem 3.8(v) (Canonical Spectral Equality under Antibalance, `ℕ` form)**: when `σ` is
antibalanced, $\nu(\mathcal{T}_S(\Sigma)) = \tau(G)$. -/
theorem frustrationNum_specTotalSign_eq_vertexCoverNum_toNat [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) (hanti : IsAntibalanced σ) :
    frustrationNum (specTotalSign σ) = G.vertexCoverNum.toNat :=
  frustrationNum_specTotalSignOf_eq_vertexCoverNum_toNat (defaultOrientation σ) hanti

/-- **Theorem 3.8(v) (Spectral Equality under Antibalance)**: when `σ` is antibalanced,
$\nu(\mathcal{T}_S(\Sigma_\eta)) = \tau(G)$. -/
theorem frustrationNum_specTotalSignOf_eq_vertexCoverNum [Finite V] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (hanti : IsAntibalanced σ) :
    (frustrationNum (specTotalSignOf η) : ℕ∞) = G.vertexCoverNum := by
  rw [frustrationNum_specTotalSignOf_eq_vertexCoverNum_toNat η hanti,
    ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite]

/-- **Theorem 3.8(v) (Canonical Spectral Equality under Antibalance)**: when `σ` is antibalanced,
$\nu(\mathcal{T}_S(\Sigma)) = \tau(G)$. -/
theorem frustrationNum_specTotalSign_eq_vertexCoverNum [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) (hanti : IsAntibalanced σ) :
    (frustrationNum (specTotalSign σ) : ℕ∞) = G.vertexCoverNum :=
  frustrationNum_specTotalSignOf_eq_vertexCoverNum (defaultOrientation σ) hanti

end Theorem35FrustrationNum

/-! ### 2. Section 3.2 Remark: Failure of `(vi)` for $\mathcal{T}_C$ on Long Cycles -/

section Section32Remark

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {n : ℕ} [NeZero n] {u v : Fin n}
    (h : (cycleGraph n).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  have f : ∀ {a b : Fin n}, (a - b).val = 1 → a = b + 1 := fun {a b} h1 ↦
    (sub_eq_iff_eq_add.mp (Fin.ext (h1.trans (Nat.mod_eq_of_lt
      (lt_of_eq_of_lt h1.symm (a - b).isLt)).symm))).trans (add_comm 1 b)
  rw [cycleGraph_adj'] at h; rcases h with h | h <;> [exact Or.inr (f h); exact Or.inl (f h)]

private lemma cycleGraph_adj_step {n k : ℕ} (hk : k + 1 < n) :
    (cycleGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
  pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))

private lemma cycleGraph_adj_close {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [cycleGraph_adj']; left; rw [Fin.coe_sub_iff_lt.mpr (by simp only [Fin.lt_def]; omega)]
  dsimp only; omega

private lemma cycleGraph_adj_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (i + 1) := by
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases hi : i.1 + 1 < n
  · rw [show i + 1 = ⟨i.1 + 1, hi⟩ from Fin.ext (by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi])]
    exact cycleGraph_adj_step hi
  · have h0n : 0 < n := by omega
    rw [show i + 1 = ⟨0, h0n⟩ from Fin.ext (by
        rw [Fin.val_add, h1, show i.1 + 1 = n by have := i.isLt; omega, Nat.mod_self]),
      show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega)]
    exact (cycleGraph_adj_close hn).symm

private def cycleGraphDescWalk (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, (hk : k < n) → (cycleGraph n).Walk ⟨k, hk⟩ ⟨0, by omega⟩
  | 0, _ => Walk.nil
  | k + 1, hk => Walk.cons (cycleGraph_adj_step hk).symm
      (cycleGraphDescWalk n hn k (Nat.lt_of_succ_lt hk))

private lemma cycleGraphDescWalk_props (n : ℕ) (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : k < n), (cycleGraphDescWalk n hn k hk).length = k ∧
      (cycleGraphDescWalk n hn k hk).support.Nodup ∧
      ∀ {x : Fin n}, x ∈ (cycleGraphDescWalk n hn k hk).support → x.val ≤ k
  | 0, _ => ⟨rfl, by simp [cycleGraphDescWalk],
      fun hx ↦ by simp [cycleGraphDescWalk] at hx; simp [hx]⟩
  | k + 1, hk => by
    obtain ⟨hl, hnd, hle⟩ := cycleGraphDescWalk_props n hn k (Nat.lt_of_succ_lt hk)
    refine ⟨by simp [cycleGraphDescWalk, hl], ?_, fun {x} hx ↦ ?_⟩
    · rw [cycleGraphDescWalk, Walk.support_cons, List.nodup_cons]
      exact ⟨fun hm ↦ by have := hle hm; simp at this, hnd⟩
    · rw [cycleGraphDescWalk, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx' <;> [exact le_rfl; exact Nat.le_succ_of_le (hle hx')]

private def cycleGraphSimpleCycle (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).Walk ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  Walk.cons (cycleGraph_adj_close hn) (cycleGraphDescWalk n hn (n - 1) (by omega))

private lemma cycleGraphSimpleCycle_isCycle (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraphSimpleCycle n hn).IsCycle := by
  obtain ⟨hl, hnd, _⟩ := cycleGraphDescWalk_props n hn (n - 1) (by omega)
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  exact ⟨by simpa [cycleGraphSimpleCycle] using hnd, by simp [cycleGraphSimpleCycle, hl]; omega⟩

/-- The vertex cover number of the cycle `cycleGraph m` is at most `(m + 1) / 2`. -/
theorem vertexCoverNum_cycleGraph_toNat_le (m : ℕ) :
    (cycleGraph m).vertexCoverNum.toNat ≤ (m + 1) / 2 := by
  let C : Finset (Fin m) := Finset.univ.filter fun i ↦ i.1 % 2 = 0
  have hcov : (cycleGraph m).IsVertexCover (C : Set (Fin m)) := fun u v hadj ↦ by
    by_cases hm3 : m < 3
    · have hu := u.isLt; have hv := v.isLt; have hne := Fin.val_injective.ne hadj.ne
      simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have : NeZero m := ⟨by omega⟩
      have h1 : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hstep : ∀ a b : Fin m, b = a + 1 → a.1 % 2 = 0 ∨ b.1 % 2 = 0 := fun a b hab ↦ by
        have hb : b.1 = (a.1 + 1) % m := by rw [hab, Fin.val_add, h1]
        by_cases hlt : a.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hb; omega
        · have ha : a.1 + 1 = m := by have := a.isLt; omega
          rw [ha, Nat.mod_self] at hb; right; omega
      simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact hstep u v h
      · exact (hstep v u h).symm
  have hcard : C.card ≤ (m + 1) / 2 := by
    rw [← Finset.card_range ((m + 1) / 2)]
    exact Finset.card_le_card_of_injOn (fun i ↦ i.1 / 2)
      (fun i hi ↦ Finset.mem_range.mpr (by
        have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        have := i.isLt; dsimp only; omega))
      (fun i hi j hj hij ↦ Fin.ext (by
        have hi' := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        have hj' := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        dsimp only at hij; omega))
  refine (ENat.toNat_le_of_le_natCast ?_).trans hcard
  calc (cycleGraph m).vertexCoverNum ≤ (C : Set (Fin m)).encard := hcov.vertexCoverNum_le
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C

/-- For any signature `σ` on `cycleGraph m` (`3 ≤ m`), $\nu(\mathcal{L}_C(\Sigma)) \le 1$. -/
theorem frustrationNum_combLineSign_cycleGraph_le_one {m : ℕ} (hm : 3 ≤ m)
    (σ : (cycleGraph m).EdgeLabeling ℤˣ) : frustrationNum (combLineSign σ) ≤ 1 := by
  classical
  have : NeZero m := ⟨by omega⟩
  have h1 : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  let e₀ : (cycleGraph m).edgeSet := ⟨s(⟨0, by omega⟩, ⟨m - 1, by omega⟩), cycleGraph_adj_close hm⟩
  let idxE (e : (cycleGraph m).edgeSet) : ℕ := min e.1.out.1.val e.1.out.2.val
  have he_canon : ∀ {e : (cycleGraph m).edgeSet}, e ≠ e₀ →
      ∃ hlt : idxE e + 1 < m, e.1 = s(⟨idxE e, Nat.lt_of_succ_lt hlt⟩, ⟨idxE e + 1, hlt⟩) := by
    intro e hne
    have hstep : ∀ a b : Fin m, e.1 = s(a, b) → b = a + 1 →
        a.1 + 1 < m ∧ b.1 = a.1 + 1 ∧ idxE e = a.1 := fun a b he hab ↦ by
      have hlt : a.1 + 1 < m := by
        by_contra hnot; have ha : a.1 + 1 = m := by have := a.isLt; omega
        apply hne; apply Subtype.ext; rw [he]
        have ha' : a = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hb' : b = ⟨0, by omega⟩ := Fin.ext (by rw [hab, Fin.val_add, h1, ha, Nat.mod_self])
        rw [ha', hb', Sym2.eq_swap]
      have hb1 : b.1 = a.1 + 1 := by rw [hab, Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      have hout := (Sym2.mk_fst_out_snd_out e.1).trans he
      rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨hlt, hb1, by simp [idxE, h1', h2', hb1]⟩
      · exact ⟨hlt, hb1, by simp [idxE, h1', h2', hb1]⟩
    have hout : e.1 = s(e.1.out.1, e.1.out.2) := (Sym2.mk_fst_out_snd_out e.1).symm
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj (edge_out_adj e) with h | h
    · obtain ⟨hlt, hb1, hid⟩ := hstep e.1.out.1 e.1.out.2 hout h
      refine ⟨hid ▸ hlt, hout.trans (congrArg₂ (fun x y ↦ s(x, y))
        (Fin.ext hid.symm) (Fin.ext (by dsimp only; omega)))⟩
    · obtain ⟨hlt, hb1, hid⟩ := hstep e.1.out.2 e.1.out.1 (hout.trans Sym2.eq_swap) h
      refine ⟨hid ▸ hlt, (hout.trans Sym2.eq_swap).trans (congrArg₂ (fun x y ↦ s(x, y))
        (Fin.ext hid.symm) (Fin.ext (by dsimp only; omega)))⟩
  have hidx_inj : ∀ {e₁ e₂ : (cycleGraph m).edgeSet},
      e₁ ≠ e₀ → e₂ ≠ e₀ → idxE e₁ = idxE e₂ → e₁ = e₂ := fun h₁ h₂ heq ↦ by
    obtain ⟨_, hs₁⟩ := he_canon h₁; obtain ⟨_, hs₂⟩ := he_canon h₂
    apply Subtype.ext; rw [hs₁, hs₂]; simp only [heq]
  have hidx_adj : ∀ {e₁ e₂ : (cycleGraph m).edgeSet}, e₁ ≠ e₀ → e₂ ≠ e₀ →
      (cycleGraph m).lineGraph.Adj e₁ e₂ → idxE e₁ + 1 = idxE e₂ ∨ idxE e₂ + 1 = idxE e₁ := by
    intro e₁ e₂ h₁ h₂ hadj
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.mp hadj
    obtain ⟨_, hs₁⟩ := he_canon h₁; obtain ⟨_, hs₂⟩ := he_canon h₂
    rw [hs₁, Sym2.mem_iff] at hv₁; rw [hs₂, Sym2.mem_iff] at hv₂
    have hv₁' : v.1 = idxE e₁ ∨ v.1 = idxE e₁ + 1 := by
      rcases hv₁ with rfl | rfl <;> simp
    have hv₂' : v.1 = idxE e₂ ∨ v.1 = idxE e₂ + 1 := by
      rcases hv₂ with rfl | rfl <;> simp
    have hne_idx : idxE e₁ ≠ idxE e₂ := fun h ↦ hne (hidx_inj h₁ h₂ h)
    omega
  let U : Finset (cycleGraph m).edgeSet := {e₀}
  have hbal : IsBalanced (restrictInduce (combLineSign σ) (U : Set _)ᶜ) := fun x c hc ↦ by
    exfalso
    let L := c.length; have h3 : 3 ≤ L := hc.three_le_length
    let f : Fin L → ℕ := fun i ↦ idxE (c.getVert i.1).1
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L)) f
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let p : ℕ := if i₀.1 = 0 then L - 1 else i₀.1 - 1
    let q : ℕ := if i₀.1 + 1 = L then 0 else i₀.1 + 1
    have hp_lt : p < L := by by_cases h : i₀.1 = 0 <;> simp [p, h] <;> omega
    have hq_lt : q < L := by by_cases h : i₀.1 + 1 = L <;> simp [q, h] <;> omega
    have hpq : p ≠ q := by
      dsimp only [p, q]
      split_ifs <;> omega
    have hadj_p : (cycleGraph m).lineGraph.Adj (c.getVert p).1 (c.getVert i₀.1).1 := by
      by_cases h0 : i₀.1 = 0
      · have hp_eq : p = L - 1 := by simp [p, h0]
        have hstep := c.adj_getVert_succ (show L - 1 < L by omega)
        have hvL : c.getVert (L - 1 + 1) = c.getVert i₀.1 := calc
          c.getVert (L - 1 + 1) = c.getVert L := by rw [show L - 1 + 1 = L by omega]
          _ = x := Walk.getVert_length c
          _ = c.getVert 0 := (Walk.getVert_zero c).symm
          _ = c.getVert i₀.1 := by rw [h0]
        rw [hvL, ← hp_eq] at hstep
        exact hstep
      · have hp_eq : p = i₀.1 - 1 := by simp [p, h0]
        have hstep := c.adj_getVert_succ (show p < L by omega)
        have hvL : c.getVert (p + 1) = c.getVert i₀.1 := by rw [show p + 1 = i₀.1 by omega]
        rw [hvL] at hstep
        exact hstep
    have hadj_q : (cycleGraph m).lineGraph.Adj (c.getVert i₀.1).1 (c.getVert q).1 := by
      have hstep := c.adj_getVert_succ i₀.isLt
      by_cases hl : i₀.1 + 1 = L
      · have hq_eq : q = 0 := by simp [q, hl]
        have hvq : c.getVert (i₀.1 + 1) = c.getVert q := calc
          c.getVert (i₀.1 + 1) = c.getVert L := by rw [hl]
          _ = x := Walk.getVert_length c
          _ = c.getVert 0 := (Walk.getVert_zero c).symm
          _ = c.getVert q := by rw [hq_eq]
        rw [hvq] at hstep
        exact hstep
      · have hq_eq : q = i₀.1 + 1 := by simp [q, hl]
        rw [← hq_eq] at hstep
        exact hstep
    have hne_e : ∀ i : Fin L, (c.getVert i.1).1 ≠ e₀ := fun i h ↦
      (c.getVert i.1).2 (by simp [U, h])
    have hp_e : idxE (c.getVert p).1 + 1 = f i₀ ∨ f i₀ + 1 = idxE (c.getVert p).1 :=
      hidx_adj (hne_e ⟨p, hp_lt⟩) (hne_e i₀) hadj_p
    have hq_e : f i₀ + 1 = idxE (c.getVert q).1 ∨ idxE (c.getVert q).1 + 1 = f i₀ :=
      hidx_adj (hne_e i₀) (hne_e ⟨q, hq_lt⟩) hadj_q
    have hfp : idxE (c.getVert p).1 ≤ f i₀ := hi₀ ⟨p, hp_lt⟩ (Finset.mem_univ _)
    have hfq : idxE (c.getVert q).1 ≤ f i₀ := hi₀ ⟨q, hq_lt⟩ (Finset.mem_univ _)
    have heq_vert : c.getVert p = c.getVert q := Subtype.ext
      (hidx_inj (hne_e ⟨p, hp_lt⟩) (hne_e ⟨q, hq_lt⟩) (by omega))
    exact hpq (hc.getVert_injOn'
      (show p ≤ c.length - 1 from by change p < L at hp_lt; omega)
      (show q ≤ c.length - 1 from by change q < L at hq_lt; omega)
      heq_vert)
  exact (frustrationNum_le_of_isBalanced _ hbal).trans (by simp [U])

/-- On any signed cycle of length `m ≥ 3`, $2m \le 3\,\nu(\mathcal{T}_C(\Sigma))$. -/
theorem two_mul_le_three_mul_frustrationNum_combTotalSign_cycleGraph {m : ℕ} (hm : 3 ≤ m)
    (σ : (cycleGraph m).EdgeLabeling ℤˣ) : 2 * m ≤ 3 * frustrationNum (combTotalSign σ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have h1val : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  let edgeAt (i : Fin m) : (cycleGraph m).edgeSet := ⟨s(i, i + 1), cycleGraph_adj_add_one hm i⟩
  have hedgeAt_inj : Injective edgeAt := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso; have hv := congrArg Fin.val <| calc (1 + 1 : Fin m)
          = j + (1 + 1) - j := (add_sub_cancel_left j (1 + 1)).symm
        _ = (i + 1) - j := by rw [← add_assoc, ← h1]
        _ = 0 := by rw [h2, sub_self]
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < m), Fin.val_zero] at hv; omega
  have hedgeAt_surj : Surjective edgeAt := fun e ↦ by
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj (edge_out_adj e) with h | h
    · exact ⟨e.1.out.1, Subtype.ext (by dsimp only [edgeAt]; rw [← h, Sym2.mk_fst_out_snd_out])⟩
    · exact ⟨e.1.out.2, Subtype.ext
        (by dsimp only [edgeAt]; rw [← h, Sym2.eq_swap, Sym2.mk_fst_out_snd_out])⟩
  have hedgeAt_ne : ∀ i : Fin m, edgeAt i ≠ edgeAt (i + 1) := fun i h ↦ by
    have hv := congrArg Fin.val (sub_eq_zero.mpr (hedgeAt_inj h).symm)
    rw [add_sub_cancel_left, h1val, Fin.val_zero] at hv; omega
  let tri : Fin m ⊕ Fin m → Finset (Fin m ⊕ (cycleGraph m).edgeSet)
    | Sum.inl i => {Sum.inl i, Sum.inl (i + 1), Sum.inr (edgeAt i)}
    | Sum.inr i => {Sum.inl (i + 1), Sum.inr (edgeAt i), Sum.inr (edgeAt (i + 1))}
  obtain ⟨U, hbal, hcard⟩ := exists_frustrationNum (combTotalSign σ)
  let Ucomp : Set (Fin m ⊕ (cycleGraph m).edgeSet) := (U : Set (Fin m ⊕ (cycleGraph m).edgeSet))ᶜ
  have htri_hit : ∀ t : Fin m ⊕ Fin m, 1 ≤ (U ∩ tri t).card := fun t ↦ by
    rw [Finset.one_le_card]; by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ z ∈ tri t, z ∉ U := fun z hz hzU ↦
      Finset.notMem_empty z (hne ▸ Finset.mem_inter.mpr ⟨hzU, hz⟩)
    rcases t with i | i
    · let x₁ : Ucomp := ⟨Sum.inl i, hnot (Sum.inl i) (by simp [tri])⟩
      let x₂ : Ucomp := ⟨Sum.inl (i + 1), hnot (Sum.inl (i + 1)) (by simp [tri])⟩
      let x₃ : Ucomp := ⟨Sum.inr (edgeAt i), hnot (Sum.inr (edgeAt i)) (by simp [tri])⟩
      have hadj := cycleGraph_adj_add_one hm i
      have h12 : ((cycleGraph m).totalGraph.induce Ucomp).Adj x₁ x₂ :=
        totalGraph_adj_inl_inl.mpr hadj
      have h23 : ((cycleGraph m).totalGraph.induce Ucomp).Adj x₂ x₃ :=
        totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right i (i + 1))
      have h31 : ((cycleGraph m).totalGraph.induce Ucomp).Adj x₃ x₁ :=
        totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left i (i + 1))
      have hbal1 := hbal _ (totalGraph_tri_isCycle h12 h23 h31)
      have hneg := (typeD_triangle_sign_neg_adj (defaultOrientation σ) (combTotalSign σ)
        (fun h ↦ combTotalSignOf_get_inl_inl _ h) (fun h ↦ combTotalSignOf_get_inl_inr _ h) hadj).2
      have hseq : (Walk.cons h12 (Walk.cons h23 (Walk.cons h31 Walk.nil))).sign
          (restrictInduce (combTotalSign σ) Ucomp) = -1 := by
        rw [← hneg]; simp only [Walk.sign_cons, Walk.sign_nil, restrictInduce_get]; rfl
      rw [hseq] at hbal1; exact absurd hbal1 (by decide)
    · let x₁ : Ucomp := ⟨Sum.inl (i + 1), hnot (Sum.inl (i + 1)) (by simp [tri])⟩
      let x₂ : Ucomp := ⟨Sum.inr (edgeAt i), hnot (Sum.inr (edgeAt i)) (by simp [tri])⟩
      let x₃ : Ucomp := ⟨Sum.inr (edgeAt (i + 1)), hnot (Sum.inr (edgeAt (i + 1))) (by simp [tri])⟩
      have h12 : ((cycleGraph m).totalGraph.induce Ucomp).Adj x₁ x₂ :=
        totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_right i (i + 1))
      have h23 : ((cycleGraph m).totalGraph.induce Ucomp).Adj x₂ x₃ :=
        totalGraph_adj_inr_inr_iff_lineGraph.mpr (lineGraph_adj_iff_exists.mpr
          ⟨hedgeAt_ne i, i + 1, Sym2.mem_mk_right i (i + 1), Sym2.mem_mk_left (i + 1) _⟩)
      have h31 : ((cycleGraph m).totalGraph.induce Ucomp).Adj x₃ x₁ :=
        totalGraph_adj_inr_inl.mpr (Sym2.mem_mk_left (i + 1) _)
      have hbal1 := hbal _ (totalGraph_tri_isCycle h12 h23 h31)
      have hsign : (Walk.cons h12 (Walk.cons h23 (Walk.cons h31 Walk.nil))).sign
          (restrictInduce (combTotalSign σ) Ucomp) = -1 := by
        simp only [Walk.sign_cons, Walk.sign_nil, restrictInduce_get, mul_one]
        have hm1 : i + 1 ∈ (edgeAt i : Sym2 (Fin m)) := Sym2.mem_mk_right i (i + 1)
        have hm2 : i + 1 ∈ (edgeAt (i + 1) : Sym2 (Fin m)) := Sym2.mem_mk_left (i + 1) _
        have hl : (cycleGraph m).lineGraph.Adj (edgeAt i) (edgeAt (i + 1)) :=
          lineGraph_adj_iff_exists.mpr ⟨hedgeAt_ne i, i + 1, hm1, hm2⟩
        change (defaultOrientation σ).incUnit hm1 *
            ((combLineSignOf (defaultOrientation σ)).get (edgeAt i) (edgeAt (i + 1)) hl *
              (defaultOrientation σ).incUnit hm2) = -1
        rw [combLineSignOf_get_of_mem _ _ hm1 hm2]
        apply Units.ext
        simp only [Units.val_mul, Units.val_neg, Orientation.coe_incUnit, Units.val_one]
        have s1 := (defaultOrientation σ).val_mul_self_of_mem (v := i + 1) (e := edgeAt i) hm1
        have s2 := (defaultOrientation σ).val_mul_self_of_mem (v := i + 1) (e := edgeAt (i + 1)) hm2
        nlinarith
      rw [hsign] at hbal1; exact absurd hbal1 (by decide)
  have hdeg_hit : ∀ x : Fin m ⊕ (cycleGraph m).edgeSet,
      (Finset.univ.filter fun t : Fin m ⊕ Fin m ↦ x ∈ tri t).card ≤ 3 := fun x ↦ by
    have hcard3 : ∀ a b c : Fin m ⊕ Fin m, ({a, b, c} : Finset (Fin m ⊕ Fin m)).card ≤ 3 :=
      fun a b c ↦ (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    rcases x with j | e'
    · refine (Finset.card_le_card (t := {Sum.inl j, Sum.inl (j - 1), Sum.inr (j - 1)}) fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases t with i | i <;> simp only [tri, Finset.mem_insert, Finset.mem_singleton,
          Sum.inl.injEq, reduceCtorEq, or_false] at ht
        · rcases ht with rfl | h
          · simp
          · simp [show i = j - 1 from eq_sub_of_add_eq h.symm]
        · simp [show i = j - 1 from eq_sub_of_add_eq ht.symm]).trans (hcard3 _ _ _)
    · obtain ⟨j, rfl⟩ := hedgeAt_surj e'
      refine (Finset.card_le_card (t := {Sum.inl j, Sum.inr j, Sum.inr (j - 1)}) fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases t with i | i <;> simp only [tri, Finset.mem_insert, Finset.mem_singleton,
          Sum.inr.injEq, reduceCtorEq, false_or] at ht
        · simp [hedgeAt_inj ht]
        · rcases ht with h | h
          · simp [hedgeAt_inj h]
          · simp [show i = j - 1 from eq_sub_of_add_eq (hedgeAt_inj h).symm]).trans (hcard3 _ _ _)
  have hsum : ∑ t : Fin m ⊕ Fin m, (U ∩ tri t).card =
      ∑ x ∈ U, (Finset.univ.filter fun t : Fin m ⊕ Fin m ↦ x ∈ tri t).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h1 : ∀ t : Fin m ⊕ Fin m,
        ∑ _x ∈ U ∩ tri t, 1 = ∑ x ∈ U, if x ∈ tri t then 1 else 0 := fun t ↦ by
      rw [Finset.inter_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
  calc 2 * m = Fintype.card (Fin m ⊕ Fin m) := by simp; ring
    _ = ∑ _t : Fin m ⊕ Fin m, 1 := by simp
    _ ≤ ∑ t : Fin m ⊕ Fin m, (U ∩ tri t).card := Finset.sum_le_sum fun t _ ↦ htri_hit t
    _ = ∑ x ∈ U, (Finset.univ.filter fun t ↦ x ∈ tri t).card := hsum
    _ ≤ ∑ _x ∈ U, 3 := Finset.sum_le_sum fun x _ ↦ hdeg_hit x
    _ = 3 * frustrationNum (combTotalSign σ) := by simp [hcard, mul_comm]

/-- **Section 3.2 Remark (Failure of `(vi)` for $\mathcal{T}_C$ on Cycles of Length `≥ 10`)**:
for any `m ≥ 10` and any signature `σ` on `cycleGraph m`,
$\tau(C_m) + \nu(\mathcal{L}_C(\Sigma)) < \nu(\mathcal{T}_C(\Sigma))$. -/
theorem vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph {m : ℕ} (hm : 10 ≤ m)
    (σ : (cycleGraph m).EdgeLabeling ℤˣ) :
    (cycleGraph m).vertexCoverNum.toNat + frustrationNum (combLineSign σ) <
      frustrationNum (combTotalSign σ) := by
  have h1 := vertexCoverNum_cycleGraph_toNat_le m
  have h2 := frustrationNum_combLineSign_cycleGraph_le_one (by omega : 3 ≤ m) σ
  have h3 := two_mul_le_three_mul_frustrationNum_combTotalSign_cycleGraph (by omega : 3 ≤ m) σ
  omega

/-- Concrete Section 3.2 counterexample witness on the positive 10-cycle `+C_{10}`. -/
theorem vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph10_allPositive :
    (cycleGraph 10).vertexCoverNum.toNat +
        frustrationNum (combLineSign (SimpleGraph.allPositiveSignature (cycleGraph 10))) <
      frustrationNum (combTotalSign (SimpleGraph.allPositiveSignature (cycleGraph 10))) :=
  vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph (by decide) _

/-- Signature on `cycleGraph 10` with a single negative edge `s(0, 1)` (so `-C_{10}`-type
unbalanced 10-cycle). -/
@[expose] def negCycleSign10 : (cycleGraph 10).EdgeLabeling ℤˣ :=
  fun e ↦ if (e : Sym2 (Fin 10)) = s(0, 1) then -1 else 1

/-- Definitional expansion of `negCycleSign10`. -/
theorem negCycleSign10_def :
    negCycleSign10 =
      (fun e : (cycleGraph 10).edgeSet ↦ if (e : Sym2 (Fin 10)) = s(0, 1) then -1 else 1) := rfl

@[simp]
theorem negCycleSign10_apply (e : (cycleGraph 10).edgeSet) :
    negCycleSign10 e = if (e : Sym2 (Fin 10)) = s(0, 1) then -1 else 1 := rfl

@[simp]
theorem negCycleSign10_get {u v : Fin 10} (h : (cycleGraph 10).Adj u v) :
    negCycleSign10.get u v h = if s(u, v) = s(0, 1) then -1 else 1 := rfl

/-- The signed 10-cycle `negCycleSign10` is not balanced. -/
theorem not_isBalanced_negCycleSign10 : ¬ SimpleGraph.IsBalanced negCycleSign10 := by
  intro hbal
  have hc :=
    hbal (cycleGraphSimpleCycle 10 (by omega)) (cycleGraphSimpleCycle_isCycle 10 (by omega))
  have hneg : (cycleGraphSimpleCycle 10 (by omega)).sign negCycleSign10 = -1 := by
    simp only [cycleGraphSimpleCycle, cycleGraphDescWalk, Walk.sign_cons, Walk.sign_nil,
      negCycleSign10_get]
    decide
  rw [hneg] at hc; exact absurd hc (by decide)

/-- The combinatorial line graph of `(cycleGraph 10, negCycleSign10)` has frustration number `1`. -/
theorem frustrationNum_combLineSign_negCycleSign10 :
    frustrationNum (combLineSign negCycleSign10) = 1 := by
  refine le_antisymm (frustrationNum_combLineSign_cycleGraph_le_one (by decide) _) ?_
  by_contra hlt
  have h0 : frustrationNum (combLineSign negCycleSign10) = 0 := by omega
  rw [frustrationNum_eq_zero_iff, isBalanced_combLineSign_iff] at h0
  exact not_isBalanced_negCycleSign10 h0.2

/-- Concrete Section 3.2 counterexample witness on the unbalanced 10-cycle `negCycleSign10`. -/
theorem vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph10_negCycle :
    (cycleGraph 10).vertexCoverNum.toNat + frustrationNum (combLineSign negCycleSign10) <
      frustrationNum (combTotalSign negCycleSign10) :=
  vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph (by decide) negCycleSign10

/-- Sharp smaller Section 3.2 witness on the positive 8-cycle `+C_8` (since
$\nu(\mathcal{L}_C(+C_8)) = 0$). -/
theorem vertexCoverNum_add_frustrationNum_combLineSign_lt_cycleGraph8_allPositive :
    (cycleGraph 8).vertexCoverNum.toNat +
        frustrationNum (combLineSign (SimpleGraph.allPositiveSignature (cycleGraph 8))) <
      frustrationNum (combTotalSign (SimpleGraph.allPositiveSignature (cycleGraph 8))) := by
  have h1 := vertexCoverNum_cycleGraph_toNat_le 8
  have h2 :
      frustrationNum (combLineSign (SimpleGraph.allPositiveSignature (cycleGraph 8))) = 0 := by
    rw [frustrationNum_eq_zero_iff, isBalanced_combLineSign_iff]
    refine ⟨fun v ↦ ?_, SimpleGraph.isBalanced_allPositive _⟩
    have hdeg : (cycleGraph (5 + 3)).degree (v : Fin (5 + 3)) = 2 :=
      SimpleGraph.cycleGraph_degree_three_le
    simpa only using hdeg.le
  have h3 := two_mul_le_three_mul_frustrationNum_combTotalSign_cycleGraph (by decide : 3 ≤ 8)
    (SimpleGraph.allPositiveSignature (cycleGraph 8))
  omega

end Section32Remark

end Papers.arxiv_1908_02001
