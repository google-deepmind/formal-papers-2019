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

public import Papers.arxiv_1911_12841.PackingPolyhedra

import Papers.arxiv_1911_12841.PackingSetWQO

/-!
# Polyhedrality of Aggregation Closures of Packing Polyhedra and Downsets

This module formalizes the packing-polyhedrality theorems for finite and infinite aggregation
closures from Sections 1, 4, and 5 of Alberto Del Pia, Dion Gijswijt, Jeff Linderoth, and Haoran
Zhu, *Integer packing sets form a well-quasi-ordering* (`arXiv:1911.12841v3`), in Lean with
standard axioms:

1. **Polyhedrality of the $k$-aggregation closure of a packing polyhedron**: using the finite basis
   property of the well-quasi-ordering of integer packing sets together with closure of packing
   polyhedra under integer hulls and finite intersections, both
   `Papers.arxiv_1911_12841.matrixAggregationClosure` and
   `Papers.arxiv_1911_12841.packingAggregationClosure` ($\mathcal{A}_k(P)$) are packing polyhedra
   for every $k \ge 1$.
2. **Nonnegative support domain $\Lambda^+(D)$ reduction**: for any nonempty downset $D$ of
   $\mathbb{R}_+^n$, replacing each support functional $f \in \Lambda(D)$ by its coordinatewise
   positive part $f_+ \in \Lambda^+(D) = \Lambda(D) \cap \mathbb{R}_+^n$ dominates the support
   inequality on $\mathbb{R}_+^n$, reducing both $\tilde{\mathcal{A}}_k(D)$ and
   $\tilde{\mathcal{A}}_\infty(D)$ to intersections and convex hulls indexed over
   `Papers.arxiv_1911_12841.nonnegSupportDomain`.
3. **Empty-downset boundary behavior and downset aggregation polyhedrality**: empty-set evaluations
   showing why `D.Nonempty` is required for downsets, followed by packing polyhedrality of
   $\tilde{\mathcal{A}}_k(D)$
   (`Papers.arxiv_1911_12841.IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure`) and
   $\tilde{\mathcal{A}}_\infty(D)$
   (`Papers.arxiv_1911_12841.IsNonnegDownset.isPackingPolyhedron_infAggregationClosure`) for every
   nonempty downset $D$ of $\mathbb{R}_+^n$.
4. **Two-dimensional separation benchmarks**: concrete witnesses in $\mathbb{R}^2$ demonstrating a
   fractional packing polyhedron whose $1$-aggregation closure is a strictly smaller packing
   polyhedron, and a non-closed, non-polyhedral nonempty downset whose finite and infinite
   aggregation closures are packing polyhedra cutting off fractional boundary points.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_1911_12841`:

- `isPackingPolyhedron_matrixAggregationClosure`,
  `IsPackingPolyhedron.isPackingPolyhedron_packingAggregationClosure`,
  `IsPackingPolyhedron.packingAggregationClosure_subset`: packing polyhedrality and containment of
  the $k$-aggregation closure $\mathcal{A}_k(P)$ for $k \ge 1$.
- `nonnegSupportDomain`, `nonnegSupportDomain_def`, `mem_nonnegSupportDomain_iff`,
  `zero_mem_nonnegSupportDomain`, `IsNonnegDownset.posPartVec_mem_nonnegSupportDomain`,
  `IsNonnegDownset.supportSup_posPartVec_le`, `IsNonnegDownset.sSup_posPartVec_dotProduct_le`,
  `IsNonnegDownset.sSup_dotProduct_nonneg_of_mem_nonnegSupportDomain`,
  `IsNonnegDownset.tildeAggregationClosure_eq_biInter_nonnegSupportDomain`,
  `IsNonnegDownset.infAggregationClosure_eq_convexHull_nonnegSupportDomain`: nonnegative support
  domain $\Lambda^+(D)$, positive-part domination, and reduction formulas for
  $\tilde{\mathcal{A}}_k(D)$ and $\tilde{\mathcal{A}}_\infty(D)$.
- `tildeAggregationClosure_empty`, `not_isPackingPolyhedron_tildeAggregationClosure_empty`,
  `infAggregationClosure_empty`, `not_isPackingPolyhedron_infAggregationClosure_empty`,
  `IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure`,
  `IsNonnegDownset.isPackingPolyhedron_infAggregationClosure`: empty-downset boundary
  counterexamples and packing polyhedrality of $\tilde{\mathcal{A}}_k(D)$ ($k \ge 1$) and
  $\tilde{\mathcal{A}}_\infty(D)$ for nonempty downsets $D$ of $\mathbb{R}_+^n$.
- `exists_fractional_packingPolyhedron_strict_aggregationClosure`,
  `exists_nonPolyhedral_isNonnegDownset_packingPolyhedron_closures`: concrete two-dimensional
  witnesses for strict fractional polyhedral aggregation and non-polyhedral downset aggregation.

## Source correspondence

`IPS_WQO.tex` (`arXiv:1911.12841v3`), Section 1, Section 4, and Section 5:

- Theorem 2 (lines 189–192; proof on lines 421–431):
  `isPackingPolyhedron_matrixAggregationClosure`,
  `IsPackingPolyhedron.isPackingPolyhedron_packingAggregationClosure`,
  `IsPackingPolyhedron.packingAggregationClosure_subset`.
- Nonnegative support domain $\Lambda^+(D) = \Lambda(D) \cap \mathbb{R}_+^n$ and positive-part
  reduction (Section 5, lines 444–453 and 464–467): `nonnegSupportDomain`,
  `nonnegSupportDomain_def`, `mem_nonnegSupportDomain_iff`, `zero_mem_nonnegSupportDomain`,
  `IsNonnegDownset.posPartVec_mem_nonnegSupportDomain`, `IsNonnegDownset.supportSup_posPartVec_le`,
  `IsNonnegDownset.sSup_posPartVec_dotProduct_le`,
  `IsNonnegDownset.sSup_dotProduct_nonneg_of_mem_nonnegSupportDomain`,
  `IsNonnegDownset.tildeAggregationClosure_eq_biInter_nonnegSupportDomain`,
  `IsNonnegDownset.infAggregationClosure_eq_convexHull_nonnegSupportDomain`.
- Theorem 3 (lines 239–242; proof on lines 443–457):
  `tildeAggregationClosure_empty`, `not_isPackingPolyhedron_tildeAggregationClosure_empty`,
  `IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure`.
- Theorem 4 (lines 263–266; proof on lines 463–473):
  `infAggregationClosure_empty`, `not_isPackingPolyhedron_infAggregationClosure_empty`,
  `IsNonnegDownset.isPackingPolyhedron_infAggregationClosure`.

## Formalization notes

In `IPS_WQO.tex` (`arXiv:1911.12841v3`), Theorem 3 (lines 239–242) and Theorem 4 (lines 263–266)
state that $\tilde{\mathcal{A}}_k(D)$ ($k \ge 1$) and $\tilde{\mathcal{A}}_\infty(D)$ are packing
polyhedra for any downset $D$ of $\mathbb{R}_+^n$. These statements require `D.Nonempty`: under the
standard convention $\sup \emptyset = -\infty$, the empty set $D = \emptyset$ is vacuously a
downset of $\mathbb{R}_+^n$ (`Papers.arxiv_1911_12841.isNonnegDownset_empty`), yet
$\tilde{\mathcal{A}}_k(\emptyset) = \emptyset$ for $k \ge 1$
(`Papers.arxiv_1911_12841.tildeAggregationClosure_empty`) and
$\tilde{\mathcal{A}}_\infty(\emptyset) = \emptyset$
(`Papers.arxiv_1911_12841.infAggregationClosure_empty`), whereas every packing polyhedron contains
$0$ (`Papers.arxiv_1911_12841.not_isPackingPolyhedron_tildeAggregationClosure_empty`,
`Papers.arxiv_1911_12841.not_isPackingPolyhedron_infAggregationClosure_empty`). Requiring
`D.Nonempty` ensures $0 \in D$, hence nonnegativity of the support bounds $\sup_{d \in D} f^\top d$
for $f \in \Lambda^+(D)$, yielding
`Papers.arxiv_1911_12841.IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure` and
`Papers.arxiv_1911_12841.IsNonnegDownset.isPackingPolyhedron_infAggregationClosure`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1911_12841

/-! ### 1. Polyhedrality of the `k`-aggregation closure of a packing polyhedron -/

private lemma isPackingPolyhedron_biInter_convexHull_nonnegIntPoints {n k : ℕ} {α : Type*}
    {p : α → Prop} (hp : ∃ l, p l) (M : α → Matrix (Fin k) (Fin n) ℝ) (rhs : α → Fin k → ℝ)
    (hM : ∀ l, p l → ∀ i j, 0 ≤ M l i j) (hrhs : ∀ l, p l → ∀ i, 0 ≤ rhs l i) :
    IsPackingPolyhedron
      (⋂ (l : α) (_ : p l),
        convexHull ℝ {x ∈ nonnegIntPoints n | ∀ j : Fin k, M l j ⬝ᵥ x ≤ rhs l j}) := by
  let ι := {l : α // p l}
  obtain ⟨l₀, hl₀⟩ := hp
  have : Nonempty ι := ⟨⟨l₀, hl₀⟩⟩
  let Q : ι → Set (Fin n → ℝ) := fun l ↦ packingPolyhedronOf (M l.1) (rhs l.1)
  have hQ_pack (l : ι) : IsPackingPolyhedron (Q l) :=
    isPackingPolyhedron_packingPolyhedronOf (hM l.1 l.2) (hrhs l.1 l.2)
  have hQ_int (l : ι) :
      Q l ∩ intPoints (Fin n) =
        {x ∈ nonnegIntPoints n | ∀ j : Fin k, M l.1 j ⬝ᵥ x ≤ rhs l.1 j} := by
    ext x
    rw [Set.mem_inter_iff, mem_packingPolyhedronOf_iff, Set.mem_sep_iff, mem_nonnegIntPoints_iff,
      Pi.le_def]
    change ((∀ j : Fin k, M l.1 j ⬝ᵥ x ≤ rhs l.1 j) ∧ 0 ≤ x) ∧ x ∈ intPoints (Fin n) ↔
      (0 ≤ x ∧ x ∈ intPoints (Fin n)) ∧ ∀ j : Fin k, M l.1 j ⬝ᵥ x ≤ rhs l.1 j
    tauto
  have hQ_hull (l : ι) :
      _root_.integerHull (Q l) =
        convexHull ℝ {x ∈ nonnegIntPoints n | ∀ j : Fin k, M l.1 j ⬝ᵥ x ≤ rhs l.1 j} := by
    rw [integerHull_def, hQ_int l]
  obtain ⟨B, hB_ne, hB_dom⟩ :=
    exists_nonempty_finset_integerPackingSet_basis (fun l : ι ↦ Q l ∩ intPoints (Fin n))
      (fun l ↦ (hQ_pack l).isIntegerPackingSet_inter_intPoints)
  have hInter_eq :
      (⋂ (l : α) (_ : p l),
        convexHull ℝ {x ∈ nonnegIntPoints n | ∀ j : Fin k, M l j ⬝ᵥ x ≤ rhs l j}) =
        ⋂ b ∈ B, _root_.integerHull (Q b) := by
    ext z
    simp only [Set.mem_iInter]
    constructor
    · intro hz b _
      rw [hQ_hull b]
      exact hz b.1 b.2
    · intro hz l hl
      obtain ⟨b, hbB, hsub⟩ := hB_dom ⟨l, hl⟩
      have hzb : z ∈ convexHull ℝ (Q b ∩ intPoints (Fin n)) := by
        simpa only [integerHull_def] using hz b hbB
      rw [← hQ_int ⟨l, hl⟩]
      exact convexHull_mono hsub hzb
  rw [hInter_eq]
  exact isPackingPolyhedron_biInter_of_nonempty hB_ne fun b _ ↦ (hQ_pack b).integerHull

/-- For any entrywise nonnegative matrix `A`, nonnegative right-hand side `b`, and `k ≥ 1`, the
matrix $k$-aggregation closure `matrixAggregationClosure k A b` is a packing polyhedron. -/
theorem isPackingPolyhedron_matrixAggregationClosure {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b) (hk : 1 ≤ k) :
    IsPackingPolyhedron (matrixAggregationClosure k A b) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k =>
    rw [matrixAggregationClosure_def]
    exact isPackingPolyhedron_biInter_convexHull_nonnegIntPoints
      ⟨(0 : Fin (k + 1) → Fin m → ℝ), fun _ ↦ le_rfl⟩
      (fun lam ↦ Matrix.of fun j ↦ lam j ᵥ* A)
      (fun lam j ↦ lam j ⬝ᵥ b)
      (fun lam hlam j l ↦ by
        rw [Matrix.of_apply]
        change 0 ≤ ∑ i : Fin m, lam j i * A i l
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam j i) (hA i l))
      (fun lam hlam j ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam j i) (hb i))

/-- For any packing polyhedron `P` in `Fin n → ℝ` and any `k ≥ 1`, the $k$-aggregation closure
`packingAggregationClosure k P` is a packing polyhedron. -/
theorem IsPackingPolyhedron.isPackingPolyhedron_packingAggregationClosure {n k : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsPackingPolyhedron P) (hk : 1 ≤ k) :
    IsPackingPolyhedron (packingAggregationClosure k P) := by
  obtain ⟨m, A, b, hA, hb, rfl⟩ := isPackingPolyhedron_iff.mp hP
  rw [packingAggregationClosure_eq_matrixAggregationClosure hA hb]
  exact isPackingPolyhedron_matrixAggregationClosure hA hb hk

/-- For any packing polyhedron `P` in `Fin n → ℝ` and any `k ≥ 1`, the $k$-aggregation closure
`packingAggregationClosure k P` is contained in `P`. -/
theorem IsPackingPolyhedron.packingAggregationClosure_subset {n k : ℕ}
    {P : Set (Fin n → ℝ)} (hP : IsPackingPolyhedron P) (hk : 1 ≤ k) :
    packingAggregationClosure k P ⊆ P := by
  obtain ⟨m, A, b, hA, hb, rfl⟩ := isPackingPolyhedron_iff.mp hP
  rw [packingAggregationClosure_eq_matrixAggregationClosure hA hb]
  intro z hz
  rw [mem_matrixAggregationClosure_iff] at hz
  rw [mem_packingPolyhedronOf_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · let j₀ : Fin k := ⟨0, hk⟩
    let lam : Fin k → Fin m → ℝ := fun _ ↦ Pi.single i 1
    have hlam : ∀ j, 0 ≤ lam j := fun _ ↦ Pi.single_nonneg.mpr zero_le_one
    have hz_mem := hz lam hlam
    have hsub :
        {y ∈ nonnegIntPoints n | ∀ j : Fin k, (lam j ᵥ* A) ⬝ᵥ y ≤ lam j ⬝ᵥ b} ⊆
          {y : Fin n → ℝ | (A *ᵥ y) i ≤ b i} := by
      intro y hy
      have hj₀ := hy.2 j₀
      simpa [lam, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply] using hj₀
    have hconv : Convex ℝ {y : Fin n → ℝ | (A *ᵥ y) i ≤ b i} := by
      intro u hu v hv a c ha hc hac
      simp only [Set.mem_ofPred_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      calc
        a * (A *ᵥ u) i + c * (A *ᵥ v) i ≤ a * b i + c * b i :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hc)
        _ = (a + c) * b i := by ring
        _ = b i := by rw [hac, one_mul]
    exact convexHull_min hsub hconv hz_mem
  · have hz0 := hz 0 (fun _ ↦ le_rfl)
    have hsub0 :
        {y ∈ nonnegIntPoints n |
          ∀ j : Fin k, ((0 : Fin k → Fin m → ℝ) j ᵥ* A) ⬝ᵥ y ≤
            (0 : Fin k → Fin m → ℝ) j ⬝ᵥ b} ⊆ {y : Fin n → ℝ | 0 ≤ y} :=
      fun _ hy ↦ (mem_nonnegIntPoints_iff.mp hy.1).1
    exact convexHull_min hsub0 (convex_Ici 0) hz0

/-! ### 2. Nonnegative support domain $\Lambda^+(D)$ reduction -/

/-- The nonnegative support domain $\Lambda^+(D) = \Lambda(D) \cap \mathbb{R}_+^n$ consisting of
coordinatewise nonnegative linear functionals in `supportDomain D`. -/
def nonnegSupportDomain {n : ℕ} (D : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  supportDomain D ∩ {f : Fin n → ℝ | 0 ≤ f}

/-- Definitional equality for `nonnegSupportDomain`. -/
theorem nonnegSupportDomain_def {n : ℕ} (D : Set (Fin n → ℝ)) :
    nonnegSupportDomain D = supportDomain D ∩ {f : Fin n → ℝ | 0 ≤ f} :=
  rfl

/-- Membership in `nonnegSupportDomain D` holds if and only if `f ∈ supportDomain D` and `0 ≤ f`. -/
@[simp, grind =]
theorem mem_nonnegSupportDomain_iff {n : ℕ} {D : Set (Fin n → ℝ)} {f : Fin n → ℝ} :
    f ∈ nonnegSupportDomain D ↔ f ∈ supportDomain D ∧ 0 ≤ f :=
  Iff.rfl

/-- The zero functional belongs to `nonnegSupportDomain D` for every subset `D` of `Fin n → ℝ`. -/
@[simp high]
theorem zero_mem_nonnegSupportDomain {n : ℕ} (D : Set (Fin n → ℝ)) :
    (0 : Fin n → ℝ) ∈ nonnegSupportDomain D :=
  mem_nonnegSupportDomain_iff.mpr ⟨zero_mem_supportDomain D, le_rfl⟩

private lemma posPartVec_mem_nonnegSupportDomain_and_supportSup_le {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : IsNonnegDownset D) (hD_ne : D.Nonempty)
    {f : Fin n → ℝ} (hf : f ∈ supportDomain D) :
    posPartVec f ∈ nonnegSupportDomain D ∧ supportSup D (posPartVec f) ≤ supportSup D f := by
  let β : ℝ := sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D)
  have hsup : supportSup D f = (β : EReal) := supportSup_eq_coe_sSup hD_ne hf
  have hvalid : ∀ x ∈ D, f ⬝ᵥ x ≤ β :=
    forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mpr ⟨hf, hsup.le⟩
  have hvalid_pos : ∀ x ∈ D, posPartVec f ⬝ᵥ x ≤ β :=
    posPartVec_dotProduct_le_of_isNonnegDownset hD hvalid
  obtain ⟨hf_pos, hle_pos⟩ :=
    forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mp hvalid_pos
  exact ⟨mem_nonnegSupportDomain_iff.mpr ⟨hf_pos, posPartVec_nonneg f⟩, hsup ▸ hle_pos⟩

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$ and `f ∈ supportDomain D`, the positive-part
vector `posPartVec f` belongs to `nonnegSupportDomain D`. -/
theorem IsNonnegDownset.posPartVec_mem_nonnegSupportDomain {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) {f : Fin n → ℝ} (hf : f ∈ supportDomain D) :
    posPartVec f ∈ nonnegSupportDomain D :=
  (posPartVec_mem_nonnegSupportDomain_and_supportSup_le hD hD_ne hf).1

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$ and `f ∈ supportDomain D`, the extended-real
support value of `posPartVec f` on `D` does not exceed that of `f`. -/
theorem IsNonnegDownset.supportSup_posPartVec_le {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) {f : Fin n → ℝ} (hf : f ∈ supportDomain D) :
    supportSup D (posPartVec f) ≤ supportSup D f :=
  (posPartVec_mem_nonnegSupportDomain_and_supportSup_le hD hD_ne hf).2

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$ and `f ∈ supportDomain D`, the real supremum
`sSup ((fun d ↦ posPartVec f ⬝ᵥ d) '' D)` does not exceed `sSup ((fun d ↦ f ⬝ᵥ d) '' D)`. -/
theorem IsNonnegDownset.sSup_posPartVec_dotProduct_le {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) {f : Fin n → ℝ} (hf : f ∈ supportDomain D) :
    sSup ((fun d : Fin n → ℝ ↦ posPartVec f ⬝ᵥ d) '' D) ≤
      sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) := by
  have hf_pos : posPartVec f ∈ supportDomain D :=
    (mem_nonnegSupportDomain_iff.mp (hD.posPartVec_mem_nonnegSupportDomain hD_ne hf)).1
  have hle := hD.supportSup_posPartVec_le hD_ne hf
  rwa [supportSup_eq_coe_sSup hD_ne hf_pos, supportSup_eq_coe_sSup hD_ne hf,
    EReal.coe_le_coe_iff] at hle

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$ and `f ∈ nonnegSupportDomain D`, the real
directional supremum `sSup ((fun d ↦ f ⬝ᵥ d) '' D)` is nonnegative. -/
theorem IsNonnegDownset.sSup_dotProduct_nonneg_of_mem_nonnegSupportDomain {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) {f : Fin n → ℝ}
    (hf : f ∈ nonnegSupportDomain D) :
    0 ≤ sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) := by
  have hbdd : BddAbove ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) :=
    (mem_supportDomain_iff_bddAbove hD_ne).mp (mem_nonnegSupportDomain_iff.mp hf).1
  exact le_csSup hbdd ⟨0, hD.zero_mem_of_nonempty hD_ne, dotProduct_zero f⟩

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$, the downset $k$-aggregation closure
`tildeAggregationClosure k D` is obtained by restricting support functionals from `supportDomain D`
to `nonnegSupportDomain D`. -/
theorem IsNonnegDownset.tildeAggregationClosure_eq_biInter_nonnegSupportDomain {n : ℕ} (k : ℕ)
    {D : Set (Fin n → ℝ)} (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) :
    tildeAggregationClosure k D =
      ⋂ (f : Fin k → Fin n → ℝ) (_ : ∀ j, f j ∈ nonnegSupportDomain D),
        convexHull ℝ
          {x ∈ nonnegIntPoints n |
            ∀ j : Fin k, f j ⬝ᵥ x ≤ sSup ((fun d : Fin n → ℝ ↦ f j ⬝ᵥ d) '' D)} := by
  rw [tildeAggregationClosure_eq_biInter_sSup_of_nonempty k hD_ne]
  ext z
  simp only [Set.mem_iInter]
  refine ⟨fun hz f hf ↦ hz f fun j ↦ (mem_nonnegSupportDomain_iff.mp (hf j)).1, fun hz f hf ↦ ?_⟩
  have hz_pos := hz (fun j ↦ posPartVec (f j))
    (fun j ↦ hD.posPartVec_mem_nonnegSupportDomain hD_ne (hf j))
  have hsub :
      {x ∈ nonnegIntPoints n |
        ∀ j : Fin k, posPartVec (f j) ⬝ᵥ x ≤
          sSup ((fun d : Fin n → ℝ ↦ posPartVec (f j) ⬝ᵥ d) '' D)} ⊆
        {x ∈ nonnegIntPoints n |
          ∀ j : Fin k, f j ⬝ᵥ x ≤ sSup ((fun d : Fin n → ℝ ↦ f j ⬝ᵥ d) '' D)} := by
    intro x hx
    refine ⟨hx.1, fun j ↦ ?_⟩
    calc
      f j ⬝ᵥ x ≤ posPartVec (f j) ⬝ᵥ x :=
        dotProduct_le_posPartVec_dotProduct_of_nonneg (f j) (mem_nonnegIntPoints_iff.mp hx.1).1
      _ ≤ sSup ((fun d : Fin n → ℝ ↦ posPartVec (f j) ⬝ᵥ d) '' D) := hx.2 j
      _ ≤ sSup ((fun d : Fin n → ℝ ↦ f j ⬝ᵥ d) '' D) :=
        hD.sSup_posPartVec_dotProduct_le hD_ne (hf j)
  exact convexHull_mono hsub hz_pos

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$, the infinite aggregation closure
`infAggregationClosure D` is obtained by restricting support inequalities from `supportDomain D` to
`nonnegSupportDomain D`. -/
theorem IsNonnegDownset.infAggregationClosure_eq_convexHull_nonnegSupportDomain {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) :
    infAggregationClosure D =
      convexHull ℝ
        {x ∈ nonnegIntPoints n |
          ∀ f ∈ nonnegSupportDomain D, f ⬝ᵥ x ≤ sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D)} := by
  rw [infAggregationClosure_eq_convexHull_sSup_of_nonempty hD_ne]
  congr 1
  ext x
  simp only [Set.mem_sep_iff]
  refine and_congr_right fun hxN ↦
    ⟨fun hx f hf ↦ hx f (mem_nonnegSupportDomain_iff.mp hf).1, fun hx f hf ↦ ?_⟩
  calc
    f ⬝ᵥ x ≤ posPartVec f ⬝ᵥ x :=
      dotProduct_le_posPartVec_dotProduct_of_nonneg f (mem_nonnegIntPoints_iff.mp hxN).1
    _ ≤ sSup ((fun d : Fin n → ℝ ↦ posPartVec f ⬝ᵥ d) '' D) :=
      hx (posPartVec f) (hD.posPartVec_mem_nonnegSupportDomain hD_ne hf)
    _ ≤ sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D) :=
      hD.sSup_posPartVec_dotProduct_le hD_ne hf

/-! ### 3. Empty-downset boundary behavior and downset aggregation polyhedrality -/

/-- For every `k ≥ 1`, the downset $k$-aggregation closure of the empty set in `Fin n → ℝ` is
empty because `supportSup ∅ 0 = ⊥`. -/
theorem tildeAggregationClosure_empty {n k : ℕ} (hk : 1 ≤ k) :
    tildeAggregationClosure k (∅ : Set (Fin n → ℝ)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx0 := mem_tildeAggregationClosure_iff.mp hx 0 fun _ ↦ zero_mem_supportDomain ∅
  have hemp :
      {y ∈ nonnegIntPoints n |
        ∀ j : Fin k, (((0 : Fin k → Fin n → ℝ) j ⬝ᵥ y : ℝ) : EReal) ≤
          supportSup ∅ ((0 : Fin k → Fin n → ℝ) j)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    have hj := hy.2 ⟨0, hk⟩
    simp only [Pi.zero_apply, zero_dotProduct, supportSup_empty] at hj
    exact not_le_of_gt (EReal.bot_lt_coe 0) hj
  rw [hemp, convexHull_empty] at hx0
  exact hx0

/-- For every `k ≥ 1`, `tildeAggregationClosure k ∅` is not a packing polyhedron. -/
theorem not_isPackingPolyhedron_tildeAggregationClosure_empty {n k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPackingPolyhedron (tildeAggregationClosure k (∅ : Set (Fin n → ℝ))) := by
  rw [tildeAggregationClosure_empty hk]
  exact not_isPackingPolyhedron_empty n

/-- The infinite aggregation closure of the empty set in `Fin n → ℝ` is empty because
`supportSup ∅ 0 = ⊥`. -/
theorem infAggregationClosure_empty (n : ℕ) :
    infAggregationClosure (∅ : Set (Fin n → ℝ)) = ∅ := by
  rw [infAggregationClosure_def]
  have hemp :
      {x ∈ nonnegIntPoints n |
        ∀ f ∈ supportDomain (∅ : Set (Fin n → ℝ)),
          ((f ⬝ᵥ x : ℝ) : EReal) ≤ supportSup ∅ f} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have h0 := hx.2 0 (zero_mem_supportDomain ∅)
    simp only [zero_dotProduct, supportSup_empty] at h0
    exact not_le_of_gt (EReal.bot_lt_coe 0) h0
  rw [hemp, convexHull_empty]

/-- For every `n : ℕ`, `infAggregationClosure ∅` in `Fin n → ℝ` is not a packing polyhedron. -/
theorem not_isPackingPolyhedron_infAggregationClosure_empty (n : ℕ) :
    ¬ IsPackingPolyhedron (infAggregationClosure (∅ : Set (Fin n → ℝ))) := by
  rw [infAggregationClosure_empty n]
  exact not_isPackingPolyhedron_empty n

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$ and any `k ≥ 1`, the downset $k$-aggregation
closure `tildeAggregationClosure k D` is a packing polyhedron. -/
theorem IsNonnegDownset.isPackingPolyhedron_tildeAggregationClosure {n k : ℕ}
    {D : Set (Fin n → ℝ)} (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) (hk : 1 ≤ k) :
    IsPackingPolyhedron (tildeAggregationClosure k D) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k =>
    rw [hD.tildeAggregationClosure_eq_biInter_nonnegSupportDomain (k + 1) hD_ne]
    exact isPackingPolyhedron_biInter_convexHull_nonnegIntPoints
      ⟨0, fun _ ↦ zero_mem_nonnegSupportDomain D⟩
      (fun f ↦ Matrix.of f)
      (fun f j ↦ sSup ((fun d : Fin n → ℝ ↦ f j ⬝ᵥ d) '' D))
      (fun f hf j l ↦ (mem_nonnegSupportDomain_iff.mp (hf j)).2 l)
      (fun f hf j ↦ hD.sSup_dotProduct_nonneg_of_mem_nonnegSupportDomain hD_ne (hf j))

/-- For any nonempty downset `D` of $\mathbb{R}_+^n$, the infinite aggregation closure
`infAggregationClosure D` is a packing polyhedron. -/
theorem IsNonnegDownset.isPackingPolyhedron_infAggregationClosure {n : ℕ}
    {D : Set (Fin n → ℝ)} (hD : IsNonnegDownset D) (hD_ne : D.Nonempty) :
    IsPackingPolyhedron (infAggregationClosure D) := by
  classical
  rw [hD.infAggregationClosure_eq_convexHull_nonnegSupportDomain hD_ne]
  let ι := {f : Fin n → ℝ // f ∈ nonnegSupportDomain D}
  let β : ι → ℝ := fun f ↦ sSup ((fun d : Fin n → ℝ ↦ f.1 ⬝ᵥ d) '' D)
  let S : ι → Set (Fin n → ℝ) := fun f ↦ {x ∈ nonnegIntPoints n | f.1 ⬝ᵥ x ≤ β f}
  have hf_nonneg (f : ι) : 0 ≤ f.1 := (mem_nonnegSupportDomain_iff.mp f.2).2
  have hβ_nonneg (f : ι) : 0 ≤ β f :=
    hD.sSup_dotProduct_nonneg_of_mem_nonnegSupportDomain hD_ne f.2
  have hS_pack (f : ι) : IsIntegerPackingSet (S f) := by
    refine isIntegerPackingSet_iff.mpr ⟨fun _ hx ↦ hx.1, fun x y hx hy hle ↦ ⟨hy, ?_⟩⟩
    calc
      f.1 ⬝ᵥ y ≤ f.1 ⬝ᵥ x :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hf_nonneg f i)
      _ ≤ β f := hx.2
  obtain ⟨B, hB⟩ := exists_finset_integerPackingSet_basis S hS_pack
  let e : B ≃ Fin B.card := B.equivFin
  let A_B : Matrix (Fin B.card) (Fin n) ℝ := Matrix.of fun i ↦ (e.symm i).1.1
  let b_B : Fin B.card → ℝ := fun i ↦ β (e.symm i).1
  let P_B : Set (Fin n → ℝ) := packingPolyhedronOf A_B b_B
  have hP_B : IsPackingPolyhedron P_B :=
    isPackingPolyhedron_packingPolyhedronOf
      (fun i j ↦ hf_nonneg (e.symm i).1 j) (fun i ↦ hβ_nonneg (e.symm i).1)
  have hInt_eq :
      {x ∈ nonnegIntPoints n |
        ∀ f ∈ nonnegSupportDomain D, f ⬝ᵥ x ≤ sSup ((fun d : Fin n → ℝ ↦ f ⬝ᵥ d) '' D)} =
        P_B ∩ intPoints (Fin n) := by
    ext x
    rw [Set.mem_sep_iff, Set.mem_inter_iff, mem_packingPolyhedronOf_iff, mem_nonnegIntPoints_iff,
      Pi.le_def]
    constructor
    · rintro ⟨⟨hx0, hxZ⟩, hx_all⟩
      refine ⟨⟨fun i ↦ ?_, hx0⟩, hxZ⟩
      exact hx_all (e.symm i).1.1 (e.symm i).1.2
    · rintro ⟨⟨hAx, hx0⟩, hxZ⟩
      have hxN : x ∈ nonnegIntPoints n := mem_nonnegIntPoints_iff.mpr ⟨hx0, hxZ⟩
      refine ⟨⟨hx0, hxZ⟩, fun f hf ↦ ?_⟩
      obtain ⟨g, hgB, hsub⟩ := hB ⟨f, hf⟩
      let idx : Fin B.card := e ⟨g, hgB⟩
      have hg_le : g.1 ⬝ᵥ x ≤ β g := by
        have hidx : (A_B *ᵥ x) idx ≤ b_B idx := hAx idx
        simpa [A_B, b_B, idx, Matrix.mulVec] using hidx
      exact (hsub ⟨hxN, hg_le⟩).2
  rw [hInt_eq, ← integerHull_def]
  exact hP_B.integerHull

/-! ### 4. Concrete two-dimensional intended-domain benchmarks -/

private lemma convex_sum_le_one_fin_two : Convex ℝ {y : Fin 2 → ℝ | y 0 + y 1 ≤ 1} := by
  intro u hu v hv a c ha hc hac
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
  calc
    (a * u 0 + c * v 0) + (a * u 1 + c * v 1) = a * (u 0 + u 1) + c * (v 0 + v 1) := by ring
    _ ≤ a * 1 + c * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hc)
    _ = 1 := by linarith

private lemma sum_le_one_of_nonnegIntPoints_two_mul_le_three {y : Fin 2 → ℝ}
    (hy : y ∈ nonnegIntPoints 2) (hle : 2 * y 0 + 2 * y 1 ≤ 3) :
    y 0 + y 1 ≤ 1 := by
  obtain ⟨z, rfl⟩ := mem_nonnegIntPoints_iff_exists_nat.mp hy
  have hcast : ((2 * (z 0 + z 1) : ℕ) : ℝ) ≤ (3 : ℕ) := by
    push_cast
    linarith
  have hnat : 2 * (z 0 + z 1) ≤ 3 := Nat.cast_le.mp hcast
  have hz_le : z 0 + z 1 ≤ 1 := by omega
  have hreal : ((z 0 + z 1 : ℕ) : ℝ) ≤ (1 : ℕ) := Nat.cast_le.mpr hz_le
  push_cast at hreal
  exact hreal

/-- In $\mathbb{R}^2$, the fractional packing polyhedron
$P = \{x \in \mathbb{R}^2 \mid 2 x_0 + 2 x_1 \le 3,\; x \ge 0\}$ contains $(3/4, 3/4)$ while its
$1$-aggregation closure is a strictly smaller packing polyhedron excluding $(3/4, 3/4)$. -/
theorem exists_fractional_packingPolyhedron_strict_aggregationClosure :
    ∃ P : Set (Fin 2 → ℝ),
      IsPackingPolyhedron P ∧
        packingAggregationClosure 1 P ⊂ P ∧
        (fun _ : Fin 2 ↦ (3 / 4 : ℝ)) ∈ P ∧
        (fun _ : Fin 2 ↦ (3 / 4 : ℝ)) ∉ packingAggregationClosure 1 P ∧
        IsPackingPolyhedron (packingAggregationClosure 1 P) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ (3 : ℝ)
  let P : Set (Fin 2 → ℝ) := packingPolyhedronOf A b
  let x₀ : Fin 2 → ℝ := fun _ ↦ (3 / 4 : ℝ)
  have hA : ∀ i j, 0 ≤ A i j := fun _ _ ↦ by norm_num [A]
  have hb : 0 ≤ b := fun _ ↦ by norm_num [b]
  have hP : IsPackingPolyhedron P := isPackingPolyhedron_packingPolyhedronOf hA hb
  have hx₀P : x₀ ∈ P := by
    rw [mem_packingPolyhedronOf_iff]
    refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num [x₀]⟩
    norm_num [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx₀_not : x₀ ∉ packingAggregationClosure 1 P := by
    rw [packingAggregationClosure_eq_matrixAggregationClosure hA hb,
      mem_matrixAggregationClosure_iff]
    intro hx₀_mem
    have hmem := hx₀_mem (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    have hsub :
        {y ∈ nonnegIntPoints 2 |
          ∀ j : Fin 1, ((fun _ : Fin 1 ↦ (1 : ℝ)) ᵥ* A) ⬝ᵥ y ≤ (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ b} ⊆
          {y : Fin 2 → ℝ | y 0 + y 1 ≤ 1} := by
      intro y hy
      apply sum_le_one_of_nonnegIntPoints_two_mul_le_three hy.1
      have hy0 := hy.2 0
      simpa [A, b, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hy0
    have hx₀_le : x₀ 0 + x₀ 1 ≤ 1 :=
      convexHull_min hsub convex_sum_le_one_fin_two hmem
    norm_num [x₀] at hx₀_le
  refine ⟨P, hP, ?_, hx₀P, hx₀_not, hP.isPackingPolyhedron_packingAggregationClosure le_rfl⟩
  exact ⟨hP.packingAggregationClosure_subset le_rfl, fun hsup ↦ hx₀_not (hsup hx₀P)⟩

/-- In $\mathbb{R}^2$, the half-open simplex
$D = \{x \in \mathbb{R}^2 \mid 0 \le x \land x_0 + x_1 < 3/2\}$ is a nonempty downset of
$\mathbb{R}_+^2$ that is not a convex polyhedron, whereas both `tildeAggregationClosure 1 D` and
`infAggregationClosure D` are packing polyhedra and `tildeAggregationClosure 1 D` excludes the
fractional boundary point $(3/4, 3/4)$. -/
theorem exists_nonPolyhedral_isNonnegDownset_packingPolyhedron_closures :
    ∃ D : Set (Fin 2 → ℝ),
      D.Nonempty ∧
        IsNonnegDownset D ∧
        ¬ TauCeti.IsConvexPolyhedron D ∧
        IsPackingPolyhedron (tildeAggregationClosure 1 D) ∧
        IsPackingPolyhedron (infAggregationClosure D) ∧
        (fun _ : Fin 2 ↦ (3 / 4 : ℝ)) ∉ tildeAggregationClosure 1 D := by
  let D : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 0 ≤ x ∧ x 0 + x 1 < 3 / 2}
  let x₀ : Fin 2 → ℝ := fun _ ↦ (3 / 4 : ℝ)
  have hD_ne : D.Nonempty := ⟨0, le_rfl, by norm_num⟩
  have hD : IsNonnegDownset D := by
    refine isNonnegDownset_iff.mpr ⟨fun _ hx ↦ hx.1, fun x y hx hy0 hle ↦ ⟨hy0, ?_⟩⟩
    have h0 : y 0 ≤ x 0 := hle 0
    have h1 : y 1 ≤ x 1 := hle 1
    linarith [hx.2]
  have hnot_poly : ¬ TauCeti.IsConvexPolyhedron D := by
    intro hpoly
    have hx₀_cl : x₀ ∈ closure D := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
      have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      let y : Fin 2 → ℝ := fun _ ↦ 3 / 4 - δ
      refine ⟨y, ⟨fun _ ↦ by dsimp [y]; linarith, by dsimp [y]; linarith⟩, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq, show x₀ i - y i = δ by dsimp [x₀, y]; ring, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    rw [hpoly.isClosed.closure_eq] at hx₀_cl
    have hx₀_lt : (3 / 4 : ℝ) + 3 / 4 < 3 / 2 := hx₀_cl.2
    norm_num at hx₀_lt
  have hx₀_not : x₀ ∉ tildeAggregationClosure 1 D := by
    rw [mem_tildeAggregationClosure_iff]
    intro hx₀_mem
    let f₁ : Fin 2 → ℝ := fun _ ↦ 1
    have hf₁_valid : ∀ d ∈ D, f₁ ⬝ᵥ d ≤ 3 / 2 := by
      intro d hd
      simpa [f₁, dotProduct, Fin.sum_univ_two] using hd.2.le
    obtain ⟨hf₁_dom, hf₁_sup⟩ :=
      forall_dotProduct_le_iff_mem_supportDomain_and_supportSup_le.mp hf₁_valid
    have hmem := hx₀_mem (fun _ ↦ f₁) (fun _ ↦ hf₁_dom)
    have hsub :
        {y ∈ nonnegIntPoints 2 |
          ∀ j : Fin 1, (((fun _ : Fin 1 ↦ f₁) j ⬝ᵥ y : ℝ) : EReal) ≤
            supportSup D ((fun _ : Fin 1 ↦ f₁) j)} ⊆
          {y : Fin 2 → ℝ | y 0 + y 1 ≤ 1} := by
      intro y hy
      apply sum_le_one_of_nonnegIntPoints_two_mul_le_three hy.1
      have hy_ereal : ((f₁ ⬝ᵥ y : ℝ) : EReal) ≤ ((3 / 2 : ℝ) : EReal) := (hy.2 0).trans hf₁_sup
      have hy_real : y 0 + y 1 ≤ 3 / 2 := by
        simpa [f₁, dotProduct, Fin.sum_univ_two] using EReal.coe_le_coe_iff.mp hy_ereal
      linarith
    have hx₀_le : x₀ 0 + x₀ 1 ≤ 1 :=
      convexHull_min hsub convex_sum_le_one_fin_two hmem
    norm_num [x₀] at hx₀_le
  exact ⟨D, hD_ne, hD, hnot_poly, hD.isPackingPolyhedron_tildeAggregationClosure hD_ne le_rfl,
    hD.isPackingPolyhedron_infAggregationClosure hD_ne, hx₀_not⟩

end Papers.arxiv_1911_12841
