module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gonda, Robert W. Spekkens, "Monotones
   in General Resource Theories", arXiv:1912.07085 (v3), https://arxiv.org/abs/1912.07085, DOI:
   https://doi.org/10.32408/compositionality-5-7. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1912_07085.Distinguishability
public import Papers.arxiv_1912_07085.YieldAndCost

/-!
# Convex Alignment, Resource Weight and Robustness, and General Monotone Translation

Formalization of Sections 4.2.5 and 4.3 (`sections/Translating_Monotones.tex`, lines 826–1233) of
Gonda and Spekkens, *Monotones in General Resource Theories* (`arXiv:1912.07085v3`), under
standard Lean axioms:

1. **Convex-linear resource theories and convex alignment (Section 4.2.5)**:
   - Convex-linear combination predicate `IsConvexLinearComb` on a convex subset `R : Set V` of a
     real vector space `V`.
   - Convex alignment `cva : R → R → R → EReal` (Definition 54, Eq. (95)) and proof that `cva` is a
     `3`-contraction (`cva_isThreeContraction`, Lemma 55, Eq. (96)).
   - Resource weight `resourceWeight` ($M_{\mathrm{w}}$), resource robustness `resourceRobustness`
     ($M_{\mathrm{rob}}$), free robustness `freeRobustness` ($M_{\mathrm{f.rob}}$), and resource
     non-convexity `resourceNonConvexity` ($M_{\mathrm{nc}}$) derived from `cva` via
     `coordPreimageOn` (Theorem 53; Eqs. (98)–(101)), together with their explicit convex-mixture
     infimum formulas, monotonicity theorems, and behavior on free and non-convex resources.
2. **General ways of translating monotones between resource theories (Section 4.3)**:
   - Sufficient conditions for mediating maps into `EnhSet` (`mediatingEnh_of_down_commute`,
     Lemma 56, Eq. (102); `mediatingEnh_of_comb_eq` and `mediatingEnh_of_comb_subset`,
     Lemma 56', Eqs. (104a)–(105b)), illustrated on `augSet` (Example 41', Eq. (108)) and `copyPow`
     (Example 40', Eq. (110)).
   - Sufficient fiber condition for mediating maps into `DegSet` (`mediatingDeg_of_fiber`,
     Lemma 57, Eqs. (111a)–(111c)), satisfied by coordinate projections `coordProj`.
   - Intersection with upward/downward closed sets (`mediatingEnh_inter_upwardClosed`,
     `mediatingDeg_inter_downwardClosed`, Lemma 58, Eqs. (115)–(116)) via the removing-arrows
     closure identities (`removingArrows_down_up_down`, `removingArrows_up_down_up`, Lemma 59,
     Eqs. (119a)–(119b)).
   - General translation corollary (`translateMonotone_enh`, `translateMonotone_deg`, Corollary 60,
     Eqs. (120)–(121)) and non-commutativity counterexample for Remark 61 (Eq. (122)).

## Source correspondence

- `sections/Translating_Monotones.tex`:
  - Section 4.2.5, Definition 54 (Eq. (95)), Lemma 55 (Eq. (96)):
    `IsConvexLinearComb`, `cva`, `cvaTuple`, `cva_isThreeContraction`
  - Resource weight, resource robustness, free robustness, resource non-convexity (Eqs. (98)–(101)):
    `resourceWeight`, `resourceWeight_eq_sInf_cva`, `resourceWeight_eq_sInf_lam`,
    `resourceWeight_resourceMonotone`, `resourceRobustness`, `resourceRobustness_eq_sInf_cva`,
    `resourceRobustness_eq_sInf_lam`, `resourceRobustness_resourceMonotone`, `freeRobustness`,
    `freeRobustness_eq_sInf_cva`, `freeRobustness_eq_sInf_lam`, `freeRobustness_resourceMonotone`,
    `resourceNonConvexity`, `resourceNonConvexity_eq_sInf_cva`, `resourceNonConvexity_eq_sInf_lam`,
    `resourceNonConvexity_resourceMonotone`, `resourceNonConvexity_eq_zero_of_mem_free`,
    `resourceNonConvexity_eq_one_of_not_mem_convexHull`,
    `resourceNonConvexity_eq_one_of_convex_not_mem_free`
  - Lemma 56 (Eq. (102)): `mediatingEnh_of_down_commute`
  - Lemma 56' (Eqs. (104a)–(105b)), Examples 41' and 40' (Eqs. (108), (110)):
    `mediatingEnh_of_comb_eq`, `mediatingEnh_of_comb_subset`, `augSet_down_commute`,
    `copyPow_comb_subset`
  - Lemma 57 (Eqs. (111a)–(111c)): `mediatingDeg_of_fiber`, `coordProj_satisfies_mediatingDeg`
  - Lemma 58 (Eqs. (115)–(116)), Lemma 59 (Eqs. (119a)–(119b)):
    `mediatingEnh_inter_upwardClosed`, `mediatingDeg_inter_downwardClosed`,
    `removingArrows_down_up_down`, `removingArrows_up_down_up`
  - Corollary 60 (Eqs. (120)–(121)), Remark 61 (Eq. (122)): `translateMonotone_enh`,
    `translateMonotone_deg`, `noncommuting_cost_translate_counterexample`

## Formalization Notes

- Resource non-convexity convex-mixture formula (`sections/Translating_Monotones.tex`, Eq. (101),
  lines 923–932): when `r` lies outside `convexHull ℝ R_free`, the set of weights
  `{λ ∈ [0, 1] | r ∈ λ R_free + (1 - λ) R_free}` in the second equality of Eq. (101) is empty
  (`sInf ∅ = ⊤` in `EReal`), whereas the `cva` definition (first equality of Eq. (101)) and line
  932 specify `M_nc(r) = 1`. Repaired via `insert (1 : EReal)` in `resourceNonConvexity_eq_sInf_lam`
  and witnessed on a convex-linear resource theory by
  `counterexample_resourceNonConvexity_sInf_lam_outside_convexHull`.
-/

public section

open Order Set

namespace Papers.arxiv_1912_07085

/-! ### Section 4.2.5: Convex Alignment, Resource Weight, and Robustness -/

section ConvexAlignment

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {R : Set V}

/-- A deterministic universally combinable resource theory on a convex subset `R` of a real
vector space has **convex-linear combination** (Section 4.2.5) when
`detMul hDet` preserves binary convex combinations. -/
def IsConvexLinearComb (hR : Convex ℝ R) (RT : UniversallyCombinableResourceTheory R)
    (hDet : RT.IsDeterministicComb) : Prop :=
  ∀ (s t u : R) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1),
    (RT.detMul hDet ⟨lam • s.1 + (1 - lam) • t.1,
      hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ u).1 =
      lam • (RT.detMul hDet s u).1 + (1 - lam) • (RT.detMul hDet t u).1

/-- By commutativity of `detMul`, `IsConvexLinearComb` also preserves convex combinations in the
second argument. -/
theorem IsConvexLinearComb.right {hR : Convex ℝ R} {RT : UniversallyCombinableResourceTheory R}
    {hDet : RT.IsDeterministicComb} (hLin : IsConvexLinearComb hR RT hDet)
    (u s t : R) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (RT.detMul hDet u ⟨lam • s.1 + (1 - lam) • t.1,
      hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩).1 =
      lam • (RT.detMul hDet u s).1 + (1 - lam) • (RT.detMul hDet u t).1 := by
  rw [RT.detMul_comm hDet u, RT.detMul_comm hDet u s, RT.detMul_comm hDet u t]
  exact hLin s t u lam h0 h1

/-- **Convex alignment** (Definition 54, Eq. (95)): `cva r s t` is the minimal `λ ∈ [0, 1]` such
that `r = λ • s + (1 - λ) • t`, and `1` if no such `λ ∈ [0, 1]` exists. When `s ≠ t`, `λ` is
unique; when `r = t = s`, taking `λ = 0` yields `0`. -/
noncomputable def cva (r s t : R) : EReal :=
  sInf (insert (1 : EReal)
    ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal))

/-- `0 ≤ cva r s t` for all `r, s, t : R`. -/
theorem cva_nonneg (r s t : R) : (0 : EReal) ≤ cva r s t := by
  refine le_sInf fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | ⟨lam, h0, _, _, rfl⟩
  · exact zero_le_one
  · exact EReal.coe_nonneg.mpr h0

/-- `cva r s t ≤ 1` for all `r, s, t : R`. -/
theorem cva_le_one (r s t : R) : cva r s t ≤ (1 : EReal) :=
  sInf_le (mem_insert (1 : EReal) _)

/-- Upper bound `cva r s t ≤ (lam : EReal)` whenever `lam ∈ [0, 1]` witnesses
`r = lam • s + (1 - lam) • t`. -/
theorem cva_le_of_eq_mix {r s t : R} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hmix : r.1 = lam • s.1 + (1 - lam) • t.1) :
    cva r s t ≤ (lam : EReal) :=
  sInf_le (mem_insert_of_mem _ ⟨lam, h0, h1, hmix, rfl⟩)

/-- `cva r s r = 0` for all `r, s : R` (taking `λ = 0`). -/
@[simp]
theorem cva_self_right (s r : R) : cva r s r = 0 := by
  apply le_antisymm _ (cva_nonneg r s r)
  have h0 : cva r s r ≤ ((0 : ℝ) : EReal) :=
    cva_le_of_eq_mix le_rfl zero_le_one (by simp)
  simpa using h0

/-- When `s ≠ t` and `r = lam • s + (1 - lam) • t` with `lam ∈ [0, 1]`, `cva r s t = lam`. -/
theorem cva_eq_coe_of_ne {r s t : R} (hst : s ≠ t) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hmix : r.1 = lam • s.1 + (1 - lam) • t.1) :
    cva r s t = (lam : EReal) := by
  apply le_antisymm (cva_le_of_eq_mix h0 h1 hmix)
  refine le_sInf fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | ⟨lam', _, _, hmix', rfl⟩
  · exact EReal.coe_le_coe_iff.mpr h1
  · have hdiff : (lam - lam') • (s.1 - t.1) = 0 := by
      calc (lam - lam') • (s.1 - t.1)
          = (lam • s.1 + (1 - lam) • t.1) - (lam' • s.1 + (1 - lam') • t.1) := by
              module
        _ = r.1 - r.1 := by rw [← hmix, ← hmix']
        _ = 0 := sub_self r.1
    have hst' : s.1 - t.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hst)
    have hlam : lam = lam' := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hst')
    rw [hlam]

/-- When no `lam ∈ [0, 1]` expresses `r` as `lam • s + (1 - lam) • t`, `cva r s t = 1`. -/
theorem cva_eq_one_of_not_exists {r s t : R}
    (hno : ¬ ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ r.1 = lam • s.1 + (1 - lam) • t.1) :
    cva r s t = 1 := by
  apply le_antisymm (cva_le_one r s t)
  refine le_sInf fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | ⟨lam, h0, h1, hmix, _⟩
  · exact le_rfl
  · exact False.elim (hno ⟨lam, h0, h1, hmix⟩)

/-- `cva` packaged on `3`-tuples `Fin 3 → R`. -/
noncomputable def cvaTuple (x : Fin 3 → R) : EReal :=
  cva (x 0) (x 1) (x 2)

@[simp]
theorem cvaTuple_apply (x : Fin 3 → R) : cvaTuple x = cva (x 0) (x 1) (x 2) := by rfl

/-- **Lemma 55** (Eq. (96)): in a convex-linear resource theory, convex alignment `cva` is a
`3`-contraction. -/
theorem cva_isThreeContraction {hR : Convex ℝ R} {RT : UniversallyCombinableResourceTheory R}
    {hDet : RT.IsDeterministicComb} (hLin : IsConvexLinearComb hR RT hDet) :
    RT.IsKContraction hDet 3 (by decide) cvaTuple := by
  rw [RT.isKContraction_iff hDet 3 (by decide) cvaTuple]
  intro x u
  dsimp only [cvaTuple]
  refine le_sInf fun z hz ↦ ?_
  rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, hmix, rfl⟩
  · exact cva_le_one _ _ _
  · refine cva_le_of_eq_mix h0 h1 ?_
    have hmul := hLin.right u (x 1) (x 2) lam h0 h1
    have harg : (⟨lam • (x 1).1 + (1 - lam) • (x 2).1,
        hR (x 1).2 (x 2).2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) = x 0 :=
      Subtype.ext hmix.symm
    rw [harg] at hmul
    exact hmul

end ConvexAlignment

namespace UniversallyCombinableResourceTheory

section TupleBoxHelpers

variable {α : Type*} (RT : UniversallyCombinableResourceTheory α)

/-- Helper predicate defining the `3`-tuple downward closed domains for `M_w`, `M_rob`,
`M_f.rob`, and `M_nc`. -/
private def tupleBox (S₀ S₁ S₂ : Set α) : Set (Fin 3 → α) :=
  {x : Fin 3 → α | ∀ i : Fin 3, x i ∈ (![S₀, S₁, S₂] : Fin 3 → Set α) i}

private lemma tupleBox_isDownwardClosed (hDet : RT.IsDeterministicComb) {S₀ S₁ S₂ : Set α}
    (h₀ : RT.IsDownwardClosed S₀) (h₁ : RT.IsDownwardClosed S₁) (h₂ : RT.IsDownwardClosed S₂) :
    (RT.constrainedDistinguishabilityRT hDet 3 (by decide)).IsDownwardClosed
      (tupleBox S₀ S₁ S₂) := by
  refine RT.isDownwardClosed_pi_constrained hDet 3 (by decide) fun ⟨i, hi⟩ ↦ ?_
  match i, hi with
  | 0, _ => exact h₀
  | 1, _ => exact h₁
  | 2, _ => exact h₂

private lemma isDownwardClosed_univ : RT.IsDownwardClosed (univ : Set α) := by
  rw [RT.isDownwardClosed_iff_isLowerSet]
  exact fun _ _ _ _ ↦ ⟨_, trivial, rfl⟩

private lemma isDownwardClosed_free : RT.IsDownwardClosed RT.free :=
  (RT.isDownwardClosed_iff_comb_free_eq RT.free).mpr RT.comb_free_eq_self

/-- Any element `r : α` witnesses nonemptiness of `RT.free` via `r ∈ RT.comb RT.neutral {r}` and
`RT.neutral ⊆ RT.free`. -/
theorem free_nonempty_of_elem (r : α) : RT.free.Nonempty := by
  have hr : r ∈ RT.comb RT.neutral {r} := by
    rw [RT.neutral_comb]
    exact mem_singleton r
  rcases RT.mem_comb_iff.mp hr with ⟨e, he, _, _, _⟩
  exact ⟨e, RT.neutral_subset_free he⟩

end TupleBoxHelpers

section WeightAndRobustness

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {R : Set V}
  (RT : UniversallyCombinableResourceTheory R)

/-- **Resource weight** (Section 4.2.5, Eq. (98)):
`M_w(r) = inf { cva(r, s, t) | s ∈ R, t ∈ R_free }`, obtained from `cva` via `Π_1⁻¹` and
`W_dc = R × R × R_free`. -/
noncomputable def resourceWeight (r : R) : EReal :=
  sInf (cvaTuple '' coordPreimageOn 3 0 (tupleBox univ univ RT.free) r)

/-- Explicit `cva`-infimum formula for `resourceWeight` (Eq. (98), first equality). -/
theorem resourceWeight_eq_sInf_cva (r : R) :
    RT.resourceWeight r =
      sInf ({x : EReal | ∃ s : R, ∃ t ∈ RT.free, x = cva r s t} : Set EReal) := by
  unfold resourceWeight
  congr 1
  ext x
  simp only [mem_image, mem_coordPreimageOn_iff, tupleBox, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hybox⟩, rfl⟩
    have hy2 : y 2 ∈ RT.free := hybox 2
    exact ⟨y 1, y 2, hy2, by simp [cvaTuple, hy0]⟩
  · rintro ⟨s, t, ht, rfl⟩
    refine ⟨![r, s, t], ⟨rfl, fun ⟨i, hi⟩ ↦ ?_⟩, rfl⟩
    match i, hi with
    | 0, _ => exact trivial
    | 1, _ => exact trivial
    | 2, _ => exact ht

/-- Explicit convex-mixture infimum formula for `resourceWeight` (Eq. (98), second equality). -/
theorem resourceWeight_eq_sInf_lam (r : R) :
    RT.resourceWeight r = sInf
      ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ s : R, ∃ t ∈ RT.free,
        r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal) := by
  rw [RT.resourceWeight_eq_sInf_cva]
  let A : Set EReal := {x : EReal | ∃ s : R, ∃ t ∈ RT.free, x = cva r s t}
  let B : Set EReal := {x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ s : R, ∃ t ∈ RT.free,
    r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)}
  change sInf A = sInf B
  apply le_antisymm
  · refine le_sInf fun z hz ↦ ?_
    rcases hz with ⟨lam, h0, h1, s, t, ht, hmix, rfl⟩
    exact (sInf_le (s := A) ⟨s, t, ht, rfl⟩).trans (cva_le_of_eq_mix h0 h1 hmix)
  · refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨s, t, ht, rfl⟩
    refine le_sInf fun z hz ↦ ?_
    rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, hmix, rfl⟩
    · obtain ⟨t₀, ht₀⟩ := RT.free_nonempty_of_elem r
      exact sInf_le (s := B) ⟨1, zero_le_one, le_rfl, r, t₀, ht₀, by simp, by norm_num⟩
    · exact sInf_le (s := B) ⟨lam, h0, h1, s, t, ht, hmix, rfl⟩

/-- **Monotonicity of resource weight (Section 4.2.5)**: `M_w` is a
resource monotone in any convex-linear resource theory. -/
theorem resourceWeight_resourceMonotone {hR : Convex ℝ R} {hDet : RT.IsDeterministicComb}
    (hLin : IsConvexLinearComb hR RT hDet) :
    RT.ResourceMonotone RT.resourceWeight :=
  RT.resourceMonotone_sInf_coordPreimageOn_index hDet 3 (by decide) 0 (cva_isThreeContraction hLin)
    (RT.tupleBox_isDownwardClosed hDet RT.isDownwardClosed_univ RT.isDownwardClosed_univ
      RT.isDownwardClosed_free)

/-- **Resource robustness** (Section 4.2.5, Eq. (99)):
`M_rob(t) = inf { cva(r, s, t) | r ∈ R_free, s ∈ R }`, obtained from `cva` via `Π_3⁻¹` and
`W_dc = R_free × R × R`. -/
noncomputable def resourceRobustness (t : R) : EReal :=
  sInf (cvaTuple '' coordPreimageOn 3 2 (tupleBox RT.free univ univ) t)

/-- Explicit `cva`-infimum formula for `resourceRobustness` (Eq. (99), first equality). -/
theorem resourceRobustness_eq_sInf_cva (t : R) :
    RT.resourceRobustness t =
      sInf ({x : EReal | ∃ r ∈ RT.free, ∃ s : R, x = cva r s t} : Set EReal) := by
  unfold resourceRobustness
  congr 1
  ext x
  simp only [mem_image, mem_coordPreimageOn_iff, tupleBox, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy2, hybox⟩, rfl⟩
    have hy0 : y 0 ∈ RT.free := hybox 0
    exact ⟨y 0, hy0, y 1, by simp [cvaTuple, hy2]⟩
  · rintro ⟨r, hr, s, rfl⟩
    refine ⟨![r, s, t], ⟨rfl, fun ⟨i, hi⟩ ↦ ?_⟩, rfl⟩
    match i, hi with
    | 0, _ => exact hr
    | 1, _ => exact trivial
    | 2, _ => exact trivial

/-- Explicit convex-mixture infimum formula for `resourceRobustness` (Eq. (99), second equality). -/
theorem resourceRobustness_eq_sInf_lam (hR : Convex ℝ R) (t : R) :
    RT.resourceRobustness t = sInf
      ({x : EReal | ∃ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1), ∃ s : R,
        (⟨lam • s.1 + (1 - lam) • t.1,
          hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) ∈ RT.free ∧
        x = (lam : EReal)} : Set EReal) := by
  rw [RT.resourceRobustness_eq_sInf_cva]
  let A : Set EReal := {x : EReal | ∃ r ∈ RT.free, ∃ s : R, x = cva r s t}
  let B : Set EReal := {x : EReal | ∃ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1), ∃ s : R,
    (⟨lam • s.1 + (1 - lam) • t.1,
      hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) ∈ RT.free ∧
    x = (lam : EReal)}
  change sInf A = sInf B
  apply le_antisymm
  · refine le_sInf fun z hz ↦ ?_
    rcases hz with ⟨lam, h0, h1, s, hrFree, rfl⟩
    let r : R := ⟨lam • s.1 + (1 - lam) • t.1,
      hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩
    exact (sInf_le (s := A) ⟨r, hrFree, s, rfl⟩).trans (cva_le_of_eq_mix (r := r) h0 h1 rfl)
  · refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨r, hr, s, rfl⟩
    refine le_sInf fun z hz ↦ ?_
    rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, hmix, rfl⟩
    · obtain ⟨e₀, he₀⟩ := RT.free_nonempty_of_elem t
      have heEq : (⟨(1 : ℝ) • e₀.1 + (1 - 1) • t.1,
          hR e₀.2 t.2 zero_le_one (sub_nonneg.mpr le_rfl) (add_sub_cancel 1 1)⟩ : R) = e₀ :=
        Subtype.ext (by simp)
      exact sInf_le (s := B) ⟨1, zero_le_one, le_rfl, e₀, heEq.symm ▸ he₀, by norm_num⟩
    · have hr' : (⟨lam • s.1 + (1 - lam) • t.1,
          hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) = r :=
        Subtype.ext hmix.symm
      exact sInf_le (s := B) ⟨lam, h0, h1, s, hr'.symm ▸ hr, rfl⟩

/-- **Monotonicity of resource robustness (Section 4.2.5)**: `M_rob` is a
resource monotone in any convex-linear resource theory. -/
theorem resourceRobustness_resourceMonotone {hR : Convex ℝ R} {hDet : RT.IsDeterministicComb}
    (hLin : IsConvexLinearComb hR RT hDet) :
    RT.ResourceMonotone RT.resourceRobustness :=
  RT.resourceMonotone_sInf_coordPreimageOn_index hDet 3 (by decide) 2 (cva_isThreeContraction hLin)
    (RT.tupleBox_isDownwardClosed hDet RT.isDownwardClosed_free RT.isDownwardClosed_univ
      RT.isDownwardClosed_univ)

/-- **Free robustness (Section 4.2.5, Eq. (100))**:
`M_f.rob(t) = inf { cva(r, s, t) | r ∈ R_free, s ∈ R_free }`, obtained from `cva` via `Π_3⁻¹`
and `W_dc = R_free × R_free × R`. -/
noncomputable def freeRobustness (t : R) : EReal :=
  sInf (cvaTuple '' coordPreimageOn 3 2 (tupleBox RT.free RT.free univ) t)

/-- Explicit `cva`-infimum formula for `freeRobustness` (Eq. (100), first equality). -/
theorem freeRobustness_eq_sInf_cva (t : R) :
    RT.freeRobustness t =
      sInf ({x : EReal | ∃ r ∈ RT.free, ∃ s ∈ RT.free, x = cva r s t} : Set EReal) := by
  unfold freeRobustness
  congr 1
  ext x
  simp only [mem_image, mem_coordPreimageOn_iff, tupleBox, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy2, hybox⟩, rfl⟩
    exact ⟨y 0, hybox 0, y 1, hybox 1, by simp [cvaTuple, hy2]⟩
  · rintro ⟨r, hr, s, hs, rfl⟩
    refine ⟨![r, s, t], ⟨rfl, fun ⟨i, hi⟩ ↦ ?_⟩, rfl⟩
    match i, hi with
    | 0, _ => exact hr
    | 1, _ => exact hs
    | 2, _ => exact trivial

/-- Explicit convex-mixture infimum formula for `freeRobustness` (Eq. (100), second equality). -/
theorem freeRobustness_eq_sInf_lam (hR : Convex ℝ R) (t : R) :
    RT.freeRobustness t = sInf
      ({x : EReal | ∃ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1), ∃ s ∈ RT.free,
        (⟨lam • s.1 + (1 - lam) • t.1,
          hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) ∈ RT.free ∧
        x = (lam : EReal)} : Set EReal) := by
  rw [RT.freeRobustness_eq_sInf_cva]
  let A : Set EReal := {x : EReal | ∃ r ∈ RT.free, ∃ s ∈ RT.free, x = cva r s t}
  let B : Set EReal := {x : EReal | ∃ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1), ∃ s ∈ RT.free,
    (⟨lam • s.1 + (1 - lam) • t.1,
      hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) ∈ RT.free ∧
    x = (lam : EReal)}
  change sInf A = sInf B
  apply le_antisymm
  · refine le_sInf fun z hz ↦ ?_
    rcases hz with ⟨lam, h0, h1, s, hs, hrFree, rfl⟩
    let r : R := ⟨lam • s.1 + (1 - lam) • t.1,
      hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩
    exact (sInf_le (s := A) ⟨r, hrFree, s, hs, rfl⟩).trans (cva_le_of_eq_mix (r := r) h0 h1 rfl)
  · refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨r, hr, s, hs, rfl⟩
    refine le_sInf fun z hz ↦ ?_
    rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, hmix, rfl⟩
    · obtain ⟨e₀, he₀⟩ := RT.free_nonempty_of_elem t
      have heEq : (⟨(1 : ℝ) • e₀.1 + (1 - 1) • t.1,
          hR e₀.2 t.2 zero_le_one (sub_nonneg.mpr le_rfl) (add_sub_cancel 1 1)⟩ : R) = e₀ :=
        Subtype.ext (by simp)
      exact sInf_le (s := B) ⟨1, zero_le_one, le_rfl, e₀, he₀, heEq.symm ▸ he₀, by norm_num⟩
    · have hr' : (⟨lam • s.1 + (1 - lam) • t.1,
          hR s.2 t.2 h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)⟩ : R) = r :=
        Subtype.ext hmix.symm
      exact sInf_le (s := B) ⟨lam, h0, h1, s, hs, hr'.symm ▸ hr, rfl⟩

/-- **Monotonicity of free robustness (Section 4.2.5)**: `M_f.rob` is a
resource monotone in any convex-linear resource theory. -/
theorem freeRobustness_resourceMonotone {hR : Convex ℝ R} {hDet : RT.IsDeterministicComb}
    (hLin : IsConvexLinearComb hR RT hDet) :
    RT.ResourceMonotone RT.freeRobustness :=
  RT.resourceMonotone_sInf_coordPreimageOn_index hDet 3 (by decide) 2 (cva_isThreeContraction hLin)
    (RT.tupleBox_isDownwardClosed hDet RT.isDownwardClosed_free RT.isDownwardClosed_free
      RT.isDownwardClosed_univ)

/-- **Resource non-convexity (Section 4.2.5, Eq. (101))**:
`M_nc(r) = inf { cva(r, s, t) | s ∈ R_free, t ∈ R_free }`, obtained from `cva` via `Π_1⁻¹`
and `W_dc = R × R_free × R_free`. -/
noncomputable def resourceNonConvexity (r : R) : EReal :=
  sInf (cvaTuple '' coordPreimageOn 3 0 (tupleBox univ RT.free RT.free) r)

/-- Explicit `cva`-infimum formula for `resourceNonConvexity` (Eq. (101), first equality). -/
theorem resourceNonConvexity_eq_sInf_cva (r : R) :
    RT.resourceNonConvexity r =
      sInf ({x : EReal | ∃ s ∈ RT.free, ∃ t ∈ RT.free, x = cva r s t} : Set EReal) := by
  unfold resourceNonConvexity
  congr 1
  ext x
  simp only [mem_image, mem_coordPreimageOn_iff, tupleBox, mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hybox⟩, rfl⟩
    exact ⟨y 1, hybox 1, y 2, hybox 2, by simp [cvaTuple, hy0]⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨![r, s, t], ⟨rfl, fun ⟨i, hi⟩ ↦ ?_⟩, rfl⟩
    match i, hi with
    | 0, _ => exact trivial
    | 1, _ => exact hs
    | 2, _ => exact ht

/-- Repaired convex-mixture infimum formula for `resourceNonConvexity` (Eq. (101), inserting `1`
so resources outside `convexHull ℝ R_free` evaluate to `1` as required by the `cva` definition and
line 932). -/
theorem resourceNonConvexity_eq_sInf_lam (r : R) :
    RT.resourceNonConvexity r = sInf (insert (1 : EReal)
      ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ s ∈ RT.free, ∃ t ∈ RT.free,
        r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal)) := by
  rw [RT.resourceNonConvexity_eq_sInf_cva]
  let A : Set EReal := {x : EReal | ∃ s ∈ RT.free, ∃ t ∈ RT.free, x = cva r s t}
  change sInf A = _
  apply le_antisymm
  · refine le_sInf fun z hz ↦ ?_
    rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, s, hs, t, ht, hmix, rfl⟩
    · obtain ⟨s₀, hs₀⟩ := RT.free_nonempty_of_elem r
      exact (sInf_le (s := A) ⟨s₀, hs₀, s₀, hs₀, rfl⟩).trans (cva_le_one r s₀ s₀)
    · exact (sInf_le (s := A) ⟨s, hs, t, ht, rfl⟩).trans (cva_le_of_eq_mix h0 h1 hmix)
  · refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨s, hs, t, ht, rfl⟩
    refine le_sInf fun z hz ↦ ?_
    rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, hmix, rfl⟩
    · exact sInf_le (mem_insert (1 : EReal) _)
    · exact sInf_le (mem_insert_of_mem _ ⟨lam, h0, h1, s, hs, t, ht, hmix, rfl⟩)

/-- **Monotonicity of resource non-convexity (Section 4.2.5)**: `M_nc` is a
resource monotone in any convex-linear resource theory. -/
theorem resourceNonConvexity_resourceMonotone {hR : Convex ℝ R} {hDet : RT.IsDeterministicComb}
    (hLin : IsConvexLinearComb hR RT hDet) :
    RT.ResourceMonotone RT.resourceNonConvexity :=
  RT.resourceMonotone_sInf_coordPreimageOn_index hDet 3 (by decide) 0 (cva_isThreeContraction hLin)
    (RT.tupleBox_isDownwardClosed hDet RT.isDownwardClosed_univ RT.isDownwardClosed_free
      RT.isDownwardClosed_free)

/-- `M_nc(r) = 0` for every free resource `r ∈ R_free` (line 932). -/
theorem resourceNonConvexity_eq_zero_of_mem_free {r : R} (hr : r ∈ RT.free) :
    RT.resourceNonConvexity r = 0 := by
  rw [RT.resourceNonConvexity_eq_sInf_cva]
  let A : Set EReal := {x : EReal | ∃ s ∈ RT.free, ∃ t ∈ RT.free, x = cva r s t}
  change sInf A = 0
  apply le_antisymm
  · exact (sInf_le (s := A) ⟨r, hr, r, hr, rfl⟩).trans (cva_self_right r r).le
  · refine le_sInf fun y hy ↦ ?_
    rcases hy with ⟨s, _, t, _, rfl⟩
    exact cva_nonneg r s t

/-- `M_nc(r) = 1` whenever `r` lies outside the convex hull of `R_free` (line 932). -/
theorem resourceNonConvexity_eq_one_of_not_mem_convexHull {r : R}
    (hr : r.1 ∉ convexHull ℝ (Subtype.val '' RT.free)) :
    RT.resourceNonConvexity r = 1 := by
  rw [RT.resourceNonConvexity_eq_sInf_lam]
  apply le_antisymm (sInf_le (mem_insert (1 : EReal) _))
  refine le_sInf fun z hz ↦ ?_
  rcases mem_insert_iff.mp hz with rfl | ⟨lam, h0, h1, s, hs, t, ht, hmix, _⟩
  · exact le_rfl
  · exfalso
    apply hr
    rw [hmix]
    exact convex_convexHull ℝ (Subtype.val '' RT.free)
      (subset_convexHull ℝ (Subtype.val '' RT.free) (mem_image_of_mem _ hs))
      (subset_convexHull ℝ (Subtype.val '' RT.free) (mem_image_of_mem _ ht))
      h0 (sub_nonneg.mpr h1) (add_sub_cancel lam 1)

/-- When `R_free` is convex, `M_nc(r) = 1` for every non-free resource `r ∉ R_free`, making `M_nc`
trivial (`0` on `R_free`, `1` outside `R_free`; line 929). -/
theorem resourceNonConvexity_eq_one_of_convex_not_mem_free
    (hFreeConv : Convex ℝ (Subtype.val '' RT.free)) {r : R} (hr : r ∉ RT.free) :
    RT.resourceNonConvexity r = 1 := by
  have hnot : r.1 ∉ convexHull ℝ (Subtype.val '' RT.free) := by
    rw [hFreeConv.convexHull_eq]
    rintro ⟨r', hr', hrr'⟩
    exact hr ((Subtype.ext hrr'.symm : r = r') ▸ hr')
  exact RT.resourceNonConvexity_eq_one_of_not_mem_convexHull hnot

end WeightAndRobustness

end UniversallyCombinableResourceTheory

/-! ### Section 4.3: General Ways of Translating Monotones Between Resource Theories -/

section GeneralTranslating

variable {R Q : Type*} (RT : UniversallyCombinableResourceTheory R)
  (QT : UniversallyCombinableResourceTheory Q)

/-- **Lemma 56** (Eq. (102)):
if `F : R → Set Q` satisfies `⋃ x ∈ R_free ⊠ {r}, F x ⊆ Q_free ⊠_Q F r` for all `r : R`, then
`r ↦ F r` is order-preserving `(R, ⪰) → EnhSet QT.Res`. -/
theorem mediatingEnh_of_down_commute (F : R → Set Q)
    (hComm : ∀ r : R, (⋃ x ∈ RT.comb RT.free {r}, F x) ⊆ QT.comb QT.free (F r)) :
    Monotone (fun r : RT.Res ↦ QT.toEnhResSet (F r.val)) := by
  rintro ⟨s⟩ ⟨r⟩ hrs
  rw [UniversallyCombinableResourceTheory.res_le_iff, RT.convGe_def] at hrs
  rw [UniversallyCombinableResourceTheory.toEnhResSet_le_iff,
    ← QT.setConvGe_iff_enhGe, QT.setConvGe_def]
  exact (subset_iUnion₂ (s := fun x _ ↦ F x) s hrs).trans (hComm r)

private lemma iUnion_comb_singleton_right_eq (F : R → Set Q)
    (hMul : ∀ r s : R, (⋃ x ∈ RT.comb {r} {s}, F x) = QT.comb (F r) (F s))
    (S : Set R) (r : R) :
    (⋃ x ∈ RT.comb S {r}, F x) = QT.comb (⋃ a ∈ S, F a) (F r) := by
  have h1 : (⋃ x ∈ RT.comb S {r}, F x) = ⋃ a ∈ S, ⋃ x ∈ RT.comb {a} {r}, F x := by
    ext q
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hq⟩
      rw [RT.comb_eq_biUnion] at hx
      simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      exact ⟨a, ha, x, hxa, hq⟩
    · rintro ⟨a, ha, x, hxa, hq⟩
      refine ⟨x, ?_, hq⟩
      rw [RT.comb_eq_biUnion]
      simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left]
      exact ⟨a, ha, hxa⟩
  have h2 : (⋃ a ∈ S, QT.comb (F a) (F r)) = QT.comb (⋃ a ∈ S, F a) (F r) := by
    rw [QT.comb_iUnion_left]
    refine iUnion_congr fun a ↦ ?_
    by_cases ha : a ∈ S <;> simp [ha]
  rw [h1, ← h2]
  exact iUnion_congr fun a ↦ iUnion_congr fun _ ↦ hMul a r

/-- **Lemma 56' (first part)** (Eqs. (104a)–(104b)): if `F` commutes with binary combinations
(`⋃ x ∈ {r} ⊠ {s}, F x = F r ⊠_Q F s`) and
`⋃ x ∈ R_free, F x ⊆ Q_free ⊠_Q (⋃ e ∈ R_neutral, F e)`, then `F` satisfies Eq. (102) and is
order-preserving `(R, ⪰) → EnhSet QT.Res`. -/
theorem mediatingEnh_of_comb_eq (F : R → Set Q)
    (hMul : ∀ r s : R, (⋃ x ∈ RT.comb {r} {s}, F x) = QT.comb (F r) (F s))
    (hFree : (⋃ x ∈ RT.free, F x) ⊆ QT.comb QT.free (⋃ e ∈ RT.neutral, F e)) :
    Monotone (fun r : RT.Res ↦ QT.toEnhResSet (F r.val)) := by
  apply mediatingEnh_of_down_commute RT QT F
  intro r
  calc (⋃ x ∈ RT.comb RT.free {r}, F x)
      = QT.comb (⋃ a ∈ RT.free, F a) (F r) :=
          iUnion_comb_singleton_right_eq RT QT F hMul RT.free r
    _ ⊆ QT.comb (QT.comb QT.free (⋃ e ∈ RT.neutral, F e)) (F r) := QT.comb_mono hFree Subset.rfl
    _ = QT.comb QT.free (QT.comb (⋃ e ∈ RT.neutral, F e) (F r)) :=
          QT.comb_assoc QT.free (⋃ e ∈ RT.neutral, F e) (F r)
    _ = QT.comb QT.free (⋃ x ∈ RT.comb RT.neutral {r}, F x) := by
          rw [← iUnion_comb_singleton_right_eq RT QT F hMul RT.neutral r]
    _ = QT.comb QT.free (F r) := by
          rw [RT.neutral_comb]
          congr 1; ext q; simp

/-- **Lemma 56' (second part)** (Eqs. (105a)–(105b)): if `⋃ x ∈ {r} ⊠ {s}, F x ⊆ F r ⊠_Q F s` and
`⋃ x ∈ R_free, F x ⊆ Q_free`, then `F` satisfies Eq. (102) and is order-preserving
`(R, ⪰) → EnhSet QT.Res`. -/
theorem mediatingEnh_of_comb_subset (F : R → Set Q)
    (hMul : ∀ r s : R, (⋃ x ∈ RT.comb {r} {s}, F x) ⊆ QT.comb (F r) (F s))
    (hFree : (⋃ x ∈ RT.free, F x) ⊆ QT.free) :
    Monotone (fun r : RT.Res ↦ QT.toEnhResSet (F r.val)) := by
  apply mediatingEnh_of_down_commute RT QT F
  intro r q hq
  simp only [mem_iUnion, exists_prop] at hq
  obtain ⟨x, hx, hqx⟩ := hq
  rw [RT.comb_eq_biUnion] at hx
  simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  have h1 : q ∈ QT.comb (F a) (F r) := hMul a r (mem_biUnion hxa hqx)
  have h2 : F a ⊆ QT.free := (subset_iUnion₂ (s := fun u _ ↦ F u) a ha).trans hFree
  exact QT.comb_mono h2 Subset.rfl h1

/-- **Example 41' (Eq. (108))**: `Aug_C(r) = C ⊠ {r}` satisfies Eq. (102)
with equality `⋃ x ∈ R_free ⊠ {r}, Aug_C x = R_free ⊠ Aug_C r`. -/
theorem augSet_down_commute (C : Set R) (r : R) :
    (⋃ x ∈ RT.comb RT.free {r}, RT.augSet C x) = RT.comb RT.free (RT.augSet C r) := by
  simp only [UniversallyCombinableResourceTheory.augSet_apply]
  have hbi : (⋃ x ∈ RT.comb RT.free {r}, RT.comb C {x}) = RT.comb C (RT.comb RT.free {r}) := by
    have hEq : RT.comb RT.free {r} = ⋃ x ∈ RT.comb RT.free {r}, ({x} : Set R) := by
      ext x; simp
    conv_rhs => rw [hEq]
    rw [RT.comb_iUnion_right]
    refine iUnion_congr fun x ↦ ?_
    by_cases hx : x ∈ RT.comb RT.free {r} <;> simp [hx]
  calc (⋃ x ∈ RT.comb RT.free {r}, RT.comb C {x})
      = RT.comb C (RT.comb RT.free {r}) := hbi
    _ = RT.comb (RT.comb C RT.free) {r} := (RT.comb_assoc C RT.free {r}).symm
    _ = RT.comb (RT.comb RT.free C) {r} := by rw [RT.comb_comm C RT.free]
    _ = RT.comb RT.free (RT.comb C {r}) := RT.comb_assoc RT.free C {r}

/-- **Example 40' (Eq. (110))**: `Copy_n(r) = r^{⊠ n}` satisfies the
submultiplicative and free-preserving conditions of Lemma 56' (Eqs. (105a)–(105b)). -/
theorem copyPow_comb_subset (n : ℕ) :
    (∀ r s : R, (⋃ x ∈ RT.comb {r} {s}, RT.copyPow n x) ⊆
      RT.comb (RT.copyPow n r) (RT.copyPow n s)) ∧
    ((⋃ x ∈ RT.free, RT.copyPow n x) ⊆ RT.free) := by
  refine ⟨fun r s ↦ ?_, fun q hq ↦ ?_⟩
  · induction n with
    | zero =>
      simp only [UniversallyCombinableResourceTheory.copyPow_zero]
      intro q hq
      simp only [mem_iUnion, exists_prop] at hq
      obtain ⟨_, _, hqn⟩ := hq
      have h0 : RT.neutral ⊆ RT.comb RT.neutral RT.neutral := by
        rw [RT.neutral_comb]
      exact h0 hqn
    | succ n ih =>
      simp only [UniversallyCombinableResourceTheory.copyPow_succ]
      intro q hq
      simp only [mem_iUnion, exists_prop] at hq
      obtain ⟨x, hxs, hqx⟩ := hq
      rw [RT.mem_comb_iff] at hqx
      obtain ⟨y, hy, x', hx', hqyx⟩ := hqx
      rw [mem_singleton_iff] at hx'; subst hx'
      have hy' : y ∈ RT.comb (RT.copyPow n r) (RT.copyPow n s) :=
        ih (mem_biUnion hxs hy)
      have hassoc : RT.comb (RT.comb (RT.copyPow n r) (RT.copyPow n s)) (RT.comb {r} {s}) =
          RT.comb (RT.comb (RT.copyPow n r) {r}) (RT.comb (RT.copyPow n s) {s}) := by
        calc RT.comb (RT.comb (RT.copyPow n r) (RT.copyPow n s)) (RT.comb {r} {s})
            = RT.comb (RT.copyPow n r) (RT.comb (RT.copyPow n s) (RT.comb {r} {s})) :=
                RT.comb_assoc _ _ _
          _ = RT.comb (RT.copyPow n r) (RT.comb (RT.comb {r} {s}) (RT.copyPow n s)) := by
                rw [RT.comb_comm (RT.copyPow n s)]
          _ = RT.comb (RT.copyPow n r) (RT.comb {r} (RT.comb {s} (RT.copyPow n s))) := by
                rw [RT.comb_assoc]
          _ = RT.comb (RT.comb (RT.copyPow n r) {r}) (RT.comb (RT.copyPow n s) {s}) := by
                rw [← RT.comb_assoc, RT.comb_comm {s}]
      rw [← hassoc, RT.mem_comb_iff]
      exact ⟨y, hy', x', hxs, hqyx⟩
  · simp only [mem_iUnion, exists_prop] at hq
    obtain ⟨x, hx, hqx⟩ := hq
    induction n generalizing q with
    | zero =>
      rw [UniversallyCombinableResourceTheory.copyPow_zero] at hqx
      exact RT.neutral_subset_free hqx
    | succ n ih =>
      rw [UniversallyCombinableResourceTheory.copyPow_succ, RT.mem_comb_iff] at hqx
      obtain ⟨y, hy, x', hx', hqyx⟩ := hqx
      rw [mem_singleton_iff] at hx'; subst hx'
      exact RT.free_comb_free_subset
        (RT.comb_mono (fun z hz ↦ ih z hz) (singleton_subset_iff.mpr hx)
          (RT.comb_mono (singleton_subset_iff.mpr hy) Subset.rfl hqyx))

/-- **Lemma 57** (Eqs. (111a)–(111c)):
if `F r = G ⁻¹' {r}` for a map `G : Q → R` satisfying `RT.comb {G p} {G q} ⊆ G '' QT.comb {p} {q}`
and `RT.free ⊆ G '' QT.free`, then `r ↦ F r` is order-preserving `(R, ⪰) → DegSet QT.Res`. -/
theorem mediatingDeg_of_fiber (F : R → Set Q) (G : Q → R)
    (hF : ∀ r : R, F r = G ⁻¹' {r})
    (hG_comb : ∀ p q : Q, RT.comb {G p} {G q} ⊆ G '' QT.comb {p} {q})
    (hG_free : RT.free ⊆ G '' QT.free) :
    Monotone (fun r : RT.Res ↦ QT.toDegResSet (F r.val)) := by
  rintro ⟨s⟩ ⟨r⟩ hrs
  rw [UniversallyCombinableResourceTheory.res_le_iff, RT.convGe_def] at hrs
  rw [UniversallyCombinableResourceTheory.toDegResSet_le_iff]
  rintro _ ⟨p, hp, rfl⟩
  rw [hF r, mem_preimage, mem_singleton_iff] at hp
  have hrs' : s ∈ RT.comb {r} RT.free := by
    rw [RT.comb_comm]; exact hrs
  rw [RT.mem_comb_iff] at hrs'
  obtain ⟨r', hr', x, hx, hsx⟩ := hrs'
  rw [mem_singleton_iff] at hr'; subst hr'
  obtain ⟨u, hu, rfl⟩ := hG_free hx
  rw [← hp] at hsx
  obtain ⟨t, ht, hGt⟩ := hG_comb p u hsx
  have htF : t ∈ F s := by
    rw [hF s, mem_preimage, mem_singleton_iff]; exact hGt
  refine ⟨QT.toRes t, mem_image_of_mem _ htF, ?_⟩
  rw [UniversallyCombinableResourceTheory.toRes_apply,
    UniversallyCombinableResourceTheory.toRes_apply,
    UniversallyCombinableResourceTheory.res_le_iff, QT.convGe_def, QT.comb_comm]
  exact QT.comb_mono Subset.rfl (singleton_subset_iff.mpr hu) ht

/-- Coordinate preimages `coordPreimage k i` satisfy the hypotheses of Lemma 57
(Eqs. (111a)–(111c)) with `G = coordProj k i` and
`Q = RT.constrainedDistinguishabilityRT hDet k hk` (Eq. (114), line 1096). -/
theorem coordProj_satisfies_mediatingDeg (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (i : Fin k) :
    let QT := RT.constrainedDistinguishabilityRT hDet k hk
    (∀ r : R, coordPreimage k i r = (coordProj k i) ⁻¹' {r}) ∧
    (∀ p q : Fin k → R,
      RT.comb {coordProj k i p} {coordProj k i q} = (coordProj k i) '' QT.comb {p} {q}) ∧
    (RT.free ⊆ (coordProj k i) '' QT.free) := by
  let QT := RT.constrainedDistinguishabilityRT hDet k hk
  change (∀ r : R, coordPreimage k i r = (coordProj k i) ⁻¹' {r}) ∧
    (∀ p q : Fin k → R,
      RT.comb {coordProj k i p} {coordProj k i q} = (coordProj k i) '' QT.comb {p} {q}) ∧
    (RT.free ⊆ (coordProj k i) '' QT.free)
  refine ⟨fun r ↦ ?_, fun p q ↦ ?_, fun r hr ↦ ?_⟩
  · ext x
    rw [mem_coordPreimage_iff, mem_preimage, mem_singleton_iff, coordProj_apply]
  · rw [RT.constrainedDistinguishabilityRT_comb_singleton hDet k hk p q, image_singleton,
      coordProj_apply, coordProj_apply, coordProj_apply, RT.comb_singleton_eq_detMul hDet]
  · refine ⟨fun _ ↦ r, ?_, ?_⟩
    · rw [RT.constrainedDistinguishabilityRT_free, RT.mem_constFreeTuples_iff]
      exact ⟨r, hr, fun _ ↦ rfl⟩
    · simp [coordProj_apply]

/-- **Lemma 58 (part 1)** (Eq. (115)):
intersecting an `EnhSet`-monotone map `F : (R, ⪰) → EnhSet QT.Res` with an upward closed set
`W_uc ⊆ Q` preserves monotonicity. -/
theorem mediatingEnh_inter_upwardClosed (F : R → Set Q)
    (hF : Monotone (fun r : RT.Res ↦ QT.toEnhResSet (F r.val)))
    {W_uc : Set Q} (hW : QT.IsUpwardClosed W_uc) :
    Monotone (fun r : RT.Res ↦ QT.toEnhResSet (F r.val ∩ W_uc)) := by
  intro s r hrs
  have h1 := hF hrs
  rw [UniversallyCombinableResourceTheory.toEnhResSet_le_iff] at h1 ⊢
  have hU : IsUpperSet (QT.toRes '' W_uc) := (QT.isUpwardClosed_iff_isUpperSet W_uc).mp hW
  have himg : ∀ S : Set Q, QT.toRes '' (S ∩ W_uc) = (QT.toRes '' S) ∩ (QT.toRes '' W_uc) := by
    intro S; ext ⟨q⟩
    simp only [mem_image, mem_inter_iff, UniversallyCombinableResourceTheory.toRes_apply,
      UniversallyCombinableResourceTheory.Res.mk.injEq, exists_eq_right]
  rw [himg, himg]
  exact EnhSet.inter_upperSet_monotone hU h1

/-- **Lemma 58 (part 2)** (Eq. (116)):
intersecting a `DegSet`-monotone map `F : (R, ⪰) → DegSet QT.Res` with a downward closed set
`W_dc ⊆ Q` preserves monotonicity. -/
theorem mediatingDeg_inter_downwardClosed (F : R → Set Q)
    (hF : Monotone (fun r : RT.Res ↦ QT.toDegResSet (F r.val)))
    {W_dc : Set Q} (hW : QT.IsDownwardClosed W_dc) :
    Monotone (fun r : RT.Res ↦ QT.toDegResSet (F r.val ∩ W_dc)) := by
  intro s r hrs
  have h1 := hF hrs
  rw [UniversallyCombinableResourceTheory.toDegResSet_le_iff] at h1 ⊢
  have hL : IsLowerSet (QT.toRes '' W_dc) := (QT.isDownwardClosed_iff_isLowerSet W_dc).mp hW
  have himg : ∀ S : Set Q, QT.toRes '' (S ∩ W_dc) = (QT.toRes '' S) ∩ (QT.toRes '' W_dc) := by
    intro S; ext ⟨q⟩
    simp only [mem_image, mem_inter_iff, UniversallyCombinableResourceTheory.toRes_apply,
      UniversallyCombinableResourceTheory.Res.mk.injEq, exists_eq_right]
  rw [himg, himg]
  exact DegSet.inter_lowerSet_monotone hL h1

/-- **Lemma 59** (Eq. (119a)):
`↓(↑(S) ∩ ↓(T)) = ↓(↑(S) ∩ T)` in any preordered set. -/
theorem removingArrows_down_up_down {α : Type*} [Preorder α] (S T : Set α) :
    (lowerClosure ((upperClosure S : Set α) ∩ (lowerClosure T : Set α)) : Set α) =
      (lowerClosure ((upperClosure S : Set α) ∩ T) : Set α) :=
  congrArg SetLike.coe (lowerClosure_upperClosure_inter_lowerClosure S T)

/-- **Lemma 59** (Eq. (119b)):
`↑(↓(S) ∩ ↑(T)) = ↑(↓(S) ∩ T)` in any preordered set. -/
theorem removingArrows_up_down_up {α : Type*} [Preorder α] (S T : Set α) :
    (upperClosure ((lowerClosure S : Set α) ∩ (upperClosure T : Set α)) : Set α) =
      (upperClosure ((lowerClosure S : Set α) ∩ T) : Set α) :=
  congrArg SetLike.coe (upperClosure_lowerClosure_inter_upperClosure S T)

/-- **Corollary 60 (enhancement case)** (Eq. (120)):
given a monotone `f` on `QT`, an upward closed set `W_uc ⊆ Q`, and `F : R → Set Q` satisfying
`⋃ x ∈ R_free ⊠ {r}, F x ⊆ Q_free ⊠_Q F r`, `r ↦ sSup (f '' (F r ∩ W_uc))` is a resource
monotone on `RT`. -/
theorem translateMonotone_enh {f : Q → EReal} (hf : QT.ResourceMonotone f)
    (F : R → Set Q)
    (hComm : ∀ r : R, (⋃ x ∈ RT.comb RT.free {r}, F x) ⊆ QT.comb QT.free (F r))
    {W_uc : Set Q} (hW : QT.IsUpwardClosed W_uc) :
    RT.ResourceMonotone (fun r : R ↦ sSup (f '' (F r ∩ W_uc))) := by
  have hF : Monotone (fun r : RT.Res ↦ QT.toEnhResSet (F r.val ∩ W_uc)) :=
    mediatingEnh_inter_upwardClosed RT QT F (mediatingEnh_of_down_commute RT QT F hComm) hW
  have hfMono : Monotone (fun q : QT.Res ↦ f q.val) :=
    (QT.resourceMonotone_iff_monotone f).mp hf
  rw [RT.resourceMonotone_iff_monotone]
  intro s r hrs
  have hS := EnhSet.image_monotone hfMono (hF hrs)
  have hVal := sSup_le_sSup_of_enhGe hS
  simpa [image_image] using hVal

/-- **Corollary 60 (degradation case)** (Eq. (121)):
given a monotone `f` on `QT`, a downward closed set `W_dc ⊆ Q`, and `F : R → Set Q`, `G : Q → R`
satisfying `F r = G ⁻¹' {r}`, `RT.comb {G p} {G q} ⊆ G '' QT.comb {p} {q}`, and
`RT.free ⊆ G '' QT.free`, `r ↦ sInf (f '' (F r ∩ W_dc))` is a resource monotone on `RT`. -/
theorem translateMonotone_deg {f : Q → EReal} (hf : QT.ResourceMonotone f)
    (F : R → Set Q) (G : Q → R)
    (hF : ∀ r : R, F r = G ⁻¹' {r})
    (hG_comb : ∀ p q : Q, RT.comb {G p} {G q} ⊆ G '' QT.comb {p} {q})
    (hG_free : RT.free ⊆ G '' QT.free)
    {W_dc : Set Q} (hW : QT.IsDownwardClosed W_dc) :
    RT.ResourceMonotone (fun r : R ↦ sInf (f '' (F r ∩ W_dc))) := by
  have hF' : Monotone (fun r : RT.Res ↦ QT.toDegResSet (F r.val ∩ W_dc)) :=
    mediatingDeg_inter_downwardClosed RT QT F
      (mediatingDeg_of_fiber RT QT F G hF hG_comb hG_free) hW
  have hfMono : Monotone (fun q : QT.Res ↦ f q.val) :=
    (QT.resourceMonotone_iff_monotone f).mp hf
  rw [RT.resourceMonotone_iff_monotone]
  intro s r hrs
  have hS := DegSet.image_monotone hfMono (hF' hrs)
  have hVal := sInf_le_sInf_of_degGe hS
  simpa [image_image] using hVal

end GeneralTranslating

/-! ### Non-Vacuity Witnesses and Remark Counterexample -/

/-- Multiplicative natural numbers `(ℕ, *)` with `free = univ`, where every `n : ℕ` converts to
`0` (`0 * n = 0`), while `0` does not convert to any `n ≥ 1` (`a * 0 = 0 ≠ n`). -/
private def natMulAllFreeRT : UniversallyCombinableResourceTheory ℕ where
  free := univ
  comb S T := {k : ℕ | ∃ a ∈ S, ∃ b ∈ T, a * b = k}
  neutral := {1}
  neutral_subset_free _ _ := trivial
  comb_comm S T := by
    ext k; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by rw [Nat.mul_comm, h]⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by rw [Nat.mul_comm, h]⟩⟩
  comb_assoc S T U := by
    ext k; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (Nat.mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, Nat.mul_assoc a b c⟩
  neutral_comb S := by
    ext k; simp
  free_comb_free_subset _ _ := trivial
  comb_eq_biUnion S T := by
    ext k; simp [eq_comm]

/-- Counterexample for Remark 61 (Eq. (122)):
applying `cost` before vs. after `f_min ∘ F_{W_uc}` does not commute in general, even when `f` is
a resource monotone, `F r = id ⁻¹' {r}`, and `W_uc` is upward closed. Using
`RT = natMulAllFreeRT` on `(ℕ, *)`, `W_uc = {n : ℕ | 1 ≤ n}` is upward closed (`¬(0 ⪰ n)` for
`1 ≤ n`), `F = singleton`, and `f n = if n = 0 then 0 else 1` (`RT.ResourceMonotone f`); at
`q = 0`, `sInf (f '' (W_uc ∩ ⋃ x ∈ ↑{0}, F x)) = 1` whereas `sInf (f '' ↑(W_uc ∩ F 0)) = ⊤`. -/
theorem noncommuting_cost_translate_counterexample :
    ∃ (RT : UniversallyCombinableResourceTheory ℕ) (f : ℕ → EReal)
      (F : ℕ → Set ℕ) (W_uc : Set ℕ),
      RT.ResourceMonotone f ∧
      (∀ r : ℕ, F r = id ⁻¹' {r}) ∧
      RT.IsUpwardClosed W_uc ∧
      sInf (f '' (W_uc ∩ (⋃ x ∈ RT.freePreimageSet {0}, F x))) ≠
        sInf (f '' RT.freePreimageSet (W_uc ∩ F 0)) := by
  let f : ℕ → EReal := fun n ↦ if n = 0 then 0 else 1
  let F : ℕ → Set ℕ := fun n ↦ {n}
  let W_uc : Set ℕ := {n : ℕ | 1 ≤ n}
  have hConv : ∀ n : ℕ, natMulAllFreeRT.convGe n 0 := fun n ↦ by
    rw [natMulAllFreeRT.convGe_def]
    exact ⟨0, trivial, n, rfl, Nat.zero_mul n⟩
  have hNotConv : ∀ n : ℕ, 1 ≤ n → ¬ natMulAllFreeRT.convGe 0 n := by
    intro n hn hc
    rw [natMulAllFreeRT.convGe_def] at hc
    rcases hc with ⟨a, _, _, rfl, han⟩
    omega
  refine ⟨natMulAllFreeRT, f, F, W_uc, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · rw [natMulAllFreeRT.resourceMonotone_iff_monotone]
    rintro ⟨r⟩ ⟨s⟩ hrs
    rw [UniversallyCombinableResourceTheory.res_le_iff, natMulAllFreeRT.convGe_def] at hrs
    rcases hrs with ⟨a, _, s', hs', hmul⟩
    cases hs'
    dsimp only [f]
    by_cases hs0 : s = 0
    · have hr0 : r = 0 := by simpa [hs0] using hmul.symm
      simp [hs0, hr0]
    · by_cases hr0 : r = 0 <;> simp [hs0, hr0]
  · rw [natMulAllFreeRT.isUpwardClosed_iff_isUpperSet]
    rintro ⟨x⟩ ⟨y⟩ hxy ⟨z, hz, hzx⟩
    cases hzx
    rw [UniversallyCombinableResourceTheory.res_le_iff] at hxy
    refine ⟨y, ?_, rfl⟩
    change 1 ≤ y
    by_contra hy
    have hy0 : y = 0 := by omega
    subst hy0
    exact hNotConv x hz hxy
  · have hPreZero : natMulAllFreeRT.freePreimageSet {0} = univ := by
      ext n
      simp only [mem_univ, iff_true]
      have hn : natMulAllFreeRT.toRes n ∈
          (upperClosure (natMulAllFreeRT.toRes '' ({0} : Set ℕ)) : Set natMulAllFreeRT.Res) :=
        mem_upperClosure.mpr
          ⟨natMulAllFreeRT.toRes 0, mem_image_of_mem _ (mem_singleton 0), hConv n⟩
      rw [← natMulAllFreeRT.image_freePreimageSet_eq_upperClosure] at hn
      rcases hn with ⟨m, hm, hmn⟩
      cases hmn; exact hm
    have hL : W_uc ∩ (⋃ x ∈ natMulAllFreeRT.freePreimageSet {0}, F x) = W_uc := by
      rw [hPreZero]; ext n; simp [W_uc, F]
    have hR : W_uc ∩ F 0 = ∅ := by
      ext n; simp [W_uc, F]
    have hPreEmpty : natMulAllFreeRT.freePreimageSet (∅ : Set ℕ) = ∅ := by
      ext n
      constructor
      · intro hn
        have hn' : natMulAllFreeRT.toRes n ∈
            natMulAllFreeRT.toRes '' natMulAllFreeRT.freePreimageSet (∅ : Set ℕ) :=
          mem_image_of_mem _ hn
        rw [natMulAllFreeRT.image_freePreimageSet_eq_upperClosure, image_empty,
          upperClosure_empty] at hn'
        exact hn'
      · exact False.elim
    rw [hL, hR, hPreEmpty, image_empty, sInf_empty]
    intro htop
    have hle1 : sInf (f '' W_uc) ≤ (1 : EReal) :=
      sInf_le ⟨1, (le_rfl : 1 ≤ 1), by simp [f]⟩
    rw [htop, top_le_iff] at hle1
    exact EReal.coe_ne_top 1 (by simpa using hle1)

/-- Non-vacuity witness for Section 4.2.5: nonnegative reals
with addition and natural-number free set form a convex-linear resource theory in which
`resourceNonConvexity` separates free elements (`M_nc(0) = 0`) from non-convex mixtures
(`M_nc(1/2) ≤ 1/4 < 1`). -/
private noncomputable def nonnegRealNatFreeRT :
    UniversallyCombinableResourceTheory (Ici (0 : ℝ)) where
  free := {x | ∃ n : ℕ, x.1 = n}
  comb S T := {z | ∃ a ∈ S, ∃ b ∈ T, a.1 + b.1 = z.1}
  neutral := {⟨0, mem_Ici.mpr le_rfl⟩}
  neutral_subset_free := by
    rintro _ rfl
    exact ⟨0, Nat.cast_zero.symm⟩
  comb_comm S T := by
    ext z; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by linarith⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by linarith⟩⟩
  comb_assoc S T U := by
    ext z; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, hab⟩, c, hc, hzc⟩
      have hbc : b.1 + c.1 ∈ Ici (0 : ℝ) :=
        mem_Ici.mpr (add_nonneg (mem_Ici.mp b.2) (mem_Ici.mp c.2))
      exact ⟨a, ha, ⟨b.1 + c.1, hbc⟩, ⟨b, hb, c, hc, rfl⟩, by linarith⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, hbc⟩, hza⟩
      have hab : a.1 + b.1 ∈ Ici (0 : ℝ) :=
        mem_Ici.mpr (add_nonneg (mem_Ici.mp a.2) (mem_Ici.mp b.2))
      exact ⟨⟨a.1 + b.1, hab⟩, ⟨a, ha, b, hb, rfl⟩, c, hc, by linarith⟩
  neutral_comb S := by
    ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, b, hb, hzb⟩
      have : b = z := Subtype.ext (by simpa using hzb)
      exact this ▸ hb
    · intro hz
      exact ⟨⟨0, mem_Ici.mpr le_rfl⟩, rfl, z, hz, zero_add z.1⟩
  free_comb_free_subset := by
    rintro z ⟨a, ⟨m, hm⟩, b, ⟨n, hn⟩, hzab⟩
    exact ⟨m + n, by push_cast; linarith⟩
  comb_eq_biUnion S T := by
    ext z; simp [eq_comm]

example : ∃ (hR : Convex ℝ (Ici (0 : ℝ))) (hDet : nonnegRealNatFreeRT.IsDeterministicComb),
    IsConvexLinearComb hR nonnegRealNatFreeRT hDet ∧
      nonnegRealNatFreeRT.resourceNonConvexity ⟨0, mem_Ici.mpr le_rfl⟩ = 0 ∧
      nonnegRealNatFreeRT.resourceNonConvexity ⟨1 / 2, mem_Ici.mpr (by norm_num)⟩ ≤
        ((1 / 4 : ℝ) : EReal) := by
  have hR : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have hDet : nonnegRealNatFreeRT.IsDeterministicComb := by
    rw [nonnegRealNatFreeRT.isDeterministicComb_def]
    intro a b
    refine ⟨⟨a.1 + b.1, mem_Ici.mpr (add_nonneg (mem_Ici.mp a.2) (mem_Ici.mp b.2))⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨a', ha', b', hb', hzab⟩
      rw [mem_singleton_iff] at ha' hb'; subst ha' hb'
      exact mem_singleton_iff.mpr (Subtype.ext hzab.symm)
    · intro hz
      rw [mem_singleton_iff] at hz; subst hz
      exact ⟨a, rfl, b, rfl, rfl⟩
  have hmul : ∀ a b : Ici (0 : ℝ),
      (nonnegRealNatFreeRT.detMul hDet a b).1 = a.1 + b.1 := by
    intro a b
    have h1 := nonnegRealNatFreeRT.comb_singleton_eq_detMul hDet a b
    have hmem : (⟨a.1 + b.1, mem_Ici.mpr (add_nonneg (mem_Ici.mp a.2) (mem_Ici.mp b.2))⟩ :
        Ici (0 : ℝ)) ∈ nonnegRealNatFreeRT.comb {a} {b} := ⟨a, rfl, b, rfl, rfl⟩
    rw [h1, mem_singleton_iff] at hmem
    exact congrArg Subtype.val hmem.symm
  have hLin : IsConvexLinearComb hR nonnegRealNatFreeRT hDet := by
    intro s t u lam _ _
    rw [hmul, hmul, hmul]
    dsimp only [smul_eq_mul]
    ring
  refine ⟨hR, hDet, hLin, ?_, ?_⟩
  · exact nonnegRealNatFreeRT.resourceNonConvexity_eq_zero_of_mem_free ⟨0, Nat.cast_zero.symm⟩
  · rw [nonnegRealNatFreeRT.resourceNonConvexity_eq_sInf_lam]
    refine sInf_le (mem_insert_of_mem _ ⟨1 / 4, by norm_num, by norm_num,
      ⟨2, mem_Ici.mpr (by norm_num)⟩, ⟨2, by norm_num⟩,
      ⟨0, mem_Ici.mpr le_rfl⟩, ⟨0, Nat.cast_zero.symm⟩, by norm_num, rfl⟩)

/-- Convex-linear resource theory on `Ici (0 : ℝ)` under addition with singleton free set `{0}`
(where `convexHull ℝ (Subtype.val '' free) = {0}`). -/
private noncomputable def nonnegRealZeroFreeRT :
    UniversallyCombinableResourceTheory (Ici (0 : ℝ)) where
  free := {⟨0, mem_Ici.mpr le_rfl⟩}
  comb S T := {z | ∃ a ∈ S, ∃ b ∈ T, a.1 + b.1 = z.1}
  neutral := {⟨0, mem_Ici.mpr le_rfl⟩}
  neutral_subset_free := Subset.rfl
  comb_comm S T := by
    ext z; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by linarith⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by linarith⟩⟩
  comb_assoc S T U := by
    ext z; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, hab⟩, c, hc, hzc⟩
      have hbc : b.1 + c.1 ∈ Ici (0 : ℝ) :=
        mem_Ici.mpr (add_nonneg (mem_Ici.mp b.2) (mem_Ici.mp c.2))
      exact ⟨a, ha, ⟨b.1 + c.1, hbc⟩, ⟨b, hb, c, hc, rfl⟩, by linarith⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, hbc⟩, hza⟩
      have hab : a.1 + b.1 ∈ Ici (0 : ℝ) :=
        mem_Ici.mpr (add_nonneg (mem_Ici.mp a.2) (mem_Ici.mp b.2))
      exact ⟨⟨a.1 + b.1, hab⟩, ⟨a, ha, b, hb, rfl⟩, c, hc, by linarith⟩
  neutral_comb S := by
    ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, b, hb, hzb⟩
      have : b = z := Subtype.ext (by simpa using hzb)
      exact this ▸ hb
    · intro hz
      exact ⟨⟨0, mem_Ici.mpr le_rfl⟩, rfl, z, hz, zero_add z.1⟩
  free_comb_free_subset := by
    rintro z ⟨_, rfl, _, rfl, hzab⟩
    exact mem_singleton_iff.mpr (Subtype.ext (by linarith))
  comb_eq_biUnion S T := by
    ext z; simp [eq_comm]

/-- **Counterexample to un-inserted convex-mixture formula in Section 4.2.5 (Eq. (101))**:
on `Ici (0 : ℝ)` under addition with `free = {0}` (a convex-linear resource theory), at
`r = 1 ∉ convexHull ℝ R_free`, `resourceNonConvexity r = 1` (by the `cva` definition in Eq.
(101) and line 932), whereas
the un-inserted set `{λ ∈ [0, 1] | ∃ s, t ∈ R_free, r = λ s + (1 - λ) t}` is empty so its
extended-real infimum is `⊤ ≠ 1`. -/
theorem counterexample_resourceNonConvexity_sInf_lam_outside_convexHull :
    ∃ (RT : UniversallyCombinableResourceTheory (Ici (0 : ℝ)))
      (hR : Convex ℝ (Ici (0 : ℝ))) (hDet : RT.IsDeterministicComb) (r : Ici (0 : ℝ)),
      IsConvexLinearComb hR RT hDet ∧
      RT.resourceNonConvexity r = 1 ∧
      sInf ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ s ∈ RT.free, ∃ t ∈ RT.free,
        r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal) = ⊤ ∧
      RT.resourceNonConvexity r ≠ sInf
        ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∃ s ∈ RT.free, ∃ t ∈ RT.free,
          r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal) := by
  have hR : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have hDet : nonnegRealZeroFreeRT.IsDeterministicComb := by
    rw [nonnegRealZeroFreeRT.isDeterministicComb_def]
    intro a b
    refine ⟨⟨a.1 + b.1, mem_Ici.mpr (add_nonneg (mem_Ici.mp a.2) (mem_Ici.mp b.2))⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨a', ha', b', hb', hzab⟩
      rw [mem_singleton_iff] at ha' hb'; subst ha' hb'
      exact mem_singleton_iff.mpr (Subtype.ext hzab.symm)
    · intro hz
      rw [mem_singleton_iff] at hz; subst hz
      exact ⟨a, rfl, b, rfl, rfl⟩
  have hmul : ∀ a b : Ici (0 : ℝ),
      (nonnegRealZeroFreeRT.detMul hDet a b).1 = a.1 + b.1 := by
    intro a b
    have h1 := nonnegRealZeroFreeRT.comb_singleton_eq_detMul hDet a b
    have hmem : (⟨a.1 + b.1, mem_Ici.mpr (add_nonneg (mem_Ici.mp a.2) (mem_Ici.mp b.2))⟩ :
        Ici (0 : ℝ)) ∈ nonnegRealZeroFreeRT.comb {a} {b} := ⟨a, rfl, b, rfl, rfl⟩
    rw [h1, mem_singleton_iff] at hmem
    exact congrArg Subtype.val hmem.symm
  have hLin : IsConvexLinearComb hR nonnegRealZeroFreeRT hDet := by
    intro s t u lam _ _
    rw [hmul, hmul, hmul]
    dsimp only [smul_eq_mul]
    ring
  let r : Ici (0 : ℝ) := ⟨1, mem_Ici.mpr zero_le_one⟩
  have hFreeConv : Convex ℝ (Subtype.val '' nonnegRealZeroFreeRT.free) := by
    have hImg : Subtype.val '' nonnegRealZeroFreeRT.free = ({(0 : ℝ)} : Set ℝ) := by
      ext x; simp [nonnegRealZeroFreeRT]
    rw [hImg]
    exact convex_singleton 0
  have hrNotFree : r ∉ nonnegRealZeroFreeRT.free := by
    intro hrFree
    have hEq : (1 : ℝ) = 0 := congrArg Subtype.val (mem_singleton_iff.mp hrFree)
    norm_num at hEq
  have hMnc : nonnegRealZeroFreeRT.resourceNonConvexity r = 1 :=
    nonnegRealZeroFreeRT.resourceNonConvexity_eq_one_of_convex_not_mem_free hFreeConv hrNotFree
  have hEmpty : ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ∃ s ∈ nonnegRealZeroFreeRT.free, ∃ t ∈ nonnegRealZeroFreeRT.free,
      r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal) = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨lam, _, _, _, rfl, _, rfl, hmix, _⟩
    change (1 : ℝ) = lam * 0 + (1 - lam) * 0 at hmix
    norm_num at hmix
  have hSInf : sInf ({x : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ∃ s ∈ nonnegRealZeroFreeRT.free, ∃ t ∈ nonnegRealZeroFreeRT.free,
      r.1 = lam • s.1 + (1 - lam) • t.1 ∧ x = (lam : EReal)} : Set EReal) = ⊤ := by
    rw [hEmpty, sInf_empty]
  refine ⟨nonnegRealZeroFreeRT, hR, hDet, r, hLin, hMnc, hSInf, ?_⟩
  rw [hMnc, hSInf]
  exact EReal.coe_ne_top 1

end Papers.arxiv_1912_07085
