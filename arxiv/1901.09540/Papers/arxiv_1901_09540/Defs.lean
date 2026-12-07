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

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Breadth, Centralizers, and Derived Dimension in Lie Algebras

Core definitions and elementary API for the breadth `b_H(x) = dim H - dim C_H(x)` of elements in
Lie algebras over a field, following Alexander Skutin's *Proof of a Conjecture of Wiegold for
nilpotent Lie algebras* (`arXiv:1901.09540`).

## Main declarations

- `Papers.arxiv_1901_09540.adIn`: restriction of the adjoint map `ad x` to a Lie subalgebra `H`.
- `Papers.arxiv_1901_09540.centralizerIn`: the centralizer `C_H(x) = {h ∈ H | [x, h] = 0}`.
- `Papers.arxiv_1901_09540.finBreadthIn`, `Papers.arxiv_1901_09540.finBreadth`:
  finite-dimensional breadth `dim H - dim C_H(x)` and `dim g - dim C_g(x)`.
- `Papers.arxiv_1901_09540.breadthIn`, `Papers.arxiv_1901_09540.breadth`: `ℕ∞`-valued breadth
  `rank(ad x|_H)` extending `dim H - dim C_H(x)` uniformly to arbitrary Lie algebras.
- `Papers.arxiv_1901_09540.derivedDim`: `ℕ∞`-valued dimension of the derived algebra `[g, g]`.
- `Papers.arxiv_1901_09540.finrank_derivedSeries_le_of_le`: monotonicity `dim H' ≤ dim g'` under
  subalgebra inclusion `H ≤ g`.

## Source correspondence

- `main.tex`, Section 1 (line 51) and Section 2 (line 83).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Lemma 2.3 and
Theorem 5.1.
-/

public section

namespace Papers.arxiv_1901_09540

section Breadth

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

/-- The linear restriction of the adjoint map `x ↦ [x, ·]` on `g` to a Lie subalgebra `H`. -/
def adIn (H : LieSubalgebra F g) (x : g) : H →ₗ[F] g :=
  (LieAlgebra.ad F g x : g →ₗ[F] g).comp H.incl.toLinearMap

@[simp]
theorem adIn_apply (H : LieSubalgebra F g) (x : g) (h : H) :
    adIn H x h = ⁅x, (h : g)⁆ := by
  unfold adIn
  rfl

/-- The centralizer `C_H(x) = {h ∈ H | [x, h] = 0}` of an element `x ∈ g` inside a Lie
subalgebra `H ≤ g`, viewed as a submodule of `H`. -/
def centralizerIn (H : LieSubalgebra F g) (x : g) : Submodule F H :=
  LinearMap.ker (adIn H x)

@[simp]
theorem mem_centralizerIn_iff (H : LieSubalgebra F g) (x : g) (h : H) :
    h ∈ centralizerIn H x ↔ ⁅x, (h : g)⁆ = 0 := by
  unfold centralizerIn
  simp [adIn_apply]

/-- The finite-dimensional breadth `b_H(x) = dim H - dim C_H(x)` of an element `x ∈ g` with
respect to a Lie subalgebra `H ≤ g`. -/
noncomputable def finBreadthIn (H : LieSubalgebra F g) (x : g) : ℕ :=
  Module.finrank F H - Module.finrank F (centralizerIn H x)

/-- Unfolding lemma for `finBreadthIn`. -/
theorem finBreadthIn_def (H : LieSubalgebra F g) (x : g) :
    finBreadthIn H x = Module.finrank F H - Module.finrank F (centralizerIn H x) := by
  unfold finBreadthIn
  rfl

/-- By rank-nullity on `ad_x|_H`, `finBreadthIn H x` equals `dim (range (ad_x|_H))` whenever `H`
is finite-dimensional. -/
theorem finBreadthIn_eq_finrank_range (H : LieSubalgebra F g) (x : g) [FiniteDimensional F H] :
    finBreadthIn H x = Module.finrank F (LinearMap.range (adIn H x)) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (adIn H x)
  have hker : LinearMap.ker (adIn H x) = centralizerIn H x := by
    unfold centralizerIn
    rfl
  rw [hker] at hrk
  rw [finBreadthIn_def]
  omega

/-- Monotonicity of finite-dimensional breadth under subalgebra inclusion `K ≤ H`. -/
theorem finBreadthIn_le_finBreadthIn {K H : LieSubalgebra F g} [FiniteDimensional F H]
    (hKH : K ≤ H) (x : g) : finBreadthIn K x ≤ finBreadthIn H x := by
  have : FiniteDimensional F K :=
    FiniteDimensional.of_injective (Submodule.inclusion (show (K : Submodule F g) ≤ H from hKH))
      (Submodule.inclusion_injective _)
  rw [finBreadthIn_eq_finrank_range K x, finBreadthIn_eq_finrank_range H x]
  apply Submodule.finrank_mono
  rintro y ⟨k, rfl⟩
  exact ⟨⟨k.1, hKH k.2⟩, by simp⟩

/-- `ℕ∞`-valued breadth `b_H(x)` of an element `x ∈ g` with respect to a Lie subalgebra `H ≤ g`,
defined as the dimension of `[x, H]` in `ℕ∞` (equal to `finBreadthIn H x` when `H` is
finite-dimensional). -/
noncomputable def breadthIn (H : LieSubalgebra F g) (x : g) : ℕ∞ :=
  let _ := Classical.propDecidable (FiniteDimensional F (LinearMap.range (adIn H x)))
  if FiniteDimensional F (LinearMap.range (adIn H x)) then
    (Module.finrank F (LinearMap.range (adIn H x)) : ℕ∞)
  else
    ⊤

@[simp]
theorem breadthIn_eq_finBreadthIn (H : LieSubalgebra F g) (x : g) [FiniteDimensional F H] :
    breadthIn H x = (finBreadthIn H x : ℕ∞) := by
  classical
  have hfin : FiniteDimensional F (LinearMap.range (adIn H x)) :=
    LinearMap.finiteDimensional_range (adIn H x)
  unfold breadthIn
  simp [hfin, finBreadthIn_eq_finrank_range]

/-- Monotonicity of `ℕ∞`-valued breadth under subalgebra inclusion `K ≤ H`. -/
theorem breadthIn_le_breadthIn {K H : LieSubalgebra F g} (hKH : K ≤ H) (x : g) :
    breadthIn K x ≤ breadthIn H x := by
  classical
  have hle : LinearMap.range (adIn K x) ≤ LinearMap.range (adIn H x) := by
    rintro y ⟨k, rfl⟩
    exact ⟨⟨k.1, hKH k.2⟩, by simp⟩
  unfold breadthIn
  split_ifs with hK hH hH
  · exact Nat.cast_le.mpr (Submodule.finrank_mono hle)
  · exact le_top
  · exact False.elim (hK (FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)))
  · exact le_rfl

end Breadth

section GlobalBreadth

/-- The finite-dimensional breadth `b(x) = dim g - dim C_g(x)` of an element `x ∈ g`. -/
noncomputable def finBreadth (F : Type*) {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]
    (x : g) : ℕ :=
  finBreadthIn (⊤ : LieSubalgebra F g) x

/-- `ℕ∞`-valued breadth `b(x) = b_g(x)` of an element `x ∈ g`. -/
noncomputable def breadth (F : Type*) {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]
    (x : g) : ℕ∞ :=
  breadthIn (⊤ : LieSubalgebra F g) x

/-- `ℕ∞`-valued dimension of the derived algebra `g' = [g, g]`. -/
noncomputable def derivedDim (F : Type*) (g : Type*) [Field F] [LieRing g] [LieAlgebra F g] :
    ℕ∞ :=
  let _ := Classical.propDecidable (FiniteDimensional F (LieAlgebra.derivedSeries F g 1))
  if FiniteDimensional F (LieAlgebra.derivedSeries F g 1) then
    (Module.finrank F (LieAlgebra.derivedSeries F g 1) : ℕ∞)
  else
    ⊤

end GlobalBreadth

section BreadthLemmas

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

/-- Unfolding lemma for `finBreadth`. -/
theorem finBreadth_def (x : g) :
    finBreadth F x = finBreadthIn (⊤ : LieSubalgebra F g) x := by
  unfold finBreadth
  rfl

/-- For finite-dimensional `g`, `finBreadth F x` equals `dim (range (ad x))`. -/
theorem finBreadth_eq_finrank_range (x : g) [FiniteDimensional F g] :
    finBreadth F x = Module.finrank F (LinearMap.range (LieAlgebra.ad F g x : g →ₗ[F] g)) := by
  rw [finBreadth_def, finBreadthIn_eq_finrank_range]
  have hrange : LinearMap.range (adIn (⊤ : LieSubalgebra F g) x) =
      LinearMap.range (LieAlgebra.ad F g x : g →ₗ[F] g) := by
    ext y
    simp
  rw [hrange]

/-- For finite-dimensional `g`, `finBreadth F x` equals `dim g - dim (ker (ad x))`. -/
theorem finBreadth_eq_finrank_sub (x : g) [FiniteDimensional F g] :
    finBreadth F x =
      Module.finrank F g -
        Module.finrank F (LinearMap.ker (LieAlgebra.ad F g x : g →ₗ[F] g)) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad F g x : g →ₗ[F] g)
  rw [finBreadth_eq_finrank_range]
  omega

/-- Finite-dimensional breadth with respect to `H` never exceeds global breadth in `g`. -/
theorem finBreadthIn_le_finBreadth [FiniteDimensional F g] (H : LieSubalgebra F g) (x : g) :
    finBreadthIn H x ≤ finBreadth F x :=
  finBreadthIn_le_finBreadthIn le_top x

/-- Equality `finBreadthIn H x = finBreadth F x` holds in finite dimension if and only if
`[x, H] = [x, g]`. -/
theorem finBreadthIn_eq_finBreadth_iff_range_eq [FiniteDimensional F g]
    (H : LieSubalgebra F g) (x : g) :
    finBreadthIn H x = finBreadth F x ↔
      LinearMap.range (adIn H x) = LinearMap.range (LieAlgebra.ad F g x : g →ₗ[F] g) := by
  have hle : LinearMap.range (adIn H x) ≤
      LinearMap.range (LieAlgebra.ad F g x : g →ₗ[F] g) := by
    rintro y ⟨h, rfl⟩
    exact ⟨h.1, by simp⟩
  rw [finBreadthIn_eq_finrank_range, finBreadth_eq_finrank_range]
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle, fun heq => by rw [heq]⟩

/-- Unfolding lemma for `breadth`. -/
theorem breadth_def (x : g) :
    breadth F x = breadthIn (⊤ : LieSubalgebra F g) x := by
  unfold breadth
  rfl

@[simp]
theorem breadth_eq_finBreadth (x : g) [FiniteDimensional F g] :
    breadth F x = (finBreadth F x : ℕ∞) := by
  rw [breadth_def, breadthIn_eq_finBreadthIn, finBreadth_def]

/-- `ℕ∞`-valued breadth with respect to `H` never exceeds global breadth in `g`. -/
theorem breadthIn_le_breadth (H : LieSubalgebra F g) (x : g) :
    breadthIn H x ≤ breadth F x :=
  breadthIn_le_breadthIn le_top x

/-- An element `x ∈ g` has breadth `0` if and only if `x` lies in the center of `g`. -/
theorem breadth_eq_zero_iff_mem_center (x : g) :
    breadth F x = 0 ↔ x ∈ LieAlgebra.center F g := by
  classical
  have hrange : LinearMap.range (adIn (⊤ : LieSubalgebra F g) x) =
      LinearMap.range (LieAlgebra.ad F g x : g →ₗ[F] g) := by
    ext y
    simp
  unfold breadth breadthIn
  rw [hrange]
  split_ifs with hfin
  · norm_cast
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← LinearMap.ker_eq_top,
      Submodule.eq_top_iff', LieModule.mem_maxTrivSubmodule]
    simp only [LinearMap.mem_ker, LieAlgebra.ad_apply]
    exact ⟨fun h y => by rw [← lie_skew, h y, neg_zero],
      fun h y => by rw [← lie_skew, h y, neg_zero]⟩
  · simp only [ENat.top_ne_zero, false_iff]
    intro hx
    apply hfin
    have hbot : LinearMap.range (LieAlgebra.ad F g x : g →ₗ[F] g) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext y
      simp only [LieAlgebra.ad_apply, LinearMap.zero_apply]
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule (R := F) (L := g) (M := g) x).mp hx y,
        neg_zero]
    rw [hbot]
    infer_instance

/-- In finite dimension, `finBreadth F x = 0` if and only if `x` lies in the center of `g`. -/
theorem finBreadth_eq_zero_iff_mem_center [FiniteDimensional F g] (x : g) :
    finBreadth F x = 0 ↔ x ∈ LieAlgebra.center F g := by
  rw [← Nat.cast_inj (R := ℕ∞), ← breadth_eq_finBreadth, Nat.cast_zero,
    breadth_eq_zero_iff_mem_center]

@[simp]
theorem derivedDim_eq_finrank [FiniteDimensional F g] :
    derivedDim F g = (Module.finrank F (LieAlgebra.derivedSeries F g 1) : ℕ∞) := by
  classical
  have hfin : FiniteDimensional F (LieAlgebra.derivedSeries F g 1) := inferInstance
  unfold derivedDim
  simp [hfin]

/-- When `[g, g]` is finite-dimensional, `derivedDim F g` equals `dim [g, g]` even if `g` is
infinite-dimensional. -/
theorem derivedDim_eq_finrank_of_finite
    [hfin : FiniteDimensional F (LieAlgebra.derivedSeries F g 1)] :
    derivedDim F g = (Module.finrank F (LieAlgebra.derivedSeries F g 1) : ℕ∞) := by
  classical
  unfold derivedDim
  simp [hfin]

/-- A Lie algebra is abelian if and only if `derivedDim F g = 0`. -/
theorem derivedDim_eq_zero_iff_isLieAbelian :
    derivedDim F g = 0 ↔ IsLieAbelian g := by
  classical
  have habel_iff : IsLieAbelian g ↔ LieAlgebra.derivedSeries F g 1 = ⊥ := by
    rw [← lie_abelian_iff_equiv_lie_abelian (LieIdeal.topEquiv (R := F) (L := g)),
      LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
  unfold derivedDim
  split_ifs with hfin
  · norm_cast
    change Module.finrank F (LieAlgebra.derivedSeries F g 1).toSubmodule = 0 ↔ IsLieAbelian g
    rw [Submodule.finrank_eq_zero, LieSubmodule.toSubmodule_eq_bot, ← habel_iff]
  · simp only [ENat.top_ne_zero, false_iff]
    intro hab
    apply hfin
    rw [habel_iff.mp hab]
    infer_instance

/-- For any subalgebra `H ≤ g` of a finite-dimensional Lie algebra `g`, `dim H' ≤ dim g'`. -/
theorem finrank_derivedSeries_le_of_le [FiniteDimensional F g] (H : LieSubalgebra F g) :
    Module.finrank F (LieAlgebra.derivedSeries F H 1) ≤
      Module.finrank F (LieAlgebra.derivedSeries F g 1) := by
  let f : LieAlgebra.derivedSeries F H 1 →ₗ[F] g :=
    H.incl.toLinearMap.comp (LieAlgebra.derivedSeries F H 1).toSubmodule.subtype
  have hinj : Function.Injective f := fun a b hab => by
    ext
    exact Subtype.ext_iff.mp (Subtype.coe_injective hab)
  have hrange : LinearMap.range f ≤ (LieAlgebra.derivedSeries F g 1).toSubmodule := by
    rintro y ⟨x, rfl⟩
    have hx : (x.1 : H) ∈ (LieAlgebra.derivedSeries F H 1 : Submodule F H) := x.2
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hx
    change (x.1 : g) ∈ (LieAlgebra.derivedSeries F g 1 : Submodule F g)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, rfl⟩
      rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨(a : g), (b : g), rfl⟩
    · simp
    · intro u v _ _ hu hv
      exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      exact Submodule.smul_mem _ r hu
  calc
    Module.finrank F (LieAlgebra.derivedSeries F H 1)
      = Module.finrank F (LinearMap.range f) :=
        LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hinj)
    _ ≤ Module.finrank F (LieAlgebra.derivedSeries F g 1) :=
        Submodule.finrank_mono hrange

end BreadthLemmas

end Papers.arxiv_1901_09540
