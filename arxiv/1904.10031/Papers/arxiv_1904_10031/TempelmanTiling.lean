module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Boretsky, Jenna Zomback, "A tiling
   property for actions of amenable groups along Tempelman Følner sequences",
   arXiv:1904.10031 (v4), https://arxiv.org/abs/1904.10031. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_1904_10031.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Vitali Covering and Multi-Scale Tiling Along Increasing Tempelman Følner Sequences

Formalization of the Vitali covering lemma and the multi-scale tiling property for
probability-measure-preserving actions of amenable groups along increasing Tempelman Følner
sequences from Boretsky and Zomback, *A tiling property for actions of amenable groups along
Tempelman Følner sequences* (`arXiv:1904.10031v4`), formalized under standard Lean axioms.

## Main declarations

- **Countability from Følner exhaustion**:
  `Papers.arxiv_1904_10031.IsFolnerSeq.countable`.
- **Repaired Vitali covering lemmas**:
  - `Papers.arxiv_1904_10031.vitali_covering_of_free`: set-level Vitali covering on $X$ for a
    free action of $\Gamma$ along an increasing Tempelman Følner sequence when $1 \in F_{l(x)}$
    for every $x \in S$.
  - `Papers.arxiv_1904_10031.vitali_covering_group`: right-translation Vitali covering directly
    in the group $\Gamma$ when $1 \in F_{l(\gamma)}$ for every $\gamma \in S$, requiring no
    freeness assumption on any external action.
- **Sharpness counterexamples for the Vitali covering hypotheses**:
  - `Papers.arxiv_1904_10031.exists_counterexample_vitali_without_one_mem`: an ergodic
    probability-measure-preserving free action on a standard Borel probability space where
    $F_n \ne \emptyset$ for all $n$ and $C = 1$, yet omitting $1 \in F_{l(x)}$ causes the Vitali
    covering inequality to fail.
  - `Papers.arxiv_1904_10031.exists_counterexample_vitali_nonfree`: an ergodic
    probability-measure-preserving action on a standard Borel probability space where $1 \in F_n$
    for all $n$ and $C \le 3$, yet omitting freeness causes the set-level Vitali covering
    inequality on $X$ to fail.
- **Multi-scale Tempelman tiling theorem**:
  `Papers.arxiv_1904_10031.hasTilingProperty_of_isIncreasingTempelmanFolnerSeq`: every
  probability-measure-preserving action (free or non-free) along an increasing Tempelman Følner
  sequence satisfies `HasTilingProperty`.

## Source correspondence

- `main.tex`, Section 4:
  - Vitali covering (Lemma 6, lines 329–338).
  - Tiling property along increasing Tempelman Følner sequences (Lemma 5, lines 321–323 and
    346–431).

## Formalization notes

1. **Implicit hypotheses in the set-level Vitali covering lemma (Lemma 6, `arXiv:1904.10031v4`,
   lines 329–338)**: The proof of Lemma 6 uses two tacit properties at each greedy step
   $t = l(x_j)$: first, that $x_j \in F_t^{-1} F_t \cdot x_j$ and
   $F_t \cdot x_j \subseteq F_t^{-1} F_t \cdot x_j$ (guaranteed when $1 \in F_{l(x)}$ for
   $x \in S$, which holds eventually along any increasing Følner sequence); second, that each
   orbit tile $F_t \cdot x_j \subseteq X$ has cardinality $|F_t|$ (guaranteed when the action is
   free, or when working with right translates $F_t \cdot \{\gamma\}$ inside $\Gamma$). The
   theorems `exists_counterexample_vitali_without_one_mem` and
   `exists_counterexample_vitali_nonfree` show on genuine standard Borel probability spaces with
   ergodic probability-measure-preserving actions that neither hypothesis can be omitted from the
   set-level statement on $X$. Meanwhile, pulling the multi-scale Vitali construction back to right
   translates in $\Gamma$ via `vitali_covering_group` and `isTiledUpTo_of_group_tiles` establishes
   Lemma 5 unconditionally for all (free or non-free) probability-measure-preserving actions once
   $L_0$ is chosen large enough that $1 \in F_n$ for all $n \ge L_0$.
2. **Boundary index shift in step (3) of the proof of Lemma 5 (`arXiv:1904.10031v4`,
   lines 409–415)**: In bounding $|\partial_{F_{R_{r-k}}} K_j|$ for $j < k$, the tiles forming
   $K_j$ have scales at least $L_{r-j} = L_{(r-j-1)+1}$, where $L_{(r-j-1)+1}$ controls
   $F_{R_{r-j-1}}$-boundaries rather than $F_{R_{r-j}}$-boundaries. Since $r - k \le r - j - 1$ for
   all $j < k$, monotonicity of $\partial_R$ in $R$ (`setBoundary_mono_left`) bounds
   $|\partial_{F_{R_{r-k}}} K_j| \le |\partial_{F_{R_{r-j-1}}} K_j|$ directly and yields the stated
   $\eta |T|$ bound cleanly.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace Papers.arxiv_1904_10031

/-! ### 1. Vitali Covering Lemmas (Free Actions and Group Right Translations) -/

section VitaliCovering

/-- Every group admitting a Følner sequence is countable, since $\Gamma = \bigcup_{n \in \mathbb{N}}
F_n$ is a countable union of finite sets. -/
theorem IsFolnerSeq.countable {Γ : Type*} [Group Γ] {F : ℕ → Finset Γ}
    (hF : IsFolnerSeq F) : Countable Γ := by
  have huniv : (Set.univ : Set Γ).Countable := by
    rw [← hF.iUnion_eq_univ]
    exact Set.countable_iUnion fun n ↦ (F n).countable_toSet
  exact Set.countable_univ_iff.mp huniv

private lemma orbit_singleton_eq_image {Γ X : Type*} [SMul Γ X] (A : Set Γ) (x : X) :
    A • ({x} : Set X) = (· • x) '' A := by
  ext y
  simp only [Set.mem_smul, Set.mem_singleton_iff, Set.mem_image]
  exact ⟨fun ⟨g, hg, _, hz, h⟩ ↦ ⟨g, hg, hz ▸ h⟩, fun ⟨g, hg, h⟩ ↦ ⟨g, hg, x, rfl, h⟩⟩

private lemma finite_orbit_singleton {Γ X : Type*} [SMul Γ X] {A : Set Γ} (hA : A.Finite)
    (x : X) : (A • ({x} : Set X)).Finite := by
  rw [orbit_singleton_eq_image]
  exact hA.image (· • x)

private lemma ncard_disjoint_list_biUnion {α β : Type*} (L : List α) (f : α → Set β)
    (hfin : ∀ a ∈ L, (f a).Finite) (hdisj : (L.map f).Pairwise Disjoint) :
    (⋃ a ∈ L, f a).ncard = (L.map fun a ↦ (f a).ncard).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨hatl, htl_disj⟩ := List.pairwise_cons.mp hdisj
    have hfin_a : (f a).Finite := hfin a List.mem_cons_self
    have hfin_tl : ∀ b ∈ tl, (f b).Finite := fun b hb ↦ hfin b (List.mem_cons_of_mem _ hb)
    have hfin_u : (⋃ b ∈ tl, f b).Finite :=
      tl.finite_toSet.biUnion fun b hb ↦ hfin_tl b (by simpa using hb)
    have hdisj_u : Disjoint (f a) (⋃ b ∈ tl, f b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hatl (f b) (List.mem_map_of_mem hb)
    have hunion : (⋃ x ∈ a :: tl, f x) = f a ∪ ⋃ b ∈ tl, f b := by
      ext y; simp
    rw [hunion, Set.ncard_union_eq hdisj_u hfin_a hfin_u, List.map_cons, List.sum_cons,
      ih hfin_tl htl_disj]

private lemma finite_list_biUnion {α β : Type*} (L : List α) (f : α → Set β)
    (hfin : ∀ a ∈ L, (f a).Finite) : (⋃ a ∈ L, f a).Finite :=
  L.finite_toSet.biUnion fun a ha ↦ hfin a (by simpa using ha)

private lemma ncard_list_biUnion_le {α β : Type*} (L : List α) (f : α → Set β) :
    (⋃ a ∈ L, f a).ncard ≤ (L.map fun a ↦ (f a).ncard).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have hunion : (⋃ x ∈ a :: tl, f x) = f a ∪ ⋃ b ∈ tl, f b := by ext y; simp
    rw [hunion, List.map_cons, List.sum_cons]
    exact (Set.ncard_union_le (f a) (⋃ b ∈ tl, f b)).trans (Nat.add_le_add_left ih _)

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℕ)
    (hle : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a List.mem_cons_self)
      (ih fun b hb ↦ hle b (List.mem_cons_of_mem _ hb))

private lemma list_sum_map_const_mul {α : Type*} (L : List α) (c : ℕ) (f : α → ℕ) :
    (L.map fun a ↦ c * f a).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- **Set-level Vitali covering lemma for free actions**: let $\Gamma$ act freely on $X$ and let
$F : \mathbb{N} \to \mathrm{Finset}\,\Gamma$ be an increasing Tempelman Følner sequence with
Tempelman constant $C$. Given $l : X \to \mathbb{N}$ and a finite set $S \subseteq X$ such that
$1 \in F_{l(x)}$ for every $x \in S$, there exists a duplicate-free list `centers` of elements of
$S$ whose orbit tiles $F_{l(x)} \cdot \{x\}$ are pairwise disjoint and whose union $K$ satisfies
$|K| = \sum_{x \in \mathrm{centers}} |F_{l(x)}|$ and $|S \cup K| \le C |K|$ (equivalently,
$|S \cup K| / C \le |K|$). -/
theorem vitali_covering_of_free {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (hfree : ∀ (g : Γ) (y : X), g • y = y → g = 1)
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    (l : X → ℕ) (S : Finset X) (hone : ∀ x ∈ S, (1 : Γ) ∈ F (l x)) :
    ∃ centers : List X,
      centers.Nodup ∧
      (∀ x ∈ centers, x ∈ S) ∧
      (centers.map fun x ↦ (F (l x) : Set Γ) • ({x} : Set X)).Pairwise Disjoint ∧
      (⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard =
        (centers.map fun x ↦ (F (l x)).card).sum ∧
      ((S : Set X) ∪ ⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard ≤
        tempelmanConstant F *
          (⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard ∧
      (((S : Set X) ∪ ⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
          (tempelmanConstant F : ℝ) ≤
        ((⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) := by
  classical
  let tile : X → Set X := fun x ↦ (F (l x) : Set Γ) • ({x} : Set X)
  let thick : X → Set X := fun x ↦ ((F (l x) : Set Γ)⁻¹ * (F (l x) : Set Γ)) • ({x} : Set X)
  have hinj : ∀ x : X, Function.Injective (· • x : Γ → X) := fun x g₁ g₂ h ↦ by
    have h' : g₁ • x = g₂ • x := h
    have h1 : (g₁⁻¹ * g₂) • x = x := by
      rw [mul_smul, ← h', inv_smul_smul]
    exact eq_of_inv_mul_eq_one (hfree (g₁⁻¹ * g₂) x h1)
  have htile_fin : ∀ x : X, (tile x).Finite := fun x ↦
    finite_orbit_singleton (F (l x)).finite_toSet x
  have hthick_fin : ∀ x : X, (thick x).Finite := fun x ↦
    finite_orbit_singleton ((F (l x)).finite_toSet.inv.mul (F (l x)).finite_toSet) x
  have htile_ncard : ∀ x : X, (tile x).ncard = (F (l x)).card := fun x ↦ by
    dsimp only [tile]
    rw [orbit_singleton_eq_image, Set.ncard_image_of_injective _ (hinj x), Set.ncard_coe_finset]
  have hthick_ncard : ∀ x : X, (thick x).ncard ≤ tempelmanConstant F * (F (l x)).card := fun x ↦ by
    dsimp only [thick]
    rw [orbit_singleton_eq_image]
    exact (Set.ncard_image_le ((F (l x)).finite_toSet.inv.mul (F (l x)).finite_toSet)).trans
      (hF.ncard_inv_mul_le (l x))
  have hself_thick : ∀ {x : X}, (1 : Γ) ∈ F (l x) → x ∈ thick x := fun {x} h1 ↦ by
    dsimp only [thick]
    rw [orbit_singleton_eq_image]
    exact ⟨1, Set.mem_mul.mpr ⟨1⁻¹, Set.mem_inv.mpr (by simpa using h1), 1, h1, by simp⟩,
      one_smul Γ x⟩
  have htile_sub_thick : ∀ {x : X}, (1 : Γ) ∈ F (l x) → tile x ⊆ thick x := fun {x} h1 y hy ↦ by
    dsimp only [tile, thick] at hy ⊢
    rw [orbit_singleton_eq_image] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨a, Set.mem_mul.mpr ⟨1⁻¹, Set.mem_inv.mpr (by simpa using h1), a, ha, by simp⟩, rfl⟩
  have hdisj_step : ∀ {x₀ x₁ : X}, l x₁ ≤ l x₀ → x₁ ∉ thick x₀ → Disjoint (tile x₀) (tile x₁) := by
    intro x₀ x₁ hle hnot
    rw [Set.disjoint_left]
    intro y hy₀ hy₁
    dsimp only [tile] at hy₀ hy₁
    rw [orbit_singleton_eq_image] at hy₀ hy₁
    obtain ⟨a, ha, rfl⟩ := hy₀
    obtain ⟨b, hb, hbeq⟩ := hy₁
    apply hnot
    dsimp only [thick]
    rw [orbit_singleton_eq_image]
    refine ⟨b⁻¹ * a, Set.mem_mul.mpr ⟨b⁻¹, Set.mem_inv.mpr ?_, a, ha, rfl⟩, ?_⟩
    · simpa using hF.2 hle hb
    · dsimp at hbeq ⊢
      rw [mul_smul, ← hbeq, inv_smul_smul]
  have hgreedy : ∀ n : ℕ, ∀ R : Finset X, R.card = n → (∀ x ∈ R, (1 : Γ) ∈ F (l x)) →
      ∃ centers : List X,
        centers.Nodup ∧
        (∀ x ∈ centers, x ∈ R) ∧
        (centers.map tile).Pairwise Disjoint ∧
        (R : Set X) ⊆ ⋃ x ∈ centers, thick x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro R hRcard honeR
      by_cases hRne : R.Nonempty
      · obtain ⟨x₀, hx₀R, hmax⟩ := Finset.exists_max_image R l hRne
        let R' : Finset X := R.filter fun x ↦ x ∉ thick x₀
        have hx₀_thick : x₀ ∈ thick x₀ := hself_thick (honeR x₀ hx₀R)
        have hx₀_notMem : x₀ ∉ R' := fun hmem ↦ (Finset.mem_filter.mp hmem).2 hx₀_thick
        have hssub : R' ⊂ R :=
          Finset.ssubset_iff_of_subset (Finset.filter_subset _ R) |>.mpr ⟨x₀, hx₀R, hx₀_notMem⟩
        have hcard_lt : R'.card < n := hRcard ▸ Finset.card_lt_card hssub
        have honeR' : ∀ x ∈ R', (1 : Γ) ∈ F (l x) :=
          fun x hx ↦ honeR x (Finset.mem_filter.mp hx).1
        obtain ⟨tl, htl_nodup, htl_mem, htl_disj, htl_cov⟩ := ih R'.card hcard_lt R' rfl honeR'
        refine ⟨x₀ :: tl, ?_, ?_, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨fun hx₀tl ↦ hx₀_notMem (htl_mem x₀ hx₀tl), htl_nodup⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact hx₀R
          · exact (Finset.mem_filter.mp (htl_mem x hxtl)).1
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun A hA ↦ ?_, htl_disj⟩
          obtain ⟨x₁, hx₁tl, rfl⟩ := List.mem_map.mp hA
          have hx₁R' := htl_mem x₁ hx₁tl
          have hx₁R := (Finset.mem_filter.mp hx₁R').1
          have hx₁_not := (Finset.mem_filter.mp hx₁R').2
          exact hdisj_step (hmax x₁ hx₁R) hx₁_not
        · intro z hzR
          by_cases hz : z ∈ thick x₀
          · exact Set.mem_iUnion₂.mpr ⟨x₀, List.mem_cons_self, hz⟩
          · have hzR' : z ∈ (R' : Set X) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hzR, hz⟩)
            obtain ⟨x₁, hx₁tl, hzx₁⟩ := Set.mem_iUnion₂.mp (htl_cov hzR')
            exact Set.mem_iUnion₂.mpr ⟨x₁, List.mem_cons_of_mem _ hx₁tl, hzx₁⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hRne
        subst hRne
        exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil, by simp⟩
  obtain ⟨centers, hnodup, hmemS, hdisj, hScov⟩ := hgreedy S.card S rfl hone
  let K : Set X := ⋃ x ∈ centers, tile x
  let D : Set X := ⋃ x ∈ centers, thick x
  have hK_ncard : K.ncard = (centers.map fun x ↦ (F (l x)).card).sum := by
    have h1 := ncard_disjoint_list_biUnion centers tile (fun x _ ↦ htile_fin x) hdisj
    have hmap : (centers.map fun x ↦ (tile x).ncard) = centers.map fun x ↦ (F (l x)).card :=
      List.map_congr_left fun x _ ↦ htile_ncard x
    exact h1.trans (congrArg List.sum hmap)
  have hK_sub_D : K ⊆ D := fun y hy ↦ by
    obtain ⟨x, hxc, hyx⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨x, hxc, htile_sub_thick (hone x (hmemS x hxc)) hyx⟩
  have hD_fin : D.Finite := finite_list_biUnion centers thick fun x _ ↦ hthick_fin x
  have hSK_le : ((S : Set X) ∪ K).ncard ≤ tempelmanConstant F * K.ncard := by
    calc
      ((S : Set X) ∪ K).ncard
          ≤ D.ncard := Set.ncard_le_ncard (Set.union_subset hScov hK_sub_D) hD_fin
      _ ≤ (centers.map fun x ↦ (thick x).ncard).sum := ncard_list_biUnion_le centers thick
      _ ≤ (centers.map fun x ↦ tempelmanConstant F * (F (l x)).card).sum :=
        list_sum_map_le centers _ _ fun x _ ↦ hthick_ncard x
      _ = tempelmanConstant F * (centers.map fun x ↦ (F (l x)).card).sum :=
        list_sum_map_const_mul centers (tempelmanConstant F) _
      _ = tempelmanConstant F * K.ncard := by rw [hK_ncard]
  have hCpos : (0 : ℝ) < (tempelmanConstant F : ℝ) :=
    Nat.cast_pos.mpr (tempelmanConstant_pos hF.1)
  have hSK_div : (((S : Set X) ∪ K).ncard : ℝ) / (tempelmanConstant F : ℝ) ≤ (K.ncard : ℝ) := by
    rw [div_le_iff₀ hCpos, mul_comm]
    exact_mod_cast hSK_le
  exact ⟨centers, hnodup, hmemS, hdisj, hK_ncard, hSK_le, hSK_div⟩

/-- **Group right-translation Vitali covering lemma**: for any group $\Gamma$, increasing Tempelman
Følner sequence $F : \mathbb{N} \to \mathrm{Finset}\,\Gamma$, scale map $l : \Gamma \to
\mathbb{N}$, and finite set $S \subseteq \Gamma$ satisfying $1 \in F_{l(\gamma)}$ for every
$\gamma \in S$, there exists a duplicate-free list `centers` of elements of $S$ whose right
translates $F_{l(\gamma)} \cdot \{\gamma\}$ are pairwise disjoint and whose union $K$ satisfies
$|K| = \sum_{\gamma \in \mathrm{centers}} |F_{l(\gamma)}|$ and $|S \cup K| \le C |K|$ (equivalently,
$|S \cup K| / C \le |K|$). -/
theorem vitali_covering_group {Γ : Type*} [Group Γ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F)
    (l : Γ → ℕ) (S : Finset Γ) (hone : ∀ γ ∈ S, (1 : Γ) ∈ F (l γ)) :
    ∃ centers : List Γ,
      centers.Nodup ∧
      (∀ γ ∈ centers, γ ∈ S) ∧
      (centers.map fun γ ↦ (F (l γ) : Set Γ) * ({γ} : Set Γ)).Pairwise Disjoint ∧
      (⋃ γ ∈ centers, (F (l γ) : Set Γ) * ({γ} : Set Γ)).ncard =
        (centers.map fun γ ↦ (F (l γ)).card).sum ∧
      ((S : Set Γ) ∪ ⋃ γ ∈ centers, (F (l γ) : Set Γ) * ({γ} : Set Γ)).ncard ≤
        tempelmanConstant F *
          (⋃ γ ∈ centers, (F (l γ) : Set Γ) * ({γ} : Set Γ)).ncard ∧
      (((S : Set Γ) ∪ ⋃ γ ∈ centers, (F (l γ) : Set Γ) * ({γ} : Set Γ)).ncard : ℝ) /
          (tempelmanConstant F : ℝ) ≤
        ((⋃ γ ∈ centers, (F (l γ) : Set Γ) * ({γ} : Set Γ)).ncard : ℝ) := by
  simpa only [smul_eq_mul] using
    vitali_covering_of_free (X := Γ)
      (fun g y h ↦ mul_right_cancel ((show g * y = y from h).trans (one_mul y).symm))
      hF l S hone

end VitaliCovering

/-! ### 2. Sharpness Counterexamples for the Vitali Covering Hypotheses -/

section VitaliCounterexamples

/-- Uniform probability measure on a nonempty finite discrete measurable space $X$. -/
private def uniformFiniteMeasure (X : Type*) [Fintype X] [MeasurableSpace X] : Measure X :=
  ((Fintype.card X : ℝ≥0∞)⁻¹) • ∑ x : X, Measure.dirac x

private lemma uniformFiniteMeasure_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (s : Set X) :
    uniformFiniteMeasure X s =
      (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x : X, s.indicator 1 x := by
  simp [uniformFiniteMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete]

private lemma isProbabilityMeasure_uniformFiniteMeasure (X : Type*) [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    IsProbabilityMeasure (uniformFiniteMeasure X) := by
  refine ⟨?_⟩
  rw [uniformFiniteMeasure_apply]
  have hcard_ne_zero : (Fintype.card X : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := X)
  have hcard_ne_top : (Fintype.card X : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp [ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top]

private lemma measurableConstSMul_of_discrete (Γ X : Type*) [SMul Γ X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] : MeasurableConstSMul Γ X :=
  ⟨fun _ _ _ ↦ MeasurableSet.of_discrete⟩

private lemma smulInvariantMeasure_uniformFiniteMeasure (Γ X : Type*) [Group Γ] [MulAction Γ X]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    SMulInvariantMeasure Γ X (uniformFiniteMeasure X) := by
  refine ⟨fun g s _ ↦ ?_⟩
  rw [uniformFiniteMeasure_apply, uniformFiniteMeasure_apply]
  congr 1
  have hcomp : ∑ x : X, ((g • ·) ⁻¹' s).indicator (1 : X → ℝ≥0∞) x =
      ∑ x : X, s.indicator (1 : X → ℝ≥0∞) (MulAction.toPerm g x) :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : g • x ∈ s <;> simp [MulAction.toPerm_apply, hx]
  rw [hcomp, Equiv.sum_comp (MulAction.toPerm g)]

private lemma uniformFiniteMeasure_singleton_ne_zero {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (x : X) :
    uniformFiniteMeasure X ({x} : Set X) ≠ 0 := by
  classical
  rw [uniformFiniteMeasure_apply]
  have hcard_ne_top : (Fintype.card X : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinv_ne_zero : (Fintype.card X : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hcard_ne_top
  have hsum_ge : (1 : ℝ≥0∞) ≤ ∑ y : X, ({x} : Set X).indicator 1 y := by
    calc
      (1 : ℝ≥0∞) = ({x} : Set X).indicator 1 x := by simp
      _ ≤ ∑ y : X, ({x} : Set X).indicator 1 y :=
        Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ x)
  exact mul_ne_zero hinv_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one hsum_ge))

private lemma ergodicSMul_uniformFiniteMeasure (Γ X : Type*) [Group Γ] [MulAction Γ X]
    [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (htrans : ∀ x y : X, ∃ g : Γ, g • x = y) :
    ErgodicSMul Γ X (uniformFiniteMeasure X) := by
  let _ : SMulInvariantMeasure Γ X (uniformFiniteMeasure X) :=
    smulInvariantMeasure_uniformFiniteMeasure Γ X
  refine ⟨fun {s} _ hs ↦ ?_⟩
  have hinv : ∀ g : Γ, (g • ·) ⁻¹' s = s := fun g ↦ by
    ext x
    by_contra hdiff
    have hμ0 : uniformFiniteMeasure X {a | ¬(a ∈ (g • ·) ⁻¹' s ↔ a ∈ s)} = 0 :=
      ae_iff.mp (Filter.eventuallyEqSet_iff.mp (hs g))
    have hle : uniformFiniteMeasure X ({x} : Set X) ≤
        uniformFiniteMeasure X {a | ¬(a ∈ (g • ·) ⁻¹' s ↔ a ∈ s)} :=
      measure_mono (Set.singleton_subset_iff.mpr hdiff)
    exact uniformFiniteMeasure_singleton_ne_zero x (nonpos_iff_eq_zero.mp (hμ0 ▸ hle))
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨g, hg⟩ := htrans y x₀
      have hy : y ∈ (g • ·) ⁻¹' s := by simpa [Set.mem_preimage, hg] using hx₀
      rwa [hinv g] at hy
    subst huniv
    exact Filter.eventuallyEmptyOrUniv_iff'.mpr (Or.inr Filter.EventuallyEqSet.rfl)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact Filter.eventuallyEmptyOrUniv_iff'.mpr (Or.inl Filter.EventuallyEqSet.rfl)

private lemma isDiscreteAmenable_of_finite (Γ : Type*) [Group Γ] [Finite Γ] :
    IsDiscreteAmenable Γ := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  refine ⟨fun _ ↦ Finset.univ, ⟨fun _ ↦ Finset.univ_nonempty, ?_, fun R ↦ ?_⟩⟩
  · ext g; simp
  · simp [setBoundary_univ_right]

/-- Local two-point carrier wrapping `Bool` so counterexample instances remain private. -/
private structure VitaliTwoSpace where
  val : Bool
  deriving DecidableEq

private instance : Fintype VitaliTwoSpace :=
  Fintype.ofEquiv Bool
    { toFun := VitaliTwoSpace.mk
      invFun := VitaliTwoSpace.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private instance : Nonempty VitaliTwoSpace := ⟨⟨false⟩⟩

private instance : Countable VitaliTwoSpace := Finite.to_countable

private instance : MeasurableSpace VitaliTwoSpace := ⊤

private instance : DiscreteMeasurableSpace VitaliTwoSpace := ⟨fun _ ↦ trivial⟩

private instance : SMul (Multiplicative (ZMod 2)) VitaliTwoSpace where
  smul g x := if g = 1 then x else ⟨!x.val⟩

private instance : MulAction (Multiplicative (ZMod 2)) VitaliTwoSpace where
  one_smul := by decide
  mul_smul := by decide

/-- **Necessity of $1 \in F_{l(x)}$ in the Vitali covering lemma**: there exist a countable discrete
amenable group $\Gamma$, a standard Borel probability space $(X, \mu)$ with a free, ergodic,
probability-measure-preserving action of $\Gamma$, an increasing Tempelman Følner sequence $F$ with
$F_n \ne \emptyset$ for all $n$ and Tempelman constant $C = 1$, a scale map $l : X \to \mathbb{N}$,
and a nonempty finite subset $S \subseteq X$ such that no subset $T \subseteq S$ (nor any list
`centers` in $S$) yields a union $K = \bigcup_{x \in T} F_{l(x)} \cdot \{x\}$ satisfying
$|S \cup K| / C \le |K|$. -/
theorem exists_counterexample_vitali_without_one_mem :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MeasurableSpace X)
      (_ : StandardBorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : MulAction Γ X) (_ : MeasurableConstSMul Γ X) (_ : SMulInvariantMeasure Γ X μ)
      (_ : ErgodicSMul Γ X μ) (F : ℕ → Finset Γ) (l : X → ℕ) (S : Finset X),
      IsDiscreteAmenable Γ ∧
      (∀ (g : Γ) (y : X), g • y = y → g = 1) ∧
      (∀ n, (F n).Nonempty) ∧
      IsIncreasingTempelmanFolnerSeq F ∧
      tempelmanConstant F = 1 ∧
      S.Nonempty ∧
      (¬ ∃ T : Set X, T ⊆ (S : Set X) ∧
        (((S : Set X) ∪ ⋃ x ∈ T, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
          (tempelmanConstant F : ℝ) ≤
        ((⋃ x ∈ T, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ)) ∧
      (¬ ∃ centers : List X, (∀ x ∈ centers, x ∈ S) ∧
        (((S : Set X) ∪ ⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
          (tempelmanConstant F : ℝ) ≤
        ((⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ)) := by
  let Γ := Multiplicative (ZMod 2)
  let X := VitaliTwoSpace
  let μ : Measure X := uniformFiniteMeasure X
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFiniteMeasure X
  have hmeas_smul : MeasurableConstSMul Γ X := measurableConstSMul_of_discrete Γ X
  have hinv_μ : SMulInvariantMeasure Γ X μ := smulInvariantMeasure_uniformFiniteMeasure Γ X
  have htrans : ∀ x y : X, ∃ g : Γ, g • x = y := by decide
  have herg : ErgodicSMul Γ X μ := ergodicSMul_uniformFiniteMeasure Γ X htrans
  have hfree : ∀ (g : Γ) (y : X), g • y = y → g = 1 := by decide
  let g₁ : Γ := Multiplicative.ofAdd (1 : ZMod 2)
  let F : ℕ → Finset Γ
    | 0 => {g₁}
    | _ + 1 => Finset.univ
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
    cases n with
    | zero => exact ⟨g₁, Finset.mem_singleton_self g₁⟩
    | succ _ => exact Finset.univ_nonempty
  have hF_mono : Monotone F := fun m n hmn ↦ by
    cases n with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm0
      exact Finset.Subset.refl _
    | succ _ => exact Finset.subset_univ _
  have hF_folner : IsFolnerSeq F := by
    refine ⟨hF_ne, Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr ⟨1, Finset.mem_univ g⟩,
      fun R ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    simp [F, setBoundary_univ_right]
  have hF_bound1 : IsTempelmanBound F 1 := by
    rw [isTempelmanBound_iff_of_monotone hF_mono]
    intro n
    cases n with
    | zero =>
      have hset : ((F 0 : Set Γ)⁻¹ * (F 0 : Set Γ)) = ({1} : Set Γ) := by
        simp [F, Set.inv_singleton]
      rw [hset, Set.ncard_singleton]
      simp [F]
    | succ k =>
      calc
        ((F (k + 1) : Set Γ)⁻¹ * (F (k + 1) : Set Γ)).ncard
            ≤ (Set.univ : Set Γ).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = 1 * (F (k + 1)).card := by simp [F, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hF_inc_temp : IsIncreasingTempelmanFolnerSeq F := ⟨⟨hF_folner, 1, hF_bound1⟩, hF_mono⟩
  have hC_eq : tempelmanConstant F = 1 :=
    le_antisymm (tempelmanConstant_le hF_bound1) (tempelmanConstant_pos hF_inc_temp.1)
  let x₀ : X := ⟨false⟩
  let x₁ : X := ⟨true⟩
  let S : Finset X := {x₀}
  let l : X → ℕ := fun _ ↦ 0
  have htile_x₀ : (F (l x₀) : Set Γ) • ({x₀} : Set X) = {x₁} := by
    have hg₁ : g₁ • x₀ = x₁ := by decide
    ext y
    simp [F, l, hg₁]
  have hno_set : ¬ ∃ T : Set X, T ⊆ (S : Set X) ∧
      (((S : Set X) ∪ ⋃ x ∈ T, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
        (tempelmanConstant F : ℝ) ≤
      ((⋃ x ∈ T, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) := by
    rintro ⟨T, hTS, hineq⟩
    rw [hC_eq, Nat.cast_one, div_one] at hineq
    by_cases hx₀T : x₀ ∈ T
    · have hTS' : T ⊆ {x₀} := by simpa [S] using hTS
      have hTeq : T = {x₀} := Set.Subset.antisymm hTS' (Set.singleton_subset_iff.mpr hx₀T)
      have hK : (⋃ x ∈ T, (F (l x) : Set Γ) • ({x} : Set X)) = {x₁} := by
        rw [hTeq, Set.biUnion_singleton, htile_x₀]
      have hSK : (S : Set X) ∪ {x₁} = {x₀, x₁} := by simp [S, Set.pair_comm]
      have hne01 : x₀ ≠ x₁ := by decide
      rw [hK, hSK, Set.ncard_pair hne01, Set.ncard_singleton] at hineq
      norm_num at hineq
    · have hTeq : T = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
        hx₀T ((by simpa [S] using hTS hy : y = x₀) ▸ hy)
      rw [hTeq] at hineq
      simp [S] at hineq
      norm_num at hineq
  have hno_list : ¬ ∃ centers : List X, (∀ x ∈ centers, x ∈ S) ∧
      (((S : Set X) ∪ ⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
        (tempelmanConstant F : ℝ) ≤
      ((⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) := by
    rintro ⟨centers, hmem, hineq⟩
    exact hno_set ⟨{x | x ∈ centers}, fun x hx ↦ hmem x hx, by simpa using hineq⟩
  exact ⟨Γ, X, inferInstance, inferInstance, inferInstance, inferInstance, μ, hprob,
    inferInstance, hmeas_smul, hinv_μ, herg, F, l, S, isDiscreteAmenable_of_finite Γ,
    hfree, hF_ne, hF_inc_temp, hC_eq, ⟨x₀, Finset.mem_singleton_self x₀⟩, hno_set, hno_list⟩

/-- Local eight-point carrier wrapping `Fin 8` so counterexample instances remain private. -/
private structure VitaliEightSpace where
  val : Fin 8
  deriving DecidableEq

private instance : Fintype VitaliEightSpace :=
  Fintype.ofEquiv (Fin 8)
    { toFun := VitaliEightSpace.mk
      invFun := VitaliEightSpace.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

private instance : Nonempty VitaliEightSpace := ⟨⟨0⟩⟩
private instance : Countable VitaliEightSpace := Finite.to_countable
private instance : MeasurableSpace VitaliEightSpace := ⊤
private instance : DiscreteMeasurableSpace VitaliEightSpace := ⟨fun _ ↦ trivial⟩
private instance : SMul (Equiv.Perm (Fin 8)) VitaliEightSpace := ⟨fun σ x ↦ ⟨σ x.val⟩⟩
private instance : MulAction (Equiv.Perm (Fin 8)) VitaliEightSpace :=
  { one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }

/-- **Necessity of freeness in the set-level Vitali covering lemma on $X$**: there exist a countable
discrete amenable group $\Gamma$, a standard Borel probability space $(X, \mu)$ with an ergodic
probability-measure-preserving action of $\Gamma$, an increasing Tempelman Følner sequence $F$
satisfying $1 \in F_n$ for all $n$ and Tempelman constant $C \le 3$, a scale map
$l : X \to \mathbb{N}$, and a nonempty finite subset $S \subseteq X$ such that no list `centers` in
$S$ with pairwise disjoint orbit tiles $F_{l(x)} \cdot \{x\}$ (and no pairwise disjoint collection
$\mathcal{C}$ of tiles of the form $F_{l(x)} \cdot \{x\}$ with $x \in S$) has union $K$ satisfying
$|S \cup K| / C \le |K|$. -/
theorem exists_counterexample_vitali_nonfree :
    ∃ (Γ X : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MeasurableSpace X)
      (_ : StandardBorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (_ : MulAction Γ X) (_ : MeasurableConstSMul Γ X) (_ : SMulInvariantMeasure Γ X μ)
      (_ : ErgodicSMul Γ X μ) (F : ℕ → Finset Γ) (l : X → ℕ) (S : Finset X),
      IsDiscreteAmenable Γ ∧
      (∀ n, (1 : Γ) ∈ F n) ∧
      IsIncreasingTempelmanFolnerSeq F ∧
      tempelmanConstant F ≤ 3 ∧
      S.Nonempty ∧
      (¬ ∃ centers : List X,
        (∀ x ∈ centers, x ∈ S) ∧
        (centers.map fun x ↦ (F (l x) : Set Γ) • ({x} : Set X)).Pairwise Disjoint ∧
        (((S : Set X) ∪ ⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
          (tempelmanConstant F : ℝ) ≤
        ((⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ)) ∧
      (¬ ∃ 𝒞 : Set (Set X),
        (∀ A ∈ 𝒞, ∃ x ∈ S, A = (F (l x) : Set Γ) • ({x} : Set X)) ∧
        𝒞.PairwiseDisjoint id ∧
        (((S : Set X) ∪ ⋃₀ 𝒞).ncard : ℝ) / (tempelmanConstant F : ℝ) ≤
          ((⋃₀ 𝒞).ncard : ℝ)) := by
  let Γ := Equiv.Perm (Fin 8)
  let X := VitaliEightSpace
  let μ : Measure X := uniformFiniteMeasure X
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFiniteMeasure X
  have hmeas_smul : MeasurableConstSMul Γ X := measurableConstSMul_of_discrete Γ X
  have hinv_μ : SMulInvariantMeasure Γ X μ := smulInvariantMeasure_uniformFiniteMeasure Γ X
  have htrans : ∀ x y : X, ∃ σ : Γ, σ • x = y := fun x y ↦
    ⟨Equiv.swap x.val y.val, congrArg VitaliEightSpace.mk (Equiv.swap_apply_left x.val y.val)⟩
  have herg : ErgodicSMul Γ X μ := ergodicSMul_uniformFiniteMeasure Γ X htrans
  let H : ℕ → Finset Γ := fun j ↦
    Finset.univ.filter fun σ : Γ ↦ ∀ i : Fin 8, i.val ≤ 6 - j → σ i = i
  let τ : ∀ j : ℕ, j < 7 → Γ := fun j hj ↦ Equiv.swap ⟨6 - j, by omega⟩ ⟨7, by omega⟩
  let F : ℕ → Finset Γ := fun n ↦ if hn : n < 7 then insert (τ n hn) (H n) else Finset.univ
  have hH_one : ∀ j, (1 : Γ) ∈ H j := fun j ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
  have hH_inv : ∀ {j : ℕ} {σ : Γ}, σ ∈ H j → σ⁻¹ ∈ H j := by
    intro j σ hσ
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i hi
    calc
      σ⁻¹ i = (σ⁻¹ * σ) i := by rw [Equiv.Perm.mul_apply, hσ i hi]
      _ = i := by rw [inv_mul_cancel]; rfl
  have hH_mul : ∀ {j : ℕ} {σ₁ σ₂ : Γ}, σ₁ ∈ H j → σ₂ ∈ H j → σ₁ * σ₂ ∈ H j := by
    intro j σ₁ σ₂ hσ₁ hσ₂
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂ ⊢
    exact fun i hi ↦ by rw [Equiv.Perm.mul_apply, hσ₂ i hi, hσ₁ i hi]
  have hH_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → H j₁ ⊆ H j₂ := by
    intro j₁ j₂ hj σ hσ
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact fun i hi ↦ hσ i (by omega)
  have hτ_mem_succ : ∀ j (hj : j < 7), j + 1 < 7 → τ j hj ∈ H (j + 1) := by
    intro j hj hjsucc
    simp only [H, τ, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    refine Equiv.swap_apply_of_ne_of_ne (fun heq ↦ ?_) (fun heq ↦ ?_)
    · have hval : i.val = 6 - j := congrArg Fin.val heq; omega
    · have hval : i.val = 7 := congrArg Fin.val heq; omega
  have hF_one : ∀ n, (1 : Γ) ∈ F n := fun n ↦ by
    dsimp only [F]
    split_ifs with hn
    · exact Finset.mem_insert_of_mem (hH_one n)
    · exact Finset.mem_univ 1
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [F]
    split_ifs with hn₁ hn₂
    · exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_insert_of_mem (hτ_mem_succ n hn₁ hn₂),
          (hH_mono (Nat.le_succ n)).trans (Finset.subset_insert _ _)⟩
    · exact Finset.subset_univ _
    · omega
    · exact Finset.Subset.refl _
  have hF_folner : IsFolnerSeq F := by
    refine ⟨fun n ↦ ⟨1, hF_one n⟩,
      Set.eq_univ_of_forall fun σ ↦ Set.mem_iUnion.mpr ⟨7, by simp [F]⟩, fun R ↦ ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 7] with n hn
    have hnot : ¬ n < 7 := by omega
    simp [F, hnot, setBoundary_univ_right]
  have hF_bound3 : IsTempelmanBound F 3 := by
    rw [isTempelmanBound_iff_of_monotone hF_mono]
    intro n
    by_cases hn : n < 7
    · have hFn : F n = insert (τ n hn) (H n) := by simp [F, hn]
      let A : Set Γ := (H n : Set Γ)
      let B : Set Γ := (· * τ n hn) '' A
      let C_set : Set Γ := (τ n hn * ·) '' A
      have hsub : ((F n : Set Γ)⁻¹ * (F n : Set Γ)) ⊆ (A ∪ B) ∪ C_set := by
        intro g hg
        obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
        rw [Set.mem_inv, hFn, Finset.mem_coe] at hx
        rw [hFn, Finset.mem_coe] at hy
        rcases Finset.mem_insert.mp hx with hxτ | hxH <;>
          rcases Finset.mem_insert.mp hy with rfl | hyH
        · left; left
          have hx' : x = (τ n hn)⁻¹ := by simpa using congrArg Inv.inv hxτ
          rw [hx', inv_mul_cancel]
          exact hH_one n
        · right
          have hinv_τ : (τ n hn)⁻¹ = τ n hn := Equiv.swap_inv _ _
          have hx' : x = τ n hn := by rw [← inv_inv x, hxτ, hinv_τ]
          rw [hx']
          exact ⟨y, hyH, rfl⟩
        · left; right
          have hx_in : x ∈ H n := by simpa using hH_inv hxH
          exact ⟨x, Finset.mem_coe.mpr hx_in, rfl⟩
        · left; left
          exact hH_mul (by simpa using hH_inv hxH) hyH
      have hfin_all : ((A ∪ B) ∪ C_set).Finite :=
        ((H n).finite_toSet.union ((H n).finite_toSet.image _)).union
          ((H n).finite_toSet.image _)
      have hH_le_F : (H n).card ≤ (F n).card := by
        rw [hFn]; exact Finset.card_le_card (Finset.subset_insert _ _)
      calc
        ((F n : Set Γ)⁻¹ * (F n : Set Γ)).ncard
            ≤ ((A ∪ B) ∪ C_set).ncard := Set.ncard_le_ncard hsub hfin_all
        _ ≤ (A ∪ B).ncard + C_set.ncard := Set.ncard_union_le _ _
        _ ≤ A.ncard + B.ncard + C_set.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
        _ ≤ (H n).card + (H n).card + (H n).card := by
          have hA : A.ncard = (H n).card := Set.ncard_coe_finset _
          have hB : B.ncard ≤ (H n).card :=
            (Set.ncard_image_le (H n).finite_toSet).trans_eq hA
          have hC : C_set.ncard ≤ (H n).card :=
            (Set.ncard_image_le (H n).finite_toSet).trans_eq hA
          omega
        _ = 3 * (H n).card := by omega
        _ ≤ 3 * (F n).card := Nat.mul_le_mul_left 3 hH_le_F
    · have hFn : F n = Finset.univ := by simp [F, hn]
      have hle : ((F n : Set Γ)⁻¹ * (F n : Set Γ)).ncard ≤ (F n).card := by
        calc
          ((F n : Set Γ)⁻¹ * (F n : Set Γ)).ncard
              ≤ (Set.univ : Set Γ).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
          _ = (F n).card := by simp [hFn, Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
  have hF_inc_temp : IsIncreasingTempelmanFolnerSeq F := ⟨⟨hF_folner, 3, hF_bound3⟩, hF_mono⟩
  have hC_le : tempelmanConstant F ≤ 3 := tempelmanConstant_le hF_bound3
  have hC_pos : 0 < tempelmanConstant F := tempelmanConstant_pos hF_inc_temp.1
  let p7 : X := ⟨⟨7, by omega⟩⟩
  let S : Finset X := Finset.univ.erase p7
  let l : X → ℕ := fun x ↦ 6 - x.val.val
  have hS_card : S.card = 7 := by
    have hcardX : Fintype.card X = 8 := by decide
    rw [Finset.card_erase_of_mem (Finset.mem_univ p7), Finset.card_univ, hcardX]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have htile_eq : ∀ {x : X}, x ∈ S →
      (F (l x) : Set Γ) • ({x} : Set X) = ({x, p7} : Set X) := by
    intro x hxS
    have hx_ne : x ≠ p7 := (Finset.mem_erase.mp hxS).1
    have hx_val_ne : x.val.val ≠ 7 := fun hv ↦ hx_ne (by cases x; exact congrArg _ (Fin.ext hv))
    have hx_le : x.val.val ≤ 6 := by omega
    have hl_lt : l x < 7 := by dsimp [l]; omega
    have hFl : F (l x) = insert (τ (l x) hl_lt) (H (l x)) := by simp [F, hl_lt]
    have hτ_smul : τ (l x) hl_lt • x = p7 := by
      have hfin_eq : (⟨6 - l x, by omega⟩ : Fin 8) = x.val := Fin.ext (by dsimp [l]; omega)
      change VitaliEightSpace.mk (Equiv.swap ⟨6 - l x, _⟩ ⟨7, _⟩ x.val) = p7
      rw [hfin_eq, Equiv.swap_apply_left]
    have hH_smul : ∀ {σ : Γ}, σ ∈ H (l x) → σ • x = x := by
      intro σ hσ
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hfix : σ x.val = x.val := hσ x.val (by dsimp [l]; omega)
      cases x
      exact congrArg VitaliEightSpace.mk hfix
    ext y
    rw [orbit_singleton_eq_image, hFl]
    simp only [Finset.coe_insert, Set.image_insert_eq, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨σ, hσ, rfl⟩)
      · exact Or.inr hτ_smul
      · exact Or.inl (hH_smul hσ)
    · rintro (hyx | hyp7)
      · rw [hyx]
        exact Or.inr ⟨1, hH_one (l x), one_smul Γ x⟩
      · rw [hyp7]
        simp [hτ_smul]
  have hno_coll : ¬ ∃ 𝒞 : Set (Set X),
      (∀ A ∈ 𝒞, ∃ x ∈ S, A = (F (l x) : Set Γ) • ({x} : Set X)) ∧
      𝒞.PairwiseDisjoint id ∧
      (((S : Set X) ∪ ⋃₀ 𝒞).ncard : ℝ) / (tempelmanConstant F : ℝ) ≤
        ((⋃₀ 𝒞).ncard : ℝ) := by
    rintro ⟨𝒞, h𝒞_form, h𝒞_disj, hineq⟩
    have hp7_mem : ∀ {A : Set X}, A ∈ 𝒞 → p7 ∈ A ∧ A.ncard ≤ 2 := by
      intro A hA
      obtain ⟨x, hxS, rfl⟩ := h𝒞_form A hA
      rw [htile_eq hxS]
      exact ⟨by simp, (Set.ncard_insert_le x {p7}).trans (by simp)⟩
    have h𝒞_sub : 𝒞.Subsingleton := fun A₁ hA₁ A₂ hA₂ ↦ by
      by_contra hne
      have hdisj := h𝒞_disj hA₁ hA₂ hne
      exact Set.disjoint_left.mp hdisj (hp7_mem hA₁).1 (hp7_mem hA₂).1
    have hK_le : (⋃₀ 𝒞).ncard ≤ 2 := by
      rcases h𝒞_sub.eq_empty_or_singleton with rfl | ⟨A, rfl⟩
      · simp
      · simpa using (hp7_mem (Set.mem_singleton A)).2
    have hSK_ge : 7 ≤ ((S : Set X) ∪ ⋃₀ 𝒞).ncard := by
      have h1 : (S : Set X).ncard ≤ ((S : Set X) ∪ ⋃₀ 𝒞).ncard :=
        Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)
      rwa [Set.ncard_coe_finset, hS_card] at h1
    have hCpos_real : (0 : ℝ) < (tempelmanConstant F : ℝ) := Nat.cast_pos.mpr hC_pos
    rw [div_le_iff₀ hCpos_real] at hineq
    have hSK_real : (7 : ℝ) ≤ (((S : Set X) ∪ ⋃₀ 𝒞).ncard : ℝ) := by exact_mod_cast hSK_ge
    have hK_real : ((⋃₀ 𝒞).ncard : ℝ) ≤ 2 := by exact_mod_cast hK_le
    have hC_real : (tempelmanConstant F : ℝ) ≤ 3 := by exact_mod_cast hC_le
    nlinarith
  have hno_list : ¬ ∃ centers : List X,
      (∀ x ∈ centers, x ∈ S) ∧
      (centers.map fun x ↦ (F (l x) : Set Γ) • ({x} : Set X)).Pairwise Disjoint ∧
      (((S : Set X) ∪ ⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) /
        (tempelmanConstant F : ℝ) ≤
      ((⋃ x ∈ centers, (F (l x) : Set Γ) • ({x} : Set X)).ncard : ℝ) := by
    rintro ⟨centers, hmem, hdisj, hineq⟩
    let tileX : X → Set X := fun x ↦ (F (l x) : Set Γ) • ({x} : Set X)
    refine hno_coll ⟨{A | A ∈ centers.map tileX}, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
      exact ⟨x, hmem x hx, rfl⟩
    · intro A₁ hA₁ A₂ hA₂ hne
      have hpw : ∀ (L : List (Set X)), L.Pairwise Disjoint →
          ∀ {B₁ B₂ : Set X}, B₁ ∈ L → B₂ ∈ L → B₁ ≠ B₂ → Disjoint B₁ B₂ := by
        intro L hL
        induction L with
        | nil => intro _ _ h; cases h
        | cons hd tl ih =>
          obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hL
          intro B₁ B₂ h₁ h₂ hne'
          rcases List.mem_cons.mp h₁ with rfl | h₁tl <;>
            rcases List.mem_cons.mp h₂ with rfl | h₂tl
          · exact (hne' rfl).elim
          · exact hhd B₂ h₂tl
          · exact (hhd B₁ h₁tl).symm
          · exact ih htl h₁tl h₂tl hne'
      exact hpw (centers.map tileX) hdisj hA₁ hA₂ hne
    · have hunion_eq : ⋃₀ {A | A ∈ centers.map tileX} = ⋃ x ∈ centers, tileX x := by
        ext y; simp [tileX]
      rwa [hunion_eq]
  exact ⟨Γ, X, inferInstance, inferInstance, inferInstance, inferInstance, μ, hprob,
    inferInstance, hmeas_smul, hinv_μ, herg, F, l, S, isDiscreteAmenable_of_finite Γ,
    hF_one, hF_inc_temp, hC_le, hS_ne, hno_list, hno_coll⟩

end VitaliCounterexamples

/-! ### 3. Multi-Scale Vitali Tiling Along Increasing Tempelman Følner Sequences -/

section TempelmanTiling

/-- Linear error coefficient at stage $k$ of the multi-scale Vitali tiling argument, defined by
`errCoeff q 0 = 0` and `errCoeff q (k + 1) = q * errCoeff q k + (k + 2)`. -/
private def errCoeff (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => q * errCoeff q k + ((k : ℝ) + 2)

private lemma errCoeff_nonneg {q : ℝ} (hq : 0 ≤ q) : ∀ k : ℕ, 0 ≤ errCoeff q k
  | 0 => le_rfl
  | k + 1 => by
    have ih := errCoeff_nonneg hq k
    dsimp [errCoeff]
    positivity

private lemma errCoeff_pos_of_pos {q : ℝ} (hq : 0 ≤ q) {r : ℕ} (hr : 0 < r) :
    0 < errCoeff q r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have ih := errCoeff_nonneg hq k
  dsimp [errCoeff]
  positivity

private lemma pairwise_disjoint_flatMap_range {α β : Type*} (r : ℕ) (stages : ℕ → List α)
    (tileOf : α → Set β)
    (hstage_disj : ∀ j < r, ((stages j).map tileOf).Pairwise Disjoint)
    (hcross_disj : ∀ i j, i < j → j < r →
      Disjoint (⋃ q ∈ stages i, tileOf q) (⋃ q ∈ stages j, tileOf q)) :
    (((List.range r).flatMap stages).map tileOf).Pairwise Disjoint := by
  have haux : ∀ m ≤ r, (((List.range m).flatMap stages).map tileOf).Pairwise Disjoint := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < r := Nat.lt_of_succ_le hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
        List.pairwise_append]
      refine ⟨ih (Nat.le_of_succ_le hm), hstage_disj m hm_lt, fun A hA B hB ↦ ?_⟩
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp hA
      obtain ⟨i, hi_mem, hq₁_i⟩ := List.mem_flatMap.mp hq₁
      have hi_lt : i < m := List.mem_range.mp hi_mem
      obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hB
      exact (hcross_disj i m hi_lt hm_lt).mono
        (fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨q₁, hq₁_i, hz⟩)
        (fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨q₂, hq₂, hz⟩)
  exact haux r le_rfl

private lemma ncard_biUnion_range_stages {α β : Type*} (r : ℕ) (stages : ℕ → List α)
    (tileOf : α → Set β) (w : α → ℕ)
    (hfin : ∀ j < r, (⋃ q ∈ stages j, tileOf q).Finite)
    (hncard : ∀ j < r, (⋃ q ∈ stages j, tileOf q).ncard = ((stages j).map w).sum)
    (hcross_disj : ∀ i j, i < j → j < r →
      Disjoint (⋃ q ∈ stages i, tileOf q) (⋃ q ∈ stages j, tileOf q)) :
    (⋃ j ∈ Finset.range r, ⋃ q ∈ stages j, tileOf q).ncard =
      (((List.range r).flatMap stages).map w).sum := by
  have haux : ∀ m ≤ r,
      (⋃ j ∈ Finset.range m, ⋃ q ∈ stages j, tileOf q).ncard =
        (((List.range m).flatMap stages).map w).sum := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < r := Nat.lt_of_succ_le hm
      have hfin_prev : (⋃ j ∈ Finset.range m, ⋃ q ∈ stages j, tileOf q).Finite :=
        (Finset.range m).finite_toSet.biUnion fun j hj ↦
          hfin j ((Finset.mem_range.mp hj).trans hm_lt)
      have hfin_m : (⋃ q ∈ stages m, tileOf q).Finite := hfin m hm_lt
      have hdisj_m : Disjoint (⋃ j ∈ Finset.range m, ⋃ q ∈ stages j, tileOf q)
          (⋃ q ∈ stages m, tileOf q) :=
        Set.disjoint_iUnion₂_left.mpr fun i hi ↦
          hcross_disj i m (Finset.mem_range.mp hi) hm_lt
      have hunion : (⋃ j ∈ Finset.range (m + 1), ⋃ q ∈ stages j, tileOf q) =
          (⋃ j ∈ Finset.range m, ⋃ q ∈ stages j, tileOf q) ∪ (⋃ q ∈ stages m, tileOf q) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨j, hjm, hzj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
          · exact Or.inl ⟨j, hlt, hzj⟩
          · exact Or.inr hzj
        · rintro (⟨j, hlt, hzj⟩ | hzm)
          · exact ⟨j, Nat.lt_succ_of_lt hlt, hzj⟩
          · exact ⟨m, Nat.lt_succ_self m, hzm⟩
      rw [hunion, Set.ncard_union_eq hdisj_m hfin_prev hfin_m, ih (Nat.le_of_succ_le hm),
        hncard m hm_lt, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.sum_append]
  exact haux r le_rfl

/-- **The Tiling Property for Increasing Tempelman Følner Sequences**: every
probability-measure-preserving action of a group $\Gamma$ on a probability space $(X, \mu)$ has
`HasTilingProperty` along any increasing Tempelman Følner sequence $F : \mathbb{N} \to
\mathrm{Finset}\,\Gamma$. Countability of $\Gamma$ follows automatically from `hF` via
`IsFolnerSeq.countable`, and no freeness assumption on the action is needed. -/
theorem hasTilingProperty_of_isIncreasingTempelmanFolnerSeq
    {Γ X : Type*} [Group Γ] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [MulAction Γ X]
    [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X μ]
    {F : ℕ → Finset Γ} (hF : IsIncreasingTempelmanFolnerSeq F) :
    HasTilingProperty μ F := by
  classical
  rw [hasTilingProperty_iff]
  intro ℓ hℓ_meas hℓ_mono ε hε K_target
  obtain ⟨N_id, hN_id⟩ := hF.isIncreasingFolnerSeq.exists_forall_one_mem
  obtain ⟨N_K, hN_K⟩ := hF.isIncreasingFolnerSeq.exists_forall_subset K_target
  by_cases hε1 : 1 ≤ ε
  · let m := max N_id N_K
    refine ⟨F m, Set.univ, ⟨1, hN_id m (le_max_left _ _)⟩,
      Finset.card_le_card (hN_K m (le_max_right _ _)), MeasurableSet.univ, ?_,
      fun x _ ↦ isTiledUpTo_of_one_le F ℓ hε1 (F m) x⟩
    rw [probReal_univ]
    linarith
  have hε_lt_one : ε < 1 := not_le.mp hε1
  let C : ℕ := tempelmanConstant F
  have hC_pos : 0 < C := tempelmanConstant_pos hF.1
  have hC_pos_real : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hC_ge_one : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_pos
  let q : ℝ := ((C : ℝ) - 1) / (C : ℝ)
  have hq_nonneg : 0 ≤ q := div_nonneg (by linarith) hC_pos_real.le
  have hq_lt_one : q < 1 := (div_lt_one hC_pos_real).mpr (by linarith)
  obtain ⟨r₀, hr₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) hq_lt_one
  let r : ℕ := r₀ + 1
  have hr_pos : 0 < r := Nat.succ_pos r₀
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hqr_lt : q ^ r < ε / 2 := by
    calc
      q ^ (r₀ + 1) = q ^ r₀ * q := pow_succ q r₀
      _ ≤ q ^ r₀ * 1 := mul_le_mul_of_nonneg_left hq_lt_one.le (pow_nonneg hq_nonneg r₀)
      _ = q ^ r₀ := mul_one _
      _ < ε / 2 := hr₀
  have herr_pos : 0 < errCoeff q r := errCoeff_pos_of_pos hq_nonneg hr_pos
  let η : ℝ := min (ε / 2) ((ε / 4) / errCoeff q r)
  have hη_pos : 0 < η := lt_min (by positivity) (div_pos (by positivity) herr_pos)
  have hη_le_eps : η ≤ ε := (min_le_left _ _).trans (by linarith)
  have herr_η_lt : errCoeff q r * η < ε / 2 := by
    have hle : errCoeff q r * η ≤ ε / 4 := by
      calc
        errCoeff q r * η ≤ errCoeff q r * ((ε / 4) / errCoeff q r) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) herr_pos.le
        _ = ε / 4 := mul_div_cancel₀ (ε / 4) herr_pos.ne'
    linarith
  let C_set : ℕ → ℕ → Set X := fun p n ↦ {x : X | ∃ i : ℕ, p ≤ ℓ i x ∧ ℓ i x ≤ n}
  have hC_meas : ∀ p n, MeasurableSet (C_set p n) := fun p n ↦ by
    have heq : C_set p n = ⋃ i : ℕ, (ℓ i) ⁻¹' Set.Icc p n := by
      ext x; simp [C_set]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ hℓ_meas i trivial
  have hC_mono : ∀ p, Monotone (C_set p) := fun p n₁ n₂ hn x ⟨i, hpi, hin⟩ ↦
    ⟨i, hpi, hin.trans hn⟩
  have hC_univ : ∀ p, (⋃ n, C_set p n) = Set.univ := fun p ↦
    Set.eq_univ_of_forall fun x ↦
      Set.mem_iUnion.mpr ⟨ℓ p x, p, (hℓ_mono x).id_le p, le_rfl⟩
  have hex_pstar : ∀ p : ℕ, ∃ n : ℕ, max N_id p ≤ n ∧
      μ.real (C_set p n)ᶜ < η ^ 2 / (r : ℝ) := fun p ↦ by
    have htend_μ : Tendsto (fun n ↦ μ (C_set p n)) atTop (𝓝 (μ (⋃ n, C_set p n))) :=
      tendsto_measure_iUnion_atTop (hC_mono p)
    rw [hC_univ p] at htend_μ
    have htend_real : Tendsto (fun n ↦ μ.real (C_set p n)) atTop (𝓝 (μ.real Set.univ)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp htend_μ
    rw [probReal_univ] at htend_real
    have htol_pos : 0 < η ^ 2 / (r : ℝ) := div_pos (sq_pos_of_pos hη_pos) hr_pos_real
    have hev := (eventually_ge_atTop (max N_id p)).and
      (htend_real.eventually (lt_mem_nhds (by linarith : 1 - η ^ 2 / (r : ℝ) < 1)))
    obtain ⟨n, hge, hgt⟩ := hev.exists
    refine ⟨n, hge, ?_⟩
    rw [probReal_compl_eq_one_sub (hC_meas p n)]
    linarith
  let p_star : ℕ → ℕ := fun p ↦ Classical.choose (hex_pstar p)
  have hpstar_spec := fun p ↦ Classical.choose_spec (hex_pstar p)
  have hex_nextL : ∀ p : ℕ, ∃ L' : ℕ, p_star p < L' ∧
      ∀ n ≥ L', ((setBoundary (F (p_star p)) (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ) < η := by
    intro p
    have hlim := hF.1.1.tendsto_ncard_setBoundary_div (F (p_star p))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη_pos))
    exact ⟨max M (p_star p + 1),
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _),
      fun n hn ↦ hM n ((le_max_left _ _).trans hn)⟩
  let nextL : ℕ → ℕ := fun p ↦ Classical.choose (hex_nextL p)
  have hnextL_spec := fun p ↦ Classical.choose_spec (hex_nextL p)
  let L : ℕ → ℕ := Nat.rec N_id fun _ Li ↦ nextL Li
  let R : ℕ → ℕ := fun i ↦ p_star (L i)
  have hN_le_L : ∀ i, N_id ≤ L i := fun i ↦ by
    induction i with
    | zero => exact le_rfl
    | succ i _ =>
      exact ((le_max_left N_id (L i)).trans (hpstar_spec (L i)).1).trans
        (hnextL_spec (L i)).1.le
  have hL_le_R : ∀ i, L i ≤ R i := fun i ↦ (le_max_right N_id (L i)).trans (hpstar_spec (L i)).1
  have hR_lt_L : ∀ i, R i < L (i + 1) := fun i ↦ (hnextL_spec (L i)).1
  have hR_mono : Monotone R := monotone_nat_of_le_succ fun i ↦
    (hR_lt_L i).le.trans (hL_le_R (i + 1))
  have hbd_L : ∀ i n, L (i + 1) ≤ n →
      ((setBoundary (F (R i)) (F n : Set Γ)).ncard : ℝ) ≤ η * ((F n).card : ℝ) := by
    intro i n hn
    have h1_Fn : (1 : Γ) ∈ F n := hN_id n ((hN_le_L (i + 1)).trans hn)
    have hFn_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_Fn⟩)
    have hlt := (hnextL_spec (L i)).2 n hn
    exact ((div_lt_iff₀ hFn_pos).mp hlt).le
  have hex_T : ∃ m : ℕ, max N_id N_K ≤ m ∧
      ((setBoundary (F (R (r - 1))) (F m : Set Γ)).ncard : ℝ) / ((F m).card : ℝ) < η := by
    have hlim := hF.1.1.tendsto_ncard_setBoundary_div (F (R (r - 1)))
    exact ((eventually_ge_atTop (max N_id N_K)).and
      (hlim.eventually (gt_mem_nhds hη_pos))).exists
  let m_T : ℕ := Classical.choose hex_T
  obtain ⟨hm_ge, hm_bd⟩ := Classical.choose_spec hex_T
  let T : Finset Γ := F m_T
  have h1_T : (1 : Γ) ∈ T := hN_id m_T ((le_max_left _ _).trans hm_ge)
  have hT_ne : T.Nonempty := ⟨1, h1_T⟩
  have hT_pos_real : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_ne.card_pos
  have hK_le_T : K_target.card ≤ T.card :=
    Finset.card_le_card (hN_K m_T ((le_max_right _ _).trans hm_ge))
  have hT_bd_all : ∀ s < r,
      ((setBoundary (F (R s)) (T : Set Γ)).ncard : ℝ) ≤ η * (T.card : ℝ) := by
    intro s hs
    have hs_le : s ≤ r - 1 := by omega
    have hsub_R : F (R s) ⊆ F (R (r - 1)) := hF.2 (hR_mono hs_le)
    have hle_ncard : (setBoundary (F (R s)) (T : Set Γ)).ncard ≤
        (setBoundary (F (R (r - 1))) (T : Set Γ)).ncard :=
      Set.ncard_le_ncard (setBoundary_mono_left hsub_R (T : Set Γ))
        (finite_setBoundary (F (R (r - 1))) T)
    have hlt_top : ((setBoundary (F (R (r - 1))) (T : Set Γ)).ncard : ℝ) < η * (T.card : ℝ) := by
      have h1 := (div_lt_iff₀ hT_pos_real).mp hm_bd
      linarith
    exact (Nat.cast_le.mpr hle_ncard).trans hlt_top.le
  let P : Set X := ⋂ i ∈ Finset.range r, C_set (L i) (R i)
  have hP_meas : MeasurableSet P :=
    MeasurableSet.biInter (Finset.countable_toSet (Finset.range r))
      fun i _ ↦ hC_meas (L i) (R i)
  have hP_compl_lt : μ.real Pᶜ < η ^ 2 := by
    have hcompl_eq : Pᶜ = ⋃ i ∈ Finset.range r, (C_set (L i) (R i))ᶜ := by
      ext x; simp [P]
    rw [hcompl_eq]
    calc
      μ.real (⋃ i ∈ Finset.range r, (C_set (L i) (R i))ᶜ)
          ≤ ∑ i ∈ Finset.range r, μ.real (C_set (L i) (R i))ᶜ :=
        measureReal_biUnion_finset_le (Finset.range r) _
      _ < ∑ _i ∈ Finset.range r, (η ^ 2 / (r : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hr_pos.ne')
          fun i _ ↦ (hpstar_spec (L i)).2
      _ = η ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hr_pos_real.ne']
  have hP_gt : 1 - η ^ 2 < μ.real P := by
    have h := probReal_compl_eq_one_sub (μ := μ) hP_meas
    linarith
  let fP : X → ℝ := P.indicator 1
  have hfP_meas : Measurable fP := measurable_const.indicator hP_meas
  have hfP_int : Integrable fP μ := (integrable_const (1 : ℝ)).indicator hP_meas
  let Z : Set X := {x : X | 1 - η ≤ orbitAvg fP T x}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_le measurable_const (measurable_orbitAvg hfP_meas T)
  have hZ_measure : 1 - ε ≤ μ.real Z := by
    have hg_int : Integrable (orbitAvg fP T) μ := integrable_orbitAvg hfP_int T
    have hint_eq : ∫ x, orbitAvg fP T x ∂μ = μ.real P := by
      rw [integral_orbitAvg hT_ne hfP_int, integral_indicator_one hP_meas]
    have hsplit := integral_add_compl hZ_meas hg_int
    have horb_le_one : ∀ x : X, orbitAvg fP T x ≤ 1 := fun x ↦
      orbitAvg_le hT_ne fun γ _ ↦ by
        dsimp [fP]
        by_cases hγ : γ • x ∈ P <;> simp [hγ]
    have hint_Z : ∫ x in Z, orbitAvg fP T x ∂μ ≤ μ.real Z := by
      calc
        ∫ x in Z, orbitAvg fP T x ∂μ
            ≤ ∫ _x in Z, (1 : ℝ) ∂μ :=
          setIntegral_mono_on hg_int.integrableOn integrableOn_const hZ_meas
            fun x _ ↦ horb_le_one x
        _ = μ.real Z := by simp
    have hint_Zc : ∫ x in Zᶜ, orbitAvg fP T x ∂μ ≤ μ.real Zᶜ * (1 - η) := by
      calc
        ∫ x in Zᶜ, orbitAvg fP T x ∂μ
            ≤ ∫ _x in Zᶜ, (1 - η) ∂μ :=
          setIntegral_mono_on hg_int.integrableOn integrableOn_const hZ_meas.compl
            fun x hx ↦ (not_le.mp hx).le
        _ = μ.real Zᶜ * (1 - η) := by simp
    have hZ_compl_eq : μ.real Zᶜ = 1 - μ.real Z := probReal_compl_eq_one_sub hZ_meas
    have hZc_lt_η : μ.real Zᶜ < η := by nlinarith
    linarith
  refine ⟨T, Z, hT_ne, hK_le_T, hZ_meas, hZ_measure, fun x hxZ ↦ ?_⟩
  have hbad_P_card : (((T.filter fun γ ↦ γ • x ∉ P).card : ℕ) : ℝ) ≤ η * (T.card : ℝ) := by
    have hZ_ineq : 1 - η ≤ orbitAvg fP T x := hxZ
    rw [orbitAvg_def] at hZ_ineq
    have hsum_ind : ∑ γ ∈ T, fP (γ • x) = ((T.filter fun γ ↦ γ • x ∈ P).card : ℝ) := by
      have hind : ∀ γ : Γ, fP (γ • x) = if γ • x ∈ P then (1 : ℝ) else 0 := fun γ ↦ by
        simp [fP, Set.indicator_apply]
      simp [hind, Finset.sum_boole]
    have hpart : (T.filter fun γ ↦ γ • x ∈ P).card +
        (T.filter fun γ ↦ γ • x ∉ P).card = T.card := by
      have hdisj_f : Disjoint (T.filter fun γ ↦ γ • x ∈ P) (T.filter fun γ ↦ γ • x ∉ P) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
      have hunion_f : (T.filter fun γ ↦ γ • x ∈ P) ∪ (T.filter fun γ ↦ γ • x ∉ P) = T := by
        ext γ
        by_cases hγ : γ • x ∈ P <;> simp [hγ]
      rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f]
    have hpart_real : ((T.filter fun γ ↦ γ • x ∈ P).card : ℝ) +
        ((T.filter fun γ ↦ γ • x ∉ P).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
    have hmul : (1 - η) * (T.card : ℝ) ≤ ((T.filter fun γ ↦ γ • x ∈ P).card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hZ_ineq hT_pos_real.le
      rwa [hsum_ind, ← mul_assoc, mul_inv_cancel₀ hT_pos_real.ne', one_mul, mul_comm] at h1
    linarith
  let tileOf : Γ × ℕ → Set Γ := fun q_pair ↦
    (F (ℓ q_pair.2 (q_pair.1 • x)) : Set Γ) * ({q_pair.1} : Set Γ)
  let stageSet : List (Γ × ℕ) → Set Γ := fun c ↦ ⋃ q_pair ∈ c, tileOf q_pair
  have htileOf_fin : ∀ q_pair : Γ × ℕ, (tileOf q_pair).Finite := fun q_pair ↦
    (F (ℓ q_pair.2 (q_pair.1 • x))).finite_toSet.mul (Set.finite_singleton q_pair.1)
  have hstageSet_fin : ∀ c : List (Γ × ℕ), (stageSet c).Finite := fun c ↦
    finite_list_biUnion c tileOf fun q_pair _ ↦ htileOf_fin q_pair
  have hstages_ind : ∀ k ≤ r, ∃ stages : ℕ → List (Γ × ℕ),
      (∀ j < k, (stages j).Nodup ∧
        ((stages j).map tileOf).Pairwise Disjoint ∧
        stageSet (stages j) ⊆ (T : Set Γ) ∧
        (stageSet (stages j)).ncard =
          ((stages j).map fun q_pair ↦ (F (ℓ q_pair.2 (q_pair.1 • x))).card).sum ∧
        (∀ q_pair ∈ stages j,
          L (r - 1 - j) ≤ ℓ q_pair.2 (q_pair.1 • x) ∧
          ℓ q_pair.2 (q_pair.1 • x) ≤ R (r - 1 - j))) ∧
      (∀ i j, i < j → j < k → Disjoint (stageSet (stages i)) (stageSet (stages j))) ∧
      (((T : Set Γ) \ ⋃ j ∈ Finset.range k, stageSet (stages j)).ncard : ℝ) ≤
        (q ^ k + errCoeff q k * η) * (T.card : ℝ) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ [], ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim,
        fun i j _ hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩⟩
      simp [errCoeff]
    | succ k ih =>
      have hk_lt : k < r := Nat.lt_of_succ_le hk
      obtain ⟨stages, hvalid, hcross, hU_bound⟩ := ih (Nat.le_of_succ_le hk)
      let s : ℕ := r - 1 - k
      have hs_lt : s < r := by omega
      let Cov_k : Set Γ := ⋃ j ∈ Finset.range k, stageSet (stages j)
      let U_set : Set Γ := (T : Set Γ) \ Cov_k
      let U_fin : Finset Γ := T.filter fun γ ↦ γ ∉ Cov_k
      have hU_coe : (U_fin : Set Γ) = U_set := by ext γ; simp [U_fin, U_set]
      have hU_fin_set : U_set.Finite := hU_coe ▸ U_fin.finite_toSet
      let S_fin : Finset Γ := U_fin.filter fun γ ↦ γ • x ∈ P ∧ ∀ g ∈ F (R s), g * γ ∈ U_fin
      let idx_s : X → ℕ := fun y ↦
        @dite ℕ (∃ i, L s ≤ ℓ i y ∧ ℓ i y ≤ R s) (Classical.propDecidable _)
          (fun h ↦ Classical.choose h) (fun _ ↦ 0)
      let l_s : Γ → ℕ := fun γ ↦ ℓ (idx_s (γ • x)) (γ • x)
      have hS_scale : ∀ {γ : Γ}, γ ∈ S_fin → L s ≤ l_s γ ∧ l_s γ ≤ R s := by
        intro γ hγ
        have hγP : γ • x ∈ P := (Finset.mem_filter.mp hγ).2.1
        have hex : ∃ i, L s ≤ ℓ i (γ • x) ∧ ℓ i (γ • x) ≤ R s :=
          Set.mem_iInter₂.mp hγP s (Finset.mem_range.mpr hs_lt)
        have hidx : idx_s (γ • x) = Classical.choose hex := by simp [idx_s, hex]
        dsimp only [l_s]
        rw [hidx]
        exact Classical.choose_spec hex
      have hone_S : ∀ γ ∈ S_fin, (1 : Γ) ∈ F (l_s γ) := fun γ hγ ↦
        hN_id (l_s γ) ((hN_le_L s).trans (hS_scale hγ).1)
      obtain ⟨c, hc_nodup, hc_memS, hc_disj, hc_ncard, hc_vitali, -⟩ :=
        vitali_covering_group hF l_s S_fin hone_S
      let new_list : List (Γ × ℕ) := c.map fun γ ↦ (γ, idx_s (γ • x))
      have hnew_nodup : new_list.Nodup := hc_nodup.map fun _ _ h ↦ congrArg Prod.fst h
      have hnew_map_tile : new_list.map tileOf =
          c.map fun γ ↦ (F (l_s γ) : Set Γ) * ({γ} : Set Γ) := by
        rw [List.map_map]; rfl
      have hnew_stageSet : stageSet new_list =
          ⋃ γ ∈ c, (F (l_s γ) : Set Γ) * ({γ} : Set Γ) := by
        ext z; simp [stageSet, new_list, tileOf, l_s]
      have hK_sub_U : stageSet new_list ⊆ U_set := by
        rw [hnew_stageSet]
        intro z hz
        obtain ⟨γ, hγc, hzγ⟩ := Set.mem_iUnion₂.mp hz
        obtain ⟨g, hg, w, hw, rfl⟩ := Set.mem_mul.mp hzγ
        rw [Set.mem_singleton_iff] at hw
        rw [hw]
        have hγS := hc_memS γ hγc
        have hgR : g ∈ F (R s) := hF.2 (hS_scale hγS).2 hg
        exact hU_coe ▸ Finset.mem_coe.mpr ((Finset.mem_filter.mp hγS).2.2 g hgR)
      let stages' : ℕ → List (Γ × ℕ) := Function.update stages k new_list
      have hstages'_lt : ∀ {j : ℕ}, j < k → stages' j = stages j := fun {j} hj ↦
        Function.update_of_ne hj.ne new_list stages
      have hstages'_eq : stages' k = new_list := Function.update_self k new_list stages
      refine ⟨stages', ?_, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · rw [hstages'_lt hjk]
          exact hvalid j hjk
        · rw [hstages'_eq]
          refine ⟨hnew_nodup, hnew_map_tile ▸ hc_disj, hK_sub_U.trans Set.sdiff_subset, ?_, ?_⟩
          · rw [hnew_stageSet, hc_ncard, List.map_map]; rfl
          · intro q_pair hq
            obtain ⟨γ, hγc, rfl⟩ := List.mem_map.mp hq
            exact hS_scale (hc_memS γ hγc)
      · intro i j hij hjk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj_lt | rfl
        · rw [hstages'_lt (hij.trans hj_lt), hstages'_lt hj_lt]
          exact hcross i j hij hj_lt
        · rw [hstages'_lt hij, hstages'_eq]
          refine Set.disjoint_left.mpr fun z hzi hzk ↦ ?_
          exact (hK_sub_U hzk).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hij, hzi⟩)
      · let K_new : Set Γ := stageSet new_list
        let SK : Set Γ := (S_fin : Set Γ) ∪ K_new
        have hS_sub_U : (S_fin : Set Γ) ⊆ U_set :=
          hU_coe ▸ Finset.coe_subset.mpr (Finset.filter_subset _ U_fin)
        have hSK_sub_U : SK ⊆ U_set := Set.union_subset hS_sub_U hK_sub_U
        have hSK_fin : SK.Finite := hU_fin_set.subset hSK_sub_U
        have hSK_diff_bound : ((SK \ K_new).ncard : ℝ) ≤ q * (U_set.ncard : ℝ) := by
          have hadd : (SK \ K_new).ncard + K_new.ncard = SK.ncard :=
            Set.ncard_sdiff_add_ncard_of_subset Set.subset_union_right hSK_fin
          have hvitali_K : SK.ncard ≤ C * K_new.ncard := by
            simpa only [SK, K_new, hnew_stageSet] using hc_vitali
          have hadd_real : ((SK \ K_new).ncard : ℝ) + (K_new.ncard : ℝ) = (SK.ncard : ℝ) := by
            exact_mod_cast hadd
          have hvit_real : (SK.ncard : ℝ) ≤ (C : ℝ) * (K_new.ncard : ℝ) := by
            exact_mod_cast hvitali_K
          have hSK_le_U : (SK.ncard : ℝ) ≤ (U_set.ncard : ℝ) :=
            Nat.cast_le.mpr (Set.ncard_le_ncard hSK_sub_U hU_fin_set)
          have h1 : ((SK \ K_new).ncard : ℝ) ≤ q * (SK.ncard : ℝ) := by
            rw [show q = ((C : ℝ) - 1) / (C : ℝ) from rfl, div_mul_eq_mul_div,
              le_div_iff₀ hC_pos_real]
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left hSK_le_U hq_nonneg)
        have hmiss_sub : U_set \ (S_fin : Set Γ) ⊆
            (((T.filter fun γ ↦ γ • x ∉ P) : Set Γ) ∪ setBoundary (F (R s)) (T : Set Γ)) ∪
              ⋃ j ∈ Finset.range k, setBoundary (F (R s)) (stageSet (stages j)) := by
          intro γ ⟨hγU, hγ_notS⟩
          have hγU_fin : γ ∈ U_fin := Finset.mem_coe.mp (hU_coe.symm ▸ hγU)
          have h1_Rs : (1 : Γ) ∈ F (R s) := hN_id (R s) ((hN_le_L s).trans (hL_le_R s))
          by_cases hγP : γ • x ∈ P
          · have hnot_all : ¬ ∀ g ∈ F (R s), g * γ ∈ U_fin := fun hall ↦
              hγ_notS (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hγU_fin, hγP, hall⟩))
            push Not at hnot_all
            obtain ⟨g, hgRs, hg_notU⟩ := hnot_all
            have hg_notU_set : g * γ ∉ U_set :=
              fun h ↦ hg_notU (Finset.mem_coe.mp (hU_coe.symm ▸ h))
            by_cases hgT : g * γ ∈ (T : Set Γ)
            · have hgCov : g * γ ∈ Cov_k := by
                by_contra hnotCov; exact hg_notU_set ⟨hgT, hnotCov⟩
              obtain ⟨j, hj_mem, hgj⟩ := Set.mem_iUnion₂.mp hgCov
              have h1_notj : 1 * γ ∉ stageSet (stages j) := by
                rw [one_mul]; exact fun hγj ↦ hγU.2 (Set.mem_iUnion₂.mpr ⟨j, hj_mem, hγj⟩)
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_mem,
                mem_setBoundary.mpr ⟨⟨g, hgRs, hgj⟩, ⟨1, h1_Rs, h1_notj⟩⟩⟩)
            · have h1_inT : 1 * γ ∈ (T : Set Γ) := by rw [one_mul]; exact hγU.1
              exact Or.inl (Or.inr (mem_setBoundary.mpr ⟨⟨1, h1_Rs, h1_inT⟩, ⟨g, hgRs, hgT⟩⟩))
          · exact Or.inl (Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hγU.1, hγP⟩)))
        have hbd_Kj : ∀ j ∈ Finset.range k,
            ((setBoundary (F (R s)) (stageSet (stages j))).ncard : ℝ) ≤ η * (T.card : ℝ) := by
          intro j hj_mem
          have hjk : j < k := Finset.mem_range.mp hj_mem
          obtain ⟨hj_nodup, -, hj_subT, hj_ncard, hj_scales⟩ := hvalid j hjk
          let I_j : Finset (Γ × ℕ) := (stages j).toFinset
          have hstage_eq : stageSet (stages j) = ⋃ q_pair ∈ I_j, tileOf q_pair := by
            ext z; simp [I_j, stageSet]
          have hfin_q : ∀ q_pair ∈ I_j, (setBoundary (F (R s)) (tileOf q_pair)).Finite := by
            intro q_pair _
            dsimp only [tileOf]
            rw [setBoundary_mul_singleton]
            exact (finite_setBoundary (F (R s)) (F (ℓ q_pair.2 (q_pair.1 • x)))).mul
              (Set.finite_singleton q_pair.1)
          have hbi_le := ncard_setBoundary_biUnion_le (F (R s)) I_j tileOf hfin_q
          rw [← hstage_eq] at hbi_le
          have hs_le_prev : s ≤ r - 2 - j := by omega
          have hsub_Rs : F (R s) ⊆ F (R (r - 2 - j)) := hF.2 (hR_mono hs_le_prev)
          have hq_bound : ∀ q_pair ∈ I_j,
              ((setBoundary (F (R s)) (tileOf q_pair)).ncard : ℝ) ≤
                η * ((F (ℓ q_pair.2 (q_pair.1 • x))).card : ℝ) := by
            intro q_pair hq_mem
            have hq_list : q_pair ∈ stages j := List.mem_toFinset.mp hq_mem
            have hscale_lo : L ((r - 2 - j) + 1) ≤ ℓ q_pair.2 (q_pair.1 • x) := by
              have heq_idx : (r - 2 - j) + 1 = r - 1 - j := by omega
              rw [heq_idx]; exact (hj_scales q_pair hq_list).1
            have hncard1 : (setBoundary (F (R s)) (tileOf q_pair)).ncard =
                (setBoundary (F (R s)) (F (ℓ q_pair.2 (q_pair.1 • x)) : Set Γ)).ncard :=
              ncard_setBoundary_mul_singleton _ _ _
            have hncard2 : (setBoundary (F (R s)) (F (ℓ q_pair.2 (q_pair.1 • x)) : Set Γ)).ncard ≤
                (setBoundary (F (R (r - 2 - j)))
                  (F (ℓ q_pair.2 (q_pair.1 • x)) : Set Γ)).ncard :=
              Set.ncard_le_ncard (setBoundary_mono_left hsub_Rs _)
                (finite_setBoundary (F (R (r - 2 - j))) _)
            exact (Nat.cast_le.mpr (hncard1 ▸ hncard2)).trans (hbd_L (r - 2 - j) _ hscale_lo)
          have hsum_eq : (∑ q_pair ∈ I_j, ((F (ℓ q_pair.2 (q_pair.1 • x))).card : ℝ)) =
              ((stageSet (stages j)).ncard : ℝ) := by
            have h1 : ∑ q_pair ∈ I_j, (F (ℓ q_pair.2 (q_pair.1 • x))).card =
                ((stages j).map fun q_pair ↦ (F (ℓ q_pair.2 (q_pair.1 • x))).card).sum :=
              List.sum_toFinset _ hj_nodup
            rw [hj_ncard, ← h1, Nat.cast_sum]
          have hKj_le_T : ((stageSet (stages j)).ncard : ℝ) ≤ (T.card : ℝ) := by
            have h1 := Set.ncard_le_ncard hj_subT T.finite_toSet
            rw [Set.ncard_coe_finset] at h1
            exact_mod_cast h1
          calc
            ((setBoundary (F (R s)) (stageSet (stages j))).ncard : ℝ)
                ≤ ((∑ q_pair ∈ I_j, (setBoundary (F (R s)) (tileOf q_pair)).ncard : ℕ) : ℝ) :=
              Nat.cast_le.mpr hbi_le
            _ = ∑ q_pair ∈ I_j, ((setBoundary (F (R s)) (tileOf q_pair)).ncard : ℝ) :=
              Nat.cast_sum _ _
            _ ≤ ∑ q_pair ∈ I_j, η * ((F (ℓ q_pair.2 (q_pair.1 • x))).card : ℝ) :=
              Finset.sum_le_sum hq_bound
            _ = η * ((stageSet (stages j)).ncard : ℝ) := by rw [← Finset.mul_sum, hsum_eq]
            _ ≤ η * (T.card : ℝ) := mul_le_mul_of_nonneg_left hKj_le_T hη_pos.le
        have hfin_bd_Kj : ∀ j ∈ Finset.range k,
            (setBoundary (F (R s)) (stageSet (stages j))).Finite := by
          intro j _
          obtain ⟨S_j_fin, hSj_eq⟩ := (hstageSet_fin (stages j)).exists_finset_coe
          rw [← hSj_eq]
          exact finite_setBoundary (F (R s)) S_j_fin
        have hfin_rhs : ((((T.filter fun γ ↦ γ • x ∉ P) : Set Γ) ∪
            setBoundary (F (R s)) (T : Set Γ)) ∪
              ⋃ j ∈ Finset.range k, setBoundary (F (R s)) (stageSet (stages j))).Finite :=
          (((T.filter fun γ ↦ γ • x ∉ P).finite_toSet.union
            (finite_setBoundary (F (R s)) T)).union
            ((Finset.range k).finite_toSet.biUnion hfin_bd_Kj))
        have hmiss_bound : ((U_set \ (S_fin : Set Γ)).ncard : ℝ) ≤
            ((k : ℝ) + 2) * η * (T.card : ℝ) := by
          let badP : Finset Γ := T.filter fun γ ↦ γ • x ∉ P
          have h1 : (U_set \ (S_fin : Set Γ)).ncard ≤
              badP.card + (setBoundary (F (R s)) (T : Set Γ)).ncard +
                ∑ j ∈ Finset.range k, (setBoundary (F (R s)) (stageSet (stages j))).ncard := by
            calc
              (U_set \ (S_fin : Set Γ)).ncard
                  ≤ (((badP : Set Γ) ∪ setBoundary (F (R s)) (T : Set Γ)) ∪
                      ⋃ j ∈ Finset.range k, setBoundary (F (R s)) (stageSet (stages j))).ncard :=
                Set.ncard_le_ncard hmiss_sub hfin_rhs
              _ ≤ ((badP : Set Γ) ∪ setBoundary (F (R s)) (T : Set Γ)).ncard +
                  (⋃ j ∈ Finset.range k, setBoundary (F (R s)) (stageSet (stages j))).ncard :=
                Set.ncard_union_le _ _
              _ ≤ badP.card + (setBoundary (F (R s)) (T : Set Γ)).ncard +
                  ∑ j ∈ Finset.range k, (setBoundary (F (R s)) (stageSet (stages j))).ncard := by
                have hleft : ((badP : Set Γ) ∪ setBoundary (F (R s)) (T : Set Γ)).ncard ≤
                    badP.card + (setBoundary (F (R s)) (T : Set Γ)).ncard := by
                  rw [← Set.ncard_coe_finset badP]
                  exact Set.ncard_union_le _ _
                exact Nat.add_le_add hleft ((Finset.range k).set_ncard_biUnion_le _)
          have hsum_Kj : (∑ j ∈ Finset.range k,
              ((setBoundary (F (R s)) (stageSet (stages j))).ncard : ℝ)) ≤
              (k : ℝ) * (η * (T.card : ℝ)) := by
            calc
              ∑ j ∈ Finset.range k, ((setBoundary (F (R s)) (stageSet (stages j))).ncard : ℝ)
                  ≤ ∑ _j ∈ Finset.range k, (η * (T.card : ℝ)) := Finset.sum_le_sum hbd_Kj
              _ = (k : ℝ) * (η * (T.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          have h1_real : ((U_set \ (S_fin : Set Γ)).ncard : ℝ) ≤
              (badP.card : ℝ) + ((setBoundary (F (R s)) (T : Set Γ)).ncard : ℝ) +
                ∑ j ∈ Finset.range k,
                  ((setBoundary (F (R s)) (stageSet (stages j))).ncard : ℝ) := by
            exact_mod_cast h1
          have hT_bd_s := hT_bd_all s hs_lt
          linarith
        have hUnext_eq : ((T : Set Γ) \ ⋃ j ∈ Finset.range (k + 1), stageSet (stages' j)) =
            U_set \ K_new := by
          have hunion : (⋃ j ∈ Finset.range (k + 1), stageSet (stages' j)) = Cov_k ∪ K_new := by
            ext z
            simp only [Set.mem_iUnion, Finset.mem_range_succ_iff, Set.mem_union]
            constructor
            · rintro ⟨j, hj, hzj⟩
              rcases Nat.lt_or_eq_of_le hj with hjk | rfl
              · left
                rw [hstages'_lt hjk] at hzj
                exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjk, hzj⟩
              · right; rwa [hstages'_eq] at hzj
            · rintro (hzCov | hzK)
              · obtain ⟨j, hj_mem, hzj⟩ := Set.mem_iUnion₂.mp hzCov
                have hjk : j < k := Finset.mem_range.mp hj_mem
                exact ⟨j, hjk.le, (hstages'_lt hjk).symm ▸ hzj⟩
              · exact ⟨k, le_rfl, hstages'_eq.symm ▸ hzK⟩
          rw [hunion]
          ext z
          simp [U_set, not_or, and_assoc]
        have hdiff_split : U_set \ K_new ⊆ (U_set \ (S_fin : Set Γ)) ∪ (SK \ K_new) := by
          intro γ ⟨hγU, hγ_notK⟩
          by_cases hγS : γ ∈ (S_fin : Set Γ)
          · exact Or.inr ⟨Or.inl hγS, hγ_notK⟩
          · exact Or.inl ⟨hγU, hγS⟩
        have hUnext_ncard : ((U_set \ K_new).ncard : ℝ) ≤
            ((U_set \ (S_fin : Set Γ)).ncard : ℝ) + ((SK \ K_new).ncard : ℝ) := by
          have h1 : (U_set \ K_new).ncard ≤
              (U_set \ (S_fin : Set Γ)).ncard + (SK \ K_new).ncard :=
            (Set.ncard_le_ncard hdiff_split
              ((hU_fin_set.sdiff).union hSK_fin.sdiff)).trans (Set.ncard_union_le _ _)
          exact_mod_cast h1
        rw [hUnext_eq]
        have hqU_le : q * (U_set.ncard : ℝ) ≤
            q * ((q ^ k + errCoeff q k * η) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_bound hq_nonneg
        have hstep_ring : ((k : ℝ) + 2) * η * (T.card : ℝ) +
            q * ((q ^ k + errCoeff q k * η) * (T.card : ℝ)) =
            (q ^ (k + 1) + errCoeff q (k + 1) * η) * (T.card : ℝ) := by
          dsimp [errCoeff]; ring
        linarith
  obtain ⟨stages, hvalid, hcross, hUr_bound⟩ := hstages_ind r le_rfl
  let all_centers : List (Γ × ℕ) := (List.range r).flatMap stages
  have hall_disj : (all_centers.map tileOf).Pairwise Disjoint :=
    pairwise_disjoint_flatMap_range r stages tileOf (fun j hj ↦ (hvalid j hj).2.1) hcross
  have hall_sub : ∀ q_pair ∈ all_centers, tileOf q_pair ⊆ (T : Set Γ) := by
    intro q_pair hq
    obtain ⟨j, hj_mem, hqj⟩ := List.mem_flatMap.mp hq
    have hj_lt : j < r := List.mem_range.mp hj_mem
    exact Set.Subset.trans (fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨q_pair, hqj, hz⟩)
      (hvalid j hj_lt).2.2.1
  let Cov_r : Set Γ := ⋃ j ∈ Finset.range r, stageSet (stages j)
  have hCov_sub : Cov_r ⊆ (T : Set Γ) := fun z hz ↦ by
    obtain ⟨j, hj_mem, hzj⟩ := Set.mem_iUnion₂.mp hz
    exact (hvalid j (Finset.mem_range.mp hj_mem)).2.2.1 hzj
  have hCov_ncard : Cov_r.ncard =
      (all_centers.map fun q_pair ↦ (F (ℓ q_pair.2 (q_pair.1 • x))).card).sum :=
    ncard_biUnion_range_stages r stages tileOf
      (fun q_pair ↦ (F (ℓ q_pair.2 (q_pair.1 • x))).card)
      (fun j _ ↦ hstageSet_fin (stages j)) (fun j hj ↦ (hvalid j hj).2.2.2.1) hcross
  have hpart_T : ((T : Set Γ) \ Cov_r).ncard + Cov_r.ncard = T.card := by
    simpa [Set.ncard_coe_finset] using
      Set.ncard_sdiff_add_ncard_of_subset hCov_sub T.finite_toSet
  have hpart_T_real : (((T : Set Γ) \ Cov_r).ncard : ℝ) + (Cov_r.ncard : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hpart_T
  have hUr_eps : (((T : Set Γ) \ Cov_r).ncard : ℝ) ≤ ε * (T.card : ℝ) := by
    have hcoeff_lt : q ^ r + errCoeff q r * η ≤ ε := by linarith
    exact hUr_bound.trans (mul_le_mul_of_nonneg_right hcoeff_lt (Nat.cast_nonneg _))
  have hall_card : (1 - ε) * (T.card : ℝ) ≤
      ((all_centers.map fun q_pair ↦ (F (ℓ q_pair.2 (q_pair.1 • x))).card).sum : ℝ) := by
    rw [← hCov_ncard]; linarith
  exact isTiledUpTo_of_group_tiles F ℓ ε T x all_centers hall_disj hall_sub hall_card

end TempelmanTiling

end Papers.arxiv_1904_10031
