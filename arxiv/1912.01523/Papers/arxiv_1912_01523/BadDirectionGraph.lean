module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Shmerkin, Han Yu, "On sets containing
   a unit distance in every direction", arXiv:1912.01523, https://arxiv.org/abs/1912.01523v3.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_01523.PlanarLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Bad-Direction Incidence Graph and the Planar $4 / 7$ Lower Box Dimension Bound

This module completes the proof of the planar lower box-counting dimension bound
$\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$ for all dipole Kakeya sets $A \in \mathcal{DK}_2$
from Pablo Shmerkin and Han Yu, *On sets containing a unit distance in every direction*
(`arXiv:1912.01523`, Discrete Analysis 2021:5, DOI `10.19086/da.22058`), formalizing Section 3.2
(Case (ii): many bad directions) and the $\gamma = 2 / 7$ synthesis under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01523.symBadDirections`, `Papers.arxiv_1912_01523.badBoxNeighbors`,
  `Papers.arxiv_1912_01523.separatedNeighborPairs`: antipodally symmetrized $\gamma$-bad
  directions, symmetric bad-direction adjacency neighborhoods on $\mathcal{C}_\delta$, and
  $\sqrt{\delta}$-separated neighbor pairs $P(C)$.
- `Papers.arxiv_1912_01523.card_occupiedGridBoxes_ge_of_bad`: Case (ii) occupied-box lower bound
  via degree dichotomy, planar two-annuli intersection localization, and Cauchy--Schwarz.
- `Papers.arxiv_1912_01523.card_occupiedGridBoxes_ge_four_sevenths`,
  `Papers.arxiv_1912_01523.lowerBoxDim_ge_four_sevenths`: synthesis at $\gamma = 2 / 7$ and the
  main inequality $(4 / 7 : \mathbb{R}_{\ge 0\infty}) \le \underline{\dim}_{\mathrm{B}}(A)$ for all
  $A \in \mathcal{DK}_2$.

## Source correspondence

- Section 3.2:
  `symBadDirections`, `badBoxNeighbors`, `separatedNeighborPairs`,
  `card_occupiedGridBoxes_ge_of_bad`.
- Section 3 conclusion (`\gamma = 2 / 7`) and  (first inequality):
  `card_occupiedGridBoxes_ge_four_sevenths`, `lowerBoxDim_ge_four_sevenths`.

## Formalization Notes

None.
-/

public section

open Bornology Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_1912_01523

/-! ### 1. Symmetrized Bad Directions and the Symmetric Grid-Box Graph -/

section BadGraphDefs

/-- The antipodally symmetrized $\gamma$-bad direction set
$\{e \in E : e \in \mathrm{bad}(\gamma) \land -e \in \mathrm{bad}(\gamma)\}$. -/
noncomputable def symBadDirections (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.filter _ (fun e ↦ e ∈ badDirections δ γ Aδ E Cδ ∧ -e ∈ badDirections δ γ Aδ E Cδ)
    (Classical.decPred _) E

/-- Definitional unfolding of `symBadDirections`. -/
theorem symBadDirections_def (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) :
    symBadDirections δ γ Aδ E Cδ =
      @Finset.filter _ (fun e ↦ e ∈ badDirections δ γ Aδ E Cδ ∧ -e ∈ badDirections δ γ Aδ E Cδ)
        (Classical.decPred _) E := by
  unfold symBadDirections; rfl

/-- Membership characterization for `symBadDirections`. -/
@[simp, grind =]
theorem mem_symBadDirections_iff {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)}
    {e : EuclideanSpace ℝ (Fin 2)} :
    e ∈ symBadDirections δ γ Aδ E Cδ ↔
      e ∈ E ∧ e ∈ badDirections δ γ Aδ E Cδ ∧ -e ∈ badDirections δ γ Aδ E Cδ := by
  unfold symBadDirections
  exact @Finset.mem_filter _
    (fun e ↦ e ∈ badDirections δ γ Aδ E Cδ ∧ -e ∈ badDirections δ γ Aδ E Cδ)
    (Classical.decPred _) E e

/-- The neighborhood $\{k' \in \mathcal{C}_\delta : k \sim k'\}$ of a grid box $k$ in the
symmetrized bad-direction graph. -/
noncomputable def badBoxNeighbors (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    Finset (Fin 2 → ℤ) :=
  @Finset.filter _
    (fun k' ↦ gridBoxRel δ Aδ (symBadDirections δ γ Aδ E Cδ : Set (EuclideanSpace ℝ (Fin 2))) k k')
    (Classical.decPred _) Cδ

/-- Definitional unfolding of `badBoxNeighbors`. -/
theorem badBoxNeighbors_def (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    badBoxNeighbors δ γ Aδ E Cδ k =
      @Finset.filter _
        (fun k' ↦
          gridBoxRel δ Aδ (symBadDirections δ γ Aδ E Cδ : Set (EuclideanSpace ℝ (Fin 2))) k k')
        (Classical.decPred _) Cδ := by
  unfold badBoxNeighbors; rfl

/-- Membership characterization for `badBoxNeighbors`. -/
@[simp, grind =]
theorem mem_badBoxNeighbors_iff {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)} {k k' : Fin 2 → ℤ} :
    k' ∈ badBoxNeighbors δ γ Aδ E Cδ k ↔
      k' ∈ Cδ ∧
        gridBoxRel δ Aδ (symBadDirections δ γ Aδ E Cδ : Set (EuclideanSpace ℝ (Fin 2))) k k' := by
  unfold badBoxNeighbors
  exact @Finset.mem_filter _
    (fun k' ↦ gridBoxRel δ Aδ (symBadDirections δ γ Aδ E Cδ : Set (EuclideanSpace ℝ (Fin 2))) k k')
    (Classical.decPred _) Cδ k'

/-- The set $P(C_k) = \{(k_1, k_2) \in \mathcal{C}_\delta^2 :
k \sim k_1 \land k \sim k_2 \land \mathrm{dist}(c_{k_1}, c_{k_2}) \ge \sqrt{\delta}\}$ of
$\sqrt{\delta}$-separated neighbor pairs of $k$. -/
noncomputable def separatedNeighborPairs (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  @Finset.filter _
    (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
      Real.sqrt δ ≤ dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2))
    (Classical.decPred _)
    (badBoxNeighbors δ γ Aδ E Cδ k ×ˢ badBoxNeighbors δ γ Aδ E Cδ k)

/-- Definitional unfolding of `separatedNeighborPairs`. -/
theorem separatedNeighborPairs_def (δ γ : ℝ) (Aδ : Set (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) (Cδ : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    separatedNeighborPairs δ γ Aδ E Cδ k =
      @Finset.filter _
        (fun p : (Fin 2 → ℤ) × (Fin 2 → ℤ) ↦
          Real.sqrt δ ≤ dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2))
        (Classical.decPred _)
        (badBoxNeighbors δ γ Aδ E Cδ k ×ˢ badBoxNeighbors δ γ Aδ E Cδ k) := by
  unfold separatedNeighborPairs; rfl

/-- Membership characterization for `separatedNeighborPairs`. -/
@[simp, grind =]
theorem mem_separatedNeighborPairs_iff {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)}
    {k : Fin 2 → ℤ} {p : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    p ∈ separatedNeighborPairs δ γ Aδ E Cδ k ↔
      (p.1 ∈ badBoxNeighbors δ γ Aδ E Cδ k ∧ p.2 ∈ badBoxNeighbors δ γ Aδ E Cδ k) ∧
        Real.sqrt δ ≤ dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2) := by
  unfold separatedNeighborPairs
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product]

end BadGraphDefs

/-! ### 2. Case (ii): Graph Degree Bounds, Two-Annuli Localization, and Cauchy--Schwarz -/

section BadDirectionsBound

private lemma sqrt_two_le_three_halves' : Real.sqrt 2 ≤ 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma neg_mem_symBadDirections {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} (hE_symm : ∀ e ∈ E, -e ∈ E)
    {Cδ : Finset (Fin 2 → ℤ)} {e : EuclideanSpace ℝ (Fin 2)}
    (he : e ∈ symBadDirections δ γ Aδ E Cδ) :
    -e ∈ symBadDirections δ γ Aδ E Cδ := by
  obtain ⟨heE, hb, hnb⟩ := mem_symBadDirections_iff.mp he
  exact mem_symBadDirections_iff.mpr ⟨hE_symm e heE, hnb, by rwa [neg_neg]⟩

private lemma gridBoxRel_symBad_comm {δ γ : ℝ} {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} (hE_symm : ∀ e ∈ E, -e ∈ E)
    {Cδ : Finset (Fin 2 → ℤ)} {k₁ k₂ : Fin 2 → ℤ} :
    gridBoxRel δ Aδ (symBadDirections δ γ Aδ E Cδ : Set (EuclideanSpace ℝ (Fin 2))) k₁ k₂ ↔
      gridBoxRel δ Aδ (symBadDirections δ γ Aδ E Cδ : Set (EuclideanSpace ℝ (Fin 2))) k₂ k₁ := by
  constructor <;>
  · intro hrel
    obtain ⟨x₁, hx₁, x₂, hx₂, hsub⟩ := gridBoxRel_iff.mp hrel
    refine gridBoxRel_iff.mpr ⟨x₂, hx₂, x₁, hx₁, ?_⟩
    rw [show x₁ - x₂ = -(x₂ - x₁) by abel]
    exact neg_mem_symBadDirections hE_symm hsub

private lemma card_symBadDirections_ge {δ γ : ℝ} (hδ₀ : 0 < δ)
    {Aδ : Set (EuclideanSpace ℝ (Fin 2))} {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE_symm : ∀ e ∈ E, -e ∈ E) (hE_card : 1 / (2 * δ) ≤ (E.card : ℝ))
    {Cδ : Finset (Fin 2 → ℤ)}
    (hgood_lt : ((goodDirections δ γ Aδ E Cδ).card : ℝ) < 1 / (8 * δ)) :
    1 / (4 * δ) ≤ ((symBadDirections δ γ Aδ E Cδ).card : ℝ) := by
  classical
  let G := goodDirections δ γ Aδ E Cδ
  let Gneg := G.image fun e ↦ -e
  let B := symBadDirections δ γ Aδ E Cδ
  have hcov : E ⊆ B ∪ (G ∪ Gneg) := fun e heE ↦ by
    by_cases heG : e ∈ G
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ heG)
    · by_cases hneG : -e ∈ G
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨-e, hneG, neg_neg e⟩
      · refine Finset.mem_union_left _ (mem_symBadDirections_iff.mpr ⟨heE, ?_, ?_⟩)
        · exact mem_badDirections_iff.mpr ⟨heE, heG⟩
        · exact mem_badDirections_iff.mpr ⟨hE_symm e heE, hneG⟩
  have hnat : E.card ≤ B.card + G.card + G.card := calc
    E.card ≤ (B ∪ (G ∪ Gneg)).card := Finset.card_le_card hcov
    _ ≤ B.card + (G ∪ Gneg).card := Finset.card_union_le _ _
    _ ≤ B.card + (G.card + Gneg.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ B.card + (G.card + G.card) :=
        Nat.add_le_add_left (Nat.add_le_add_left Finset.card_image_le _) _
    _ = B.card + G.card + G.card := by omega
  have hreal : (E.card : ℝ) ≤ (B.card : ℝ) + 2 * (G.card : ℝ) := by
    have h1 : (E.card : ℝ) ≤ (B.card : ℝ) + (G.card : ℝ) + (G.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hdiff : 1 / (2 * δ) - 2 * (1 / (8 * δ)) = 1 / (4 * δ) := by field_simp [hδ₀.ne']; ring
  linarith

private lemma card_sep_sqrt_in_closedBall_le {δ : ℝ} (hδ₀ : 0 < δ) (L : ℕ)
    (q : EuclideanSpace ℝ (Fin 2)) {M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hM_ball : ∀ m ∈ M, dist m q ≤ ((L + 1 : ℕ) : ℝ) * Real.sqrt δ)
    (hM_sep : ((M : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun u v ↦ Real.sqrt δ ≤ dist u v)) :
    M.card ≤ (4 * L + 7) ^ 2 := by
  classical
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  let s' : ℝ := Real.sqrt δ / 2
  have hs'_pos : 0 < s' := by positivity
  have hex : ∀ m : M, ∃ k : Fin 2 → ℤ, m.1 ∈ gridBox 2 s' k := fun m ↦
    mem_iUnion.mp ((iUnion_gridBox hs'_pos).symm ▸ mem_univ m.1)
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun m₁ m₂ heq ↦ by
    by_contra hne
    have hsep : Real.sqrt δ ≤ dist m₁.1 m₂.1 :=
      hM_sep m₁.2 m₂.2 (fun h ↦ hne (Subtype.ext h))
    have hclose : dist m₁.1 m₂.1 ≤ Real.sqrt 2 * s' :=
      dist_le_of_mem_gridBox (hidx m₁) (heq ▸ hidx m₂)
    have hlt : Real.sqrt 2 * s' < Real.sqrt δ := by
      dsimp [s']
      nlinarith [sqrt_two_le_three_halves', hsq_pos]
    linarith
  let b : Fin 2 → ℤ := fun i ↦ ⌊q.ofLp i / s'⌋
  let R : ℤ := 2 * (L : ℤ) + 3
  let Box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun i : Fin 2 ↦ Finset.Icc (b i - R) (b i + R)
  have himg_sub : Finset.univ.image idx ⊆ Box := by
    intro k hk
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hbox_i := hidx m i
    have hdist_i : |m.1.ofLp i - q.ofLp i| ≤ (2 * (L : ℝ) + 2) * s' := by
      have h1 : ‖m.1 - q‖ ≤ ((L + 1 : ℕ) : ℝ) * Real.sqrt δ := by
        simpa [dist_eq_norm] using hM_ball m.1 m.2
      exact (PiLp.norm_apply_le (m.1 - q) i).trans
        (h1.trans_eq (by dsimp [s']; push_cast; ring))
    have habs := abs_le.mp hdist_i
    have hb_lo : (b i : ℝ) * s' ≤ q.ofLp i :=
      (le_div_iff₀ hs'_pos).mp (Int.floor_le (q.ofLp i / s'))
    have hb_hi : q.ofLp i < ((b i : ℝ) + 1) * s' :=
      (div_lt_iff₀ hs'_pos).mp (Int.lt_floor_add_one (q.ofLp i / s'))
    have hlo_r : ((b i : ℝ) - (2 * (L : ℝ) + 3)) * s' < ((idx m i : ℝ) + 1) * s' := by
      linarith [hbox_i.2, habs.1]
    have hhi_r : (idx m i : ℝ) * s' < ((b i : ℝ) + (2 * (L : ℝ) + 3)) * s' := by
      linarith [hbox_i.1, habs.2]
    have hlo_div := (mul_lt_mul_iff_left₀ hs'_pos).mp hlo_r
    have hhi_div := (mul_lt_mul_iff_left₀ hs'_pos).mp hhi_r
    constructor
    · have hlt_z : b i - R - 1 < idx m i := by
        exact_mod_cast (by dsimp [R]; push_cast; linarith :
          ((b i - R - 1 : ℤ) : ℝ) < (idx m i : ℝ))
      omega
    · have hlt_z : idx m i < b i + R + 1 := by
        exact_mod_cast (by dsimp [R]; push_cast; linarith :
          (idx m i : ℝ) < ((b i + R + 1 : ℤ) : ℝ))
      omega
  have hBox_card : Box.card = (4 * L + 7) ^ 2 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_two]
    have heach : ∀ i : Fin 2, (Finset.Icc (b i - R) (b i + R)).card = 4 * L + 7 := fun i ↦ by
      rw [Int.card_Icc]
      dsimp [R]
      omega
    rw [heach 0, heach 1, sq]
  calc M.card = (Finset.univ : Finset M).card := (Fintype.card_coe M).symm
    _ = (Finset.univ.image idx).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Box.card := Finset.card_le_card himg_sub
    _ = (4 * L + 7) ^ 2 := hBox_card

private lemma card_badBoxNeighbors_inter_closedBall_le {δ γ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / 10000) {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)}
    {k₀ : Fin 2 → ℤ} (hk₀ : k₀ ∈ Cδ) (L : ℕ) (q : EuclideanSpace ℝ (Fin 2))
    {F : Finset (Fin 2 → ℤ)} (hF_sub : F ⊆ badBoxNeighbors δ γ Aδ E Cδ k₀)
    (hF_ball : ∀ k ∈ F, dist (gridCenter 2 δ k) q ≤ (L : ℝ) * Real.sqrt δ) :
    (F.card : ℝ) ≤ (9 * (4 * L + 7) ^ 2 : ℝ) * δ ^ (-γ) := by
  classical
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  have hsq_le : Real.sqrt δ ≤ 1 / 100 := by
    have h1 : Real.sqrt δ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt hδ₀.le]; linarith
    nlinarith [Real.sqrt_nonneg δ]
  have hδ_le_sq : δ ≤ (1 / 100) * Real.sqrt δ := by
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ₀.le).symm
      _ ≤ (1 / 100) * Real.sqrt δ := mul_le_mul_of_nonneg_right hsq_le hsq_pos.le
  let B := symBadDirections δ γ Aδ E Cδ
  let q' : EuclideanSpace ℝ (Fin 2) := q - gridCenter 2 δ k₀
  have hwit : ∀ k : F, ∃ v ∈ boxDirections δ Aδ E k₀, v ∈ B ∧
      dist v q' ≤ ((L + 1 : ℕ) : ℝ) * Real.sqrt δ ∧
      ∃ x ∈ gridBox 2 δ k₀, ∃ y ∈ gridBox 2 δ k.1, y - x = v := fun ⟨k, hkF⟩ ↦ by
    obtain ⟨_, hrel⟩ := mem_badBoxNeighbors_iff.mp (hF_sub hkF)
    obtain ⟨x, ⟨hxA, hxk₀⟩, y, ⟨hyA, hyk⟩, hxyB⟩ := gridBoxRel_iff.mp hrel
    let v := y - x
    have hvE : v ∈ E := (mem_symBadDirections_iff.mp hxyB).1
    have hv_box : v ∈ boxDirections δ Aδ E k₀ :=
      mem_boxDirections_iff.mpr ⟨hvE, x, ⟨hxA, hxk₀⟩, y, hyA, rfl⟩
    have hyc : ‖y - gridCenter 2 δ k‖ ≤ Real.sqrt 2 * (δ / 2) := by
      simpa [dist_eq_norm] using dist_gridCenter_le hyk
    have hxc : ‖gridCenter 2 δ k₀ - x‖ ≤ Real.sqrt 2 * (δ / 2) := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using dist_gridCenter_le hxk₀
    have hcq : ‖gridCenter 2 δ k - q‖ ≤ (L : ℝ) * Real.sqrt δ := by
      simpa [dist_eq_norm] using hF_ball k hkF
    have hvq : dist v q' ≤ ((L + 1 : ℕ) : ℝ) * Real.sqrt δ := by
      rw [dist_eq_norm]
      have hdecomp : v - q' =
          (y - gridCenter 2 δ k) + (gridCenter 2 δ k - q) + (gridCenter 2 δ k₀ - x) := by
        dsimp [v, q']; abel
      rw [hdecomp]
      have htri1 := norm_add_le
        ((y - gridCenter 2 δ k) + (gridCenter 2 δ k - q)) (gridCenter 2 δ k₀ - x)
      have htri2 := norm_add_le (y - gridCenter 2 δ k) (gridCenter 2 δ k - q)
      push_cast
      nlinarith [sqrt_two_le_three_halves']
    exact ⟨v, hv_box, hxyB, hvq, x, hxk₀, y, hyk, rfl⟩
  choose v_of hv_box hv_B hv_dist hv_xy using hwit
  let D : Finset (EuclideanSpace ℝ (Fin 2)) := F.attach.image v_of
  have hF_le_9D : F.card ≤ 9 * D.card := by
    have hcov : F.attach ⊆ D.biUnion fun v ↦ F.attach.filter fun k ↦ v_of k = v :=
      fun k hk ↦ Finset.mem_biUnion.mpr ⟨v_of k, Finset.mem_image_of_mem v_of hk,
        Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    have hfib : ∀ v ∈ D, (F.attach.filter fun k ↦ v_of k = v).card ≤ 9 := fun v _ ↦ by
      let p : EuclideanSpace ℝ (Fin 2) := gridCenter 2 δ k₀ + v
      let m : Fin 2 → ℤ := fun i ↦ ⌊p.ofLp i / δ⌋
      let Box3 : Finset (Fin 2 → ℤ) :=
        Fintype.piFinset fun i : Fin 2 ↦ Finset.Icc (m i - 1) (m i + 1)
      let Fib := (F.attach.filter fun k ↦ v_of k = v).image Subtype.val
      have hFib_card : (F.attach.filter fun k ↦ v_of k = v).card = Fib.card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      have hFib_sub : Fib ⊆ Box3 := fun k hk ↦ by
        obtain ⟨kf, hkf, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hkf
        obtain ⟨x, hxk₀, y, hyk, hxy⟩ := hv_xy kf
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hxi := hxk₀ i
        have hyi := hyk i
        have hy_eq : y.ofLp i = x.ofLp i + (v_of kf).ofLp i := by
          have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp i) hxy
          change y.ofLp i - x.ofLp i = (v_of kf).ofLp i at this
          linarith
        have hpi_eq : p.ofLp i = ((k₀ i : ℝ) + 1 / 2) * δ + (v_of kf).ofLp i := by
          change (gridCenter 2 δ k₀).ofLp i + (v_of kf).ofLp i = _
          rw [gridCenter_apply]
        have hm_lo : (m i : ℝ) * δ ≤ p.ofLp i :=
          (le_div_iff₀ hδ₀).mp (Int.floor_le (p.ofLp i / δ))
        have hm_hi : p.ofLp i < ((m i : ℝ) + 1) * δ :=
          (div_lt_iff₀ hδ₀).mp (Int.lt_floor_add_one (p.ofLp i / δ))
        have h1 : ((m i : ℝ) - 1 / 2) * δ < ((kf.1 i : ℝ) + 1) * δ := by linarith
        have h2 : (kf.1 i : ℝ) * δ < ((m i : ℝ) + 3 / 2) * δ := by linarith
        have hd1 := (mul_lt_mul_iff_left₀ hδ₀).mp h1
        have hd2 := (mul_lt_mul_iff_left₀ hδ₀).mp h2
        constructor
        · have hlt : m i - 2 < kf.1 i := by
            exact_mod_cast (by push_cast; linarith : ((m i - 2 : ℤ) : ℝ) < (kf.1 i : ℝ))
          omega
        · have hlt : kf.1 i < m i + 2 := by
            exact_mod_cast (by push_cast; linarith : (kf.1 i : ℝ) < ((m i + 2 : ℤ) : ℝ))
          omega
      have hBox3_card : Box3.card = 9 := by
        rw [Fintype.card_piFinset, Fin.prod_univ_two]
        have heach : ∀ i : Fin 2, (Finset.Icc (m i - 1) (m i + 1)).card = 3 := fun i ↦ by
          rw [Int.card_Icc]
          omega
        rw [heach 0, heach 1]
        rfl
      rw [hFib_card]
      exact (Finset.card_le_card hFib_sub).trans_eq hBox3_card
    calc F.card = F.attach.card := Finset.card_attach.symm
      _ ≤ ∑ v ∈ D, (F.attach.filter fun k ↦ v_of k = v).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ D, 9 := Finset.sum_le_sum hfib
      _ = 9 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨M, hM_sub_coe, _, hM_pair, hM_cov⟩ :=
    exists_maximal_separated_finset D.finite_toSet.isBounded hsq_pos
  have hM_sub : M ⊆ D := Finset.coe_subset.mp hM_sub_coe
  have hM_card : M.card ≤ (4 * L + 7) ^ 2 := by
    refine card_sep_sqrt_in_closedBall_le hδ₀ L q' (fun m hm ↦ ?_) hM_pair
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hM_sub hm)
    exact hv_dist k
  have hD_le : (D.card : ℝ) ≤ (M.card : ℝ) * δ ^ (-γ) := by
    have hD_cov : D ⊆ M.biUnion fun m ↦ D.filter fun u ↦ dist u m ≤ Real.sqrt δ := fun u hu ↦ by
      obtain ⟨m, hm, hdist⟩ := hM_cov u hu
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hu, hdist⟩⟩
    have hball : ∀ m ∈ M, ((D.filter fun u ↦ dist u m ≤ Real.sqrt δ).card : ℝ) ≤ δ ^ (-γ) :=
      fun m hm ↦ by
        obtain ⟨km, _, rfl⟩ := Finset.mem_image.mp (hM_sub hm)
        have hbad : v_of km ∈ badDirections δ γ Aδ E Cδ :=
          (mem_symBadDirections_iff.mp (hv_B km)).2.1
        have hnot_good : v_of km ∉ goodDirections δ γ Aδ E Cδ :=
          (mem_badDirections_iff.mp hbad).2
        have hlt_box : (((boxDirections δ Aδ E k₀).filter
            fun u ↦ dist u (v_of km) ≤ Real.sqrt δ).card : ℝ) < δ ^ (-γ) := by
          by_contra! hge
          exact hnot_good (mem_goodDirections_iff.mpr
            ⟨(mem_badDirections_iff.mp hbad).1, k₀, hk₀, hge⟩)
        have hsub_box : D.filter (fun u ↦ dist u (v_of km) ≤ Real.sqrt δ) ⊆
            (boxDirections δ Aδ E k₀).filter (fun u ↦ dist u (v_of km) ≤ Real.sqrt δ) := by
          intro u hu
          obtain ⟨huD, hdist⟩ := Finset.mem_filter.mp hu
          obtain ⟨ku, _, rfl⟩ := Finset.mem_image.mp huD
          exact Finset.mem_filter.mpr ⟨hv_box ku, hdist⟩
        have hle_nat : ((D.filter fun u ↦ dist u (v_of km) ≤ Real.sqrt δ).card : ℝ) ≤
            (((boxDirections δ Aδ E k₀).filter
              fun u ↦ dist u (v_of km) ≤ Real.sqrt δ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_box
        exact hle_nat.trans hlt_box.le
    have hnat : (D.card : ℝ) ≤ ∑ m ∈ M, ((D.filter fun u ↦ dist u m ≤ Real.sqrt δ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hD_cov).trans Finset.card_biUnion_le
    exact hnat.trans ((Finset.sum_le_sum hball).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hF_real : (F.card : ℝ) ≤ 9 * (D.card : ℝ) := by exact_mod_cast hF_le_9D
  have hM_real : (M.card : ℝ) ≤ ((4 * L + 7) ^ 2 : ℝ) := by exact_mod_cast hM_card
  calc (F.card : ℝ) ≤ 9 * (D.card : ℝ) := hF_real
    _ ≤ 9 * ((M.card : ℝ) * δ ^ (-γ)) := mul_le_mul_of_nonneg_left hD_le (by norm_num)
    _ ≤ 9 * (((4 * L + 7) ^ 2 : ℝ) * δ ^ (-γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM_real (by positivity)) (by norm_num)
    _ = (9 * (4 * L + 7) ^ 2 : ℝ) * δ ^ (-γ) := by ring

private lemma card_common_badBoxNeighbors_le {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 10000)
    {Aδ : Set (EuclideanSpace ℝ (Fin 2))} {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE_sph : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hE_symm : ∀ e ∈ E, -e ∈ E) {Cδ : Finset (Fin 2 → ℤ)}
    {k₁ k₂ : Fin 2 → ℤ} (hk₁ : k₁ ∈ Cδ)
    (hdist : Real.sqrt δ ≤ dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂))
    {F : Finset (Fin 2 → ℤ)}
    (hF : ∀ k ∈ F, k ∈ badBoxNeighbors δ γ Aδ E Cδ k₁ ∧ k ∈ badBoxNeighbors δ γ Aδ E Cδ k₂) :
    (F.card : ℝ) ≤ 150000 * δ ^ (-γ) := by
  classical
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  let c₁ := gridCenter 2 δ k₁
  let c₂ := gridCenter 2 δ k₂
  have hd_pos : 0 < ‖c₂ - c₁‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hsq_pos.trans_le hdist
  obtain ⟨q₁, q₂, hcov2⟩ := two_annuli_inter_covered_by_two_balls hd_pos
    (r := 3 * δ) (by positivity) (by linarith)
  have hrad_le : 5 * (3 * δ) / ‖c₂ - c₁‖ + Real.sqrt (12 * (3 * δ)) ≤ 21 * Real.sqrt δ := by
    have h1 : 5 * (3 * δ) / ‖c₂ - c₁‖ ≤ 15 * Real.sqrt δ := by
      rw [← dist_eq_norm, dist_comm]
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 15 * δ) hsq_pos hdist
      have hsimp : 15 * δ / Real.sqrt δ = 15 * Real.sqrt δ := by
        calc 15 * δ / Real.sqrt δ
            = 15 * (Real.sqrt δ * Real.sqrt δ) / Real.sqrt δ := by
                conv_lhs => lhs; rhs; rw [← Real.mul_self_sqrt hδ₀.le]
          _ = 15 * Real.sqrt δ := by field_simp [hsq_pos.ne']
      exact (show 5 * (3 * δ) / dist c₁ c₂ = 15 * δ / dist c₁ c₂ by ring).trans_le
        (hdiv.trans_eq hsimp)
    have h2 : Real.sqrt (12 * (3 * δ)) = 6 * Real.sqrt δ := by
      rw [show 12 * (3 * δ) = (6 : ℝ) ^ 2 * δ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith
  let F₁ := F.filter fun k ↦ dist (gridCenter 2 δ k) q₁ ≤ 21 * Real.sqrt δ
  let F₂ := F.filter fun k ↦ dist (gridCenter 2 δ k) q₂ ≤ 21 * Real.sqrt δ
  have hF_cov : F ⊆ F₁ ∪ F₂ := fun k hk ↦ by
    obtain ⟨hn₁, hn₂⟩ := hF k hk
    have hann : ∀ {j}, k ∈ badBoxNeighbors δ γ Aδ E Cδ j →
        |‖gridCenter 2 δ k - gridCenter 2 δ j‖ - 1| ≤ 3 * δ := fun {j} hnj ↦ by
      obtain ⟨_, hrel⟩ := mem_badBoxNeighbors_iff.mp hnj
      have hrel' := (gridBoxRel_symBad_comm hE_symm).mp hrel
      obtain ⟨x, ⟨_, hxk⟩, y, ⟨_, hyj⟩, hxyB⟩ := gridBoxRel_iff.mp hrel'
      have hnorm1 : ‖x - y‖ = 1 := by
        rw [← norm_neg, neg_sub]
        simpa [Metric.mem_sphere] using hE_sph (mem_symBadDirections_iff.mp hxyB).1
      have hcx : ‖gridCenter 2 δ k - x‖ ≤ Real.sqrt 2 * (δ / 2) := by
        rw [norm_sub_rev]; simpa [dist_eq_norm] using dist_gridCenter_le hxk
      have hyc : ‖y - gridCenter 2 δ j‖ ≤ Real.sqrt 2 * (δ / 2) := by
        simpa [dist_eq_norm] using dist_gridCenter_le hyj
      calc |‖gridCenter 2 δ k - gridCenter 2 δ j‖ - 1|
          = |‖gridCenter 2 δ k - gridCenter 2 δ j‖ - ‖x - y‖| := by rw [hnorm1]
        _ ≤ ‖(gridCenter 2 δ k - x) + (y - gridCenter 2 δ j)‖ := by
            simpa [show (gridCenter 2 δ k - gridCenter 2 δ j) - (x - y) =
              (gridCenter 2 δ k - x) + (y - gridCenter 2 δ j) by abel] using
              abs_norm_sub_norm_le (gridCenter 2 δ k - gridCenter 2 δ j) (x - y)
        _ ≤ 3 * δ := (norm_add_le _ _).trans (by nlinarith [sqrt_two_le_three_halves'])
    rcases hcov2 (gridCenter 2 δ k) (hann hn₁) (hann hn₂) with hb₁ | hb₂
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hk, (Metric.mem_closedBall.mp hb₁).trans hrad_le⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hk, (Metric.mem_closedBall.mp hb₂).trans hrad_le⟩)
  have hb₁ : (F₁.card : ℝ) ≤ (9 * (4 * 21 + 7) ^ 2 : ℝ) * δ ^ (-γ) :=
    card_badBoxNeighbors_inter_closedBall_le hδ₀ hδ hk₁ 21 q₁
      (fun k hk ↦ ( hF k (Finset.mem_filter.mp hk).1 ).1)
      (fun k hk ↦ by simpa using (Finset.mem_filter.mp hk).2)
  have hb₂ : (F₂.card : ℝ) ≤ (9 * (4 * 21 + 7) ^ 2 : ℝ) * δ ^ (-γ) :=
    card_badBoxNeighbors_inter_closedBall_le hδ₀ hδ hk₁ 21 q₂
      (fun k hk ↦ ( hF k (Finset.mem_filter.mp hk).1 ).1)
      (fun k hk ↦ by simpa using (Finset.mem_filter.mp hk).2)
  have hunion : (F.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hF_cov).trans (Finset.card_union_le _ _)
  have hconst : (9 * ((4 : ℝ) * 21 + 7) ^ 2) + (9 * ((4 : ℝ) * 21 + 7) ^ 2) ≤ 150000 := by
    norm_num
  calc (F.card : ℝ) ≤ (F₁.card : ℝ) + (F₂.card : ℝ) := hunion
    _ ≤ ((9 * (4 * 21 + 7) ^ 2 : ℝ) + (9 * (4 * 21 + 7) ^ 2 : ℝ)) * δ ^ (-γ) := by
        linarith [hb₁, hb₂]
    _ ≤ 150000 * δ ^ (-γ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma card_separatedNeighborPairs_ge_half_sq {δ γ : ℝ} (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / 10000) {Aδ : Set (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {Cδ : Finset (Fin 2 → ℤ)}
    {k₀ : Fin 2 → ℤ} (hk₀ : k₀ ∈ Cδ)
    (hdeg : 2200 * δ ^ (-γ) < ((badBoxNeighbors δ γ Aδ E Cδ k₀).card : ℝ)) :
    ((badBoxNeighbors δ γ Aδ E Cδ k₀).card : ℝ) ^ 2 / 2 ≤
      ((separatedNeighborPairs δ γ Aδ E Cδ k₀).card : ℝ) := by
  classical
  let N₀ := badBoxNeighbors δ γ Aδ E Cδ k₀
  let Far : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := fun k₁ ↦
    N₀.filter fun k₂ ↦ Real.sqrt δ ≤ dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂)
  have hfar_ge : ∀ k₁ ∈ N₀, (N₀.card : ℝ) / 2 ≤ ((Far k₁).card : ℝ) := fun k₁ _ ↦ by
    let Near := N₀.filter fun k₂ ↦ ¬ Real.sqrt δ ≤ dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂)
    have hsplit : N₀.card = (Far k₁).card + Near.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hnear_raw :=
      card_badBoxNeighbors_inter_closedBall_le (γ := γ) (Aδ := Aδ) (E := E) hδ₀ hδ hk₀ 1
        (gridCenter 2 δ k₁) (Finset.filter_subset _ _)
        (fun k₂ hk₂ ↦ by
          have hnot : ¬ Real.sqrt δ ≤ dist (gridCenter 2 δ k₁) (gridCenter 2 δ k₂) :=
            (Finset.mem_filter.mp hk₂).2
          rw [Nat.cast_one, one_mul, dist_comm]
          linarith)
    have hnear_le : (Near.card : ℝ) ≤ 1089 * δ ^ (-γ) :=
      hnear_raw.trans_eq (by norm_num)
    have hsum_r : (N₀.card : ℝ) = ((Far k₁).card : ℝ) + (Near.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hP_eq : (separatedNeighborPairs δ γ Aδ E Cδ k₀).card = ∑ k₁ ∈ N₀, (Far k₁).card := by
    have hbij : separatedNeighborPairs δ γ Aδ E Cδ k₀ =
        N₀.biUnion fun k₁ ↦ (Far k₁).image fun k₂ ↦ (k₁, k₂) := by
      ext ⟨k₁, k₂⟩
      simp only [mem_separatedNeighborPairs_iff, Finset.mem_biUnion, Finset.mem_image,
        Far, Finset.mem_filter, Prod.mk.injEq]
      exact ⟨fun ⟨⟨h1, h2⟩, hd⟩ ↦ ⟨k₁, h1, k₂, ⟨h2, hd⟩, rfl, rfl⟩,
        fun ⟨_, h1, _, ⟨h2, hd⟩, rfl, rfl⟩ ↦ ⟨⟨h1, h2⟩, hd⟩⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hab ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
      exact (Prod.mk.inj h2).1.symm
  rw [hP_eq]
  push_cast
  calc (N₀.card : ℝ) ^ 2 / 2
      = ∑ _k₁ ∈ N₀, (N₀.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ k₁ ∈ N₀, ((Far k₁).card : ℝ) := Finset.sum_le_sum hfar_ge

/-- **Case (ii): Many Bad Directions.**
If $0 < \delta \le 1 / 10000$, $\gamma \in \mathbb{R}$, $E \subseteq S^1$ is antipodally symmetric
and $\delta$-separated with $\# E \ge 1 / (2\delta)$, every $e \in E$ is realized in $A_\delta$,
$\mathcal{C}_\delta$ contains all $\delta$-grid boxes occupied by $A_\delta$, and
$\#\mathrm{good}(\gamma) < 1 / (8\delta)$, then
$(1 / 158400) \min(\delta^{-(1 - \gamma)}, \delta^{-(2 - \gamma) / 3}) \le \#\mathcal{C}_\delta$. -/
theorem card_occupiedGridBoxes_ge_of_bad {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 10000)
    {Aδ : Set (EuclideanSpace ℝ (Fin 2))} {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hE_sph : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hE_symm : ∀ e ∈ E, -e ∈ E)
    (hE_sep : ((E : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun u v ↦ δ ≤ dist u v))
    (hE_card : 1 / (2 * δ) ≤ (E.card : ℝ))
    (hreal : ∀ e ∈ E, ∃ x₁ ∈ Aδ, ∃ x₂ ∈ Aδ, x₂ - x₁ = e)
    {Cδ : Finset (Fin 2 → ℤ)} (hocc : occupiedGridBoxes 2 δ Aδ ⊆ (Cδ : Set (Fin 2 → ℤ)))
    (hgood_lt : ((goodDirections δ γ Aδ E Cδ).card : ℝ) < 1 / (8 * δ)) :
    (1 / 158400 : ℝ) * min (δ ^ (-(1 - γ))) (δ ^ (-(2 - γ) / 3)) ≤ (Cδ.card : ℝ) := by
  classical
  have hδ100 : δ ≤ 1 / 100 := by linarith
  let B := symBadDirections δ γ Aδ E Cδ
  have hB_card : 1 / (4 * δ) ≤ (B.card : ℝ) :=
    card_symBadDirections_ge hδ₀ hE_symm hE_card hgood_lt
  have hB_sub_E : B ⊆ E := fun e he ↦ (mem_symBadDirections_iff.mp he).1
  have hB_pos : (0 : ℝ) < B.card := (by positivity : 0 < 1 / (4 * δ)).trans_le hB_card
  obtain ⟨b₀, hb₀⟩ : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hB_pos)
  obtain ⟨xb₀, hxb₀, _, _, _⟩ := hreal b₀ (hB_sub_E hb₀)
  have hCδ_ne : Cδ.Nonempty := by
    obtain ⟨k, hk⟩ := (occupiedGridBoxes_nonempty_iff hδ₀).mpr ⟨xb₀, hxb₀⟩
    exact ⟨k, hocc hk⟩
  have hCδ_pos : (0 : ℝ) < Cδ.card := by exact_mod_cast hCδ_ne.card_pos
  let N : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := badBoxNeighbors δ γ Aδ E Cδ
  have hsum_deg : 1 / (36 * δ) ≤ ∑ k ∈ Cδ, ((N k).card : ℝ) := by
    let Efib : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Finset (EuclideanSpace ℝ (Fin 2)) := fun p ↦
      B.filter fun e ↦ ∃ x₁ ∈ Aδ ∩ gridBox 2 δ p.1, ∃ x₂ ∈ Aδ ∩ gridBox 2 δ p.2, x₂ - x₁ = e
    let pairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
      Cδ.biUnion fun k₁ ↦ (N k₁).image fun k₂ ↦ (k₁, k₂)
    have hB_cov : B ⊆ pairs.biUnion Efib := fun e heB ↦ by
      obtain ⟨x₁, hx₁A, x₂, hx₂A, hsub⟩ := hreal e (hB_sub_E heB)
      obtain ⟨k₁, hxk₁⟩ := mem_iUnion.mp ((iUnion_gridBox hδ₀).symm ▸ mem_univ x₁)
      obtain ⟨k₂, hxk₂⟩ := mem_iUnion.mp ((iUnion_gridBox hδ₀).symm ▸ mem_univ x₂)
      refine Finset.mem_biUnion.mpr ⟨(k₁, k₂), Finset.mem_biUnion.mpr ⟨k₁,
        hocc ⟨x₁, hx₁A, hxk₁⟩, Finset.mem_image.mpr ⟨k₂, ?_, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨heB, x₁, ⟨hx₁A, hxk₁⟩, x₂, ⟨hx₂A, hxk₂⟩, hsub⟩⟩
      exact mem_badBoxNeighbors_iff.mpr ⟨hocc ⟨x₂, hx₂A, hxk₂⟩,
        gridBoxRel_iff.mpr ⟨x₁, ⟨hx₁A, hxk₁⟩, x₂, ⟨hx₂A, hxk₂⟩, hsub ▸ heB⟩⟩
    have hfib_le : ∀ p, (Efib p).card ≤ 9 := fun p ↦ by
      rcases (Efib p).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
      · simp [hemp]
      · obtain ⟨huB, y₁, ⟨_, hy₁k⟩, y₂, ⟨_, hy₂k⟩, hyu⟩ := Finset.mem_filter.mp hu
        have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hE_sph (hB_sub_E huB)
        let r : ℝ := 2 * Real.sqrt 2 * δ
        have hr_half : r ≤ 1 / 2 := by dsimp [r]; nlinarith [sqrt_two_le_three_halves']
        have hsub_cap : (Efib p : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.closedBall u r := fun v hv ↦ by
          obtain ⟨hvB, x₁, ⟨_, hx₁k⟩, x₂, ⟨_, hx₂k⟩, hxv⟩ :=
            Finset.mem_filter.mp (Finset.mem_coe.mp hv)
          refine ⟨hE_sph (hB_sub_E hvB), ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, ← hxv, ← hyu,
            show (x₂ - x₁) - (y₂ - y₁) = (x₂ - y₂) - (x₁ - y₁) by abel]
          have hd1 : ‖x₁ - y₁‖ ≤ Real.sqrt 2 * δ := by
            simpa [dist_eq_norm] using dist_le_of_mem_gridBox hx₁k hy₁k
          have hd2 : ‖x₂ - y₂‖ ≤ Real.sqrt 2 * δ := by
            simpa [dist_eq_norm] using dist_le_of_mem_gridBox hx₂k hy₂k
          dsimp [r]; linarith [norm_sub_le (x₂ - y₂) (x₁ - y₁)]
        have hpack := Metric.card_le_of_pairwise_le_dist_sphere_inter_closedBall hu_norm
          (by positivity) hr_half hδ₀ hsub_cap
          (hE_sep.mono (Finset.coe_subset.mpr ((Finset.filter_subset _ B).trans hB_sub_E)))
        rw [finrank_euclideanSpace_fin] at hpack
        have hval : (1 + 2 * Real.sqrt 2 * r / δ) ^ (2 - 1) = 9 := by
          dsimp [r]; field_simp [hδ₀.ne']; rw [Real.sq_sqrt zero_le_two]; ring
        exact_mod_cast hval ▸ hpack
    have hpairs_eq : pairs.card = ∑ k₁ ∈ Cδ, (N k₁).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hab ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp₂
        exact (Prod.mk.inj h2).1.symm
    have hB_le : B.card ≤ 9 * ∑ k₁ ∈ Cδ, (N k₁).card := by
      rw [← hpairs_eq]
      exact (Finset.card_le_card hB_cov).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun p _ ↦ hfib_le p).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm])))
    have hB_real : (B.card : ℝ) ≤ 9 * ∑ k₁ ∈ Cδ, ((N k₁).card : ℝ) := by exact_mod_cast hB_le
    linarith [show (1 / (4 * δ)) / 9 = 1 / (36 * δ) by ring]
  let C'δ := Cδ.filter fun k ↦ ((N k).card : ℝ) ≤ 2200 * δ ^ (-γ)
  let H := Cδ.filter fun k ↦ ¬ ((N k).card : ℝ) ≤ 2200 * δ ^ (-γ)
  have hsplit_sum : ∑ k ∈ Cδ, ((N k).card : ℝ) =
      (∑ k ∈ C'δ, ((N k).card : ℝ)) + ∑ k ∈ H, ((N k).card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Cδ _ _).symm
  by_cases hlow : 1 / (72 * δ) ≤ ∑ k ∈ C'δ, ((N k).card : ℝ)
  · have hC'_le : ∑ k ∈ C'δ, ((N k).card : ℝ) ≤ (Cδ.card : ℝ) * (2200 * δ ^ (-γ)) := calc
      ∑ k ∈ C'δ, ((N k).card : ℝ)
        ≤ ∑ _k ∈ C'δ, (2200 * δ ^ (-γ)) :=
          Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
      _ = (C'δ.card : ℝ) * (2200 * δ ^ (-γ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Cδ.card : ℝ) * (2200 * δ ^ (-γ)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
    have h1 : 1 / (72 * δ) ≤ (Cδ.card : ℝ) * (2200 * δ ^ (-γ)) := hlow.trans hC'_le
    have hrpow : δ⁻¹ * δ ^ γ = δ ^ (-(1 - γ)) := by
      rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ₀]
      congr 1; ring
    have h2 : (1 / 158400 : ℝ) * δ ^ (-(1 - γ)) ≤ (Cδ.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ ^ γ / 2200)
      have hlhs : (1 / (72 * δ)) * (δ ^ γ / 2200) = (1 / 158400 : ℝ) * δ ^ (-(1 - γ)) := by
        calc (1 / (72 * δ)) * (δ ^ γ / 2200)
            = (1 / 158400 : ℝ) * (δ⁻¹ * δ ^ γ) := by field_simp [hδ₀.ne']; ring
          _ = (1 / 158400 : ℝ) * δ ^ (-(1 - γ)) := by rw [hrpow]
      have hrhs : ((Cδ.card : ℝ) * (2200 * δ ^ (-γ))) * (δ ^ γ / 2200) = (Cδ.card : ℝ) := by
        have hcancel : δ ^ (-γ) * δ ^ γ = 1 := by
          rw [← Real.rpow_add hδ₀, neg_add_cancel, Real.rpow_zero]
        calc ((Cδ.card : ℝ) * (2200 * δ ^ (-γ))) * (δ ^ γ / 2200)
            = (Cδ.card : ℝ) * (δ ^ (-γ) * δ ^ γ) := by ring
          _ = (Cδ.card : ℝ) := by rw [hcancel, mul_one]
      rwa [hlhs, hrhs] at hm
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans h2
  · push Not at hlow
    have hhigh : 1 / (72 * δ) ≤ ∑ k ∈ H, ((N k).card : ℝ) := by
      linarith [show 1 / (36 * δ) = 1 / (72 * δ) + 1 / (72 * δ) by ring]
    have hH_sub : H ⊆ Cδ := Finset.filter_subset _ _
    have hcs_H : (∑ k ∈ H, ((N k).card : ℝ)) ^ 2 ≤
        (Cδ.card : ℝ) * ∑ k ∈ H, ((N k).card : ℝ) ^ 2 := calc
      (∑ k ∈ H, ((N k).card : ℝ)) ^ 2
        ≤ (H.card : ℝ) * ∑ k ∈ H, ((N k).card : ℝ) ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq H (fun _ ↦ (1 : ℝ)) (fun k ↦ ((N k).card : ℝ))
      _ ≤ (Cδ.card : ℝ) * ∑ k ∈ H, ((N k).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hH_sub)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    let P := separatedNeighborPairs δ γ Aδ E Cδ
    have hP_low : ((1 / (72 * δ)) ^ 2 / (Cδ.card : ℝ)) / 2 ≤ ∑ k ∈ H, ((P k).card : ℝ) := by
      have hsq_ge : (1 / (72 * δ)) ^ 2 / (Cδ.card : ℝ) ≤ ∑ k ∈ H, ((N k).card : ℝ) ^ 2 := by
        rw [div_le_iff₀ hCδ_pos, mul_comm _ (Cδ.card : ℝ)]
        have h1 : (1 / (72 * δ)) ^ 2 ≤ (∑ k ∈ H, ((N k).card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhigh 2
        exact h1.trans hcs_H
      calc ((1 / (72 * δ)) ^ 2 / (Cδ.card : ℝ)) / 2
          ≤ (∑ k ∈ H, ((N k).card : ℝ) ^ 2) / 2 :=
            div_le_div_of_nonneg_right hsq_ge zero_le_two
        _ = ∑ k ∈ H, (((N k).card : ℝ) ^ 2 / 2) := Finset.sum_div _ _ _
        _ ≤ ∑ k ∈ H, ((P k).card : ℝ) := Finset.sum_le_sum fun k hk ↦ by
            obtain ⟨hkC, hnot⟩ := Finset.mem_filter.mp hk
            exact card_separatedNeighborPairs_ge_half_sq hδ₀ hδ hkC (lt_of_not_ge hnot)
    let SepPairs := (Cδ ×ˢ Cδ).filter fun p ↦
      Real.sqrt δ ≤ dist (gridCenter 2 δ p.1) (gridCenter 2 δ p.2)
    let Triples : Finset ((Fin 2 → ℤ) × ((Fin 2 → ℤ) × (Fin 2 → ℤ))) :=
      H.biUnion fun k ↦ (P k).image fun p ↦ (k, p)
    have hT_card1 : Triples.card = ∑ k ∈ H, (P k).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ ↦
          Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro a _ b _ hab
        refine Finset.disjoint_left.mpr fun _ ht₁ ht₂ ↦ hab ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht₁
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht₂
        exact (Prod.mk.inj h2).1.symm
    let Fib2 : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → Finset (Fin 2 → ℤ) := fun p ↦
      H.filter fun k ↦ p ∈ P k
    have hT_cov : Triples ⊆ SepPairs.biUnion fun p ↦ (Fib2 p).image fun k ↦ (k, p) := by
      intro ⟨k, p⟩ ht
      obtain ⟨k', hk'H, hp1⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨p', hp'P, heq⟩ := Finset.mem_image.mp hp1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨⟨hn1, hn2⟩, hdist⟩ := mem_separatedNeighborPairs_iff.mp hp'P
      refine Finset.mem_biUnion.mpr ⟨p', Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem_badBoxNeighbors_iff.mp hn1).1,
          (mem_badBoxNeighbors_iff.mp hn2).1⟩, hdist⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨hk'H, hp'P⟩, rfl⟩
    have hFib2_le : ∀ p ∈ SepPairs, ((Fib2 p).card : ℝ) ≤ 150000 * δ ^ (-γ) := fun p hp ↦ by
      obtain ⟨hp_prod, hdist⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk₁C, _⟩ := Finset.mem_product.mp hp_prod
      refine card_common_badBoxNeighbors_le (γ := γ) (Aδ := Aδ) (Cδ := Cδ) hδ₀ hδ hE_sph hE_symm
        hk₁C hdist (F := Fib2 p) fun k hk ↦ ?_
      obtain ⟨hkH, hpP⟩ := Finset.mem_filter.mp hk
      have hkC : k ∈ Cδ := hH_sub hkH
      obtain ⟨⟨hn1, hn2⟩, _⟩ := mem_separatedNeighborPairs_iff.mp hpP
      obtain ⟨_, hrel1⟩ := mem_badBoxNeighbors_iff.mp hn1
      obtain ⟨_, hrel2⟩ := mem_badBoxNeighbors_iff.mp hn2
      exact ⟨mem_badBoxNeighbors_iff.mpr ⟨hkC, (gridBoxRel_symBad_comm hE_symm).mp hrel1⟩,
        mem_badBoxNeighbors_iff.mpr ⟨hkC, (gridBoxRel_symBad_comm hE_symm).mp hrel2⟩⟩
    have hP_high : ∑ k ∈ H, ((P k).card : ℝ) ≤ 150000 * δ ^ (-γ) * (Cδ.card : ℝ) ^ 2 := by
      have hnat : Triples.card ≤ ∑ p ∈ SepPairs, (Fib2 p).card := calc
        Triples.card ≤ ∑ p ∈ SepPairs, ((Fib2 p).image fun k ↦ (k, p)).card :=
          (Finset.card_le_card hT_cov).trans Finset.card_biUnion_le
        _ ≤ ∑ p ∈ SepPairs, (Fib2 p).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      have hreal_t : ∑ k ∈ H, ((P k).card : ℝ) ≤ ∑ p ∈ SepPairs, ((Fib2 p).card : ℝ) := by
        rw [← Nat.cast_sum, ← hT_card1, ← Nat.cast_sum]
        exact_mod_cast hnat
      have hSep_le : (SepPairs.card : ℝ) ≤ (Cδ.card : ℝ) ^ 2 := by
        have h1 : SepPairs.card ≤ Cδ.card * Cδ.card :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product _ _)
        rw [sq]; exact_mod_cast h1
      calc ∑ k ∈ H, ((P k).card : ℝ)
          ≤ ∑ p ∈ SepPairs, ((Fib2 p).card : ℝ) := hreal_t
        _ ≤ ∑ _p ∈ SepPairs, (150000 * δ ^ (-γ)) := Finset.sum_le_sum hFib2_le
        _ = (SepPairs.card : ℝ) * (150000 * δ ^ (-γ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Cδ.card : ℝ) ^ 2 * (150000 * δ ^ (-γ)) :=
            mul_le_mul_of_nonneg_right hSep_le (by positivity)
        _ = 150000 * δ ^ (-γ) * (Cδ.card : ℝ) ^ 2 := by ring
    have hcomb := hP_low.trans hP_high
    have hcube : ((1 / 2000 : ℝ) * δ ^ (-(2 - γ) / 3)) ^ 3 ≤ (Cδ.card : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hcomb)
        (mul_nonneg hCδ_pos.le (Real.rpow_nonneg hδ₀.le γ))
      have hlhs : ((1 / (72 * δ)) ^ 2 / (Cδ.card : ℝ)) * ((Cδ.card : ℝ) * δ ^ γ) =
          (1 / 5184 : ℝ) * δ ^ (-(2 - γ)) := by
        have hd : δ⁻¹ ^ 2 * δ ^ γ = δ ^ (-(2 - γ)) := by
          rw [inv_pow, ← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ₀.le, ← Real.rpow_add hδ₀]
          congr 1; push_cast; ring
        calc ((1 / (72 * δ)) ^ 2 / (Cδ.card : ℝ)) * ((Cδ.card : ℝ) * δ ^ γ)
            = (1 / 5184 : ℝ) * (δ⁻¹ ^ 2 * δ ^ γ) := by
                field_simp [hCδ_pos.ne', hδ₀.ne']; ring
          _ = (1 / 5184 : ℝ) * δ ^ (-(2 - γ)) := by rw [hd]
      have hrhs : (150000 * δ ^ (-γ) * (Cδ.card : ℝ) ^ 2 * 2) * ((Cδ.card : ℝ) * δ ^ γ) =
          300000 * (Cδ.card : ℝ) ^ 3 := by
        have hcancel : δ ^ (-γ) * δ ^ γ = 1 := by
          rw [← Real.rpow_add hδ₀, neg_add_cancel, Real.rpow_zero]
        calc (150000 * δ ^ (-γ) * (Cδ.card : ℝ) ^ 2 * 2) * ((Cδ.card : ℝ) * δ ^ γ)
            = 300000 * (Cδ.card : ℝ) ^ 3 * (δ ^ (-γ) * δ ^ γ) := by ring
          _ = 300000 * (Cδ.card : ℝ) ^ 3 := by rw [hcancel, mul_one]
      rw [hlhs, hrhs] at hmul
      have hpow3 : ((1 / 2000 : ℝ) * δ ^ (-(2 - γ) / 3)) ^ 3 =
          (1 / 8000000000 : ℝ) * δ ^ (-(2 - γ)) := by
        rw [mul_pow, ← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ₀.le]
        congr 1 <;> norm_num
      rw [hpow3]
      have hc : (1 / 8000000000 : ℝ) ≤ (1 / 5184) / 300000 := by norm_num
      have hdiv : (1 / 5184 : ℝ) / 300000 * δ ^ (-(2 - γ)) ≤ (Cδ.card : ℝ) ^ 3 := by linarith
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hdiv
    have hc_le : (1 / 2000 : ℝ) * δ ^ (-(2 - γ) / 3) ≤ (Cδ.card : ℝ) := by
      by_contra! hlt
      have hlt3 : (Cδ.card : ℝ) ^ 3 < ((1 / 2000 : ℝ) * δ ^ (-(2 - γ) / 3)) ^ 3 :=
        pow_lt_pow_left₀ hlt hCδ_pos.le (by omega)
      linarith
    have hconst : (1 / 158400 : ℝ) ≤ 1 / 2000 := by norm_num
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right hconst (by positivity)).trans hc_le)

end BadDirectionsBound

/-! ### 3. Synthesis at $\gamma = 2 / 7$ and $\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$ -/

section FourSeventhsLowerBound

/-- **Quantitative $\delta$-box lower bound at $\gamma = 2 / 7$.** For every planar dipole Kakeya
set $A \in \mathcal{DK}_2$ and every scale $0 < \delta \le 1 / 10000$, the number of $\delta$-grid
boxes occupied by $A$ satisfies
$(1 / 31000000000) \, \delta^{-4 / 7} / \log(2 / \delta) \le \#\mathcal{C}_\delta(A)$. -/
theorem card_occupiedGridBoxes_ge_four_sevenths {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsDipoleKakeyaSet 2 A) {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 10000) :
    (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) / Real.log (2 / δ) ≤
      ((occupiedGridBoxes 2 δ A).ncard : ℝ) := by
  classical
  obtain ⟨E, hE_sph, hE_symm, _, hE_sep, _, hE_card⟩ :=
    exists_symmetric_maximal_separated_sphere hδ₀ (by linarith)
  choose fx hfx fy hfy hsub using fun e : E ↦ hA.exists_pair_sub_eq (hE_sph e.2)
  let Aδ_fin : Finset (EuclideanSpace ℝ (Fin 2)) := E.attach.image fx ∪ E.attach.image fy
  let Aδ : Set (EuclideanSpace ℝ (Fin 2)) := (Aδ_fin : Set (EuclideanSpace ℝ (Fin 2)))
  have hAδ_sub : Aδ ⊆ A := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with h1 | h2
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1; exact hfx e
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h2; exact hfy e
  have hreal : ∀ e ∈ E, ∃ x₁ ∈ Aδ, ∃ x₂ ∈ Aδ, x₂ - x₁ = e := fun e he ↦
    ⟨fx ⟨e, he⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
      fy ⟨e, he⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
      hsub ⟨e, he⟩⟩
  have hocc_fin := occupiedGridBoxes_finite_of_isBounded hδ₀ (hA.isBounded.subset hAδ_sub)
  let Cδ : Finset (Fin 2 → ℤ) := hocc_fin.toFinset
  have hCδ_coe : (Cδ : Set (Fin 2 → ℤ)) = occupiedGridBoxes 2 δ Aδ := hocc_fin.coe_toFinset
  have hCδ_le_A : (Cδ.card : ℝ) ≤ ((occupiedGridBoxes 2 δ A).ncard : ℝ) := by
    have hfinA := occupiedGridBoxes_finite_of_isBounded hδ₀ hA.isBounded
    have hnc := Set.ncard_le_ncard (hCδ_coe.subset.trans (occupiedGridBoxes_mono hAδ_sub)) hfinA
    rw [Set.ncard_coe_finset] at hnc
    exact_mod_cast hnc
  let γ : ℝ := 2 / 7
  by_cases hgood : 1 / (8 * δ) ≤ ((goodDirections δ γ Aδ E Cδ).card : ℝ)
  · have hg := card_occupiedGridBoxes_ge_of_good hδ₀ hδ hE_sph hE_sep hCδ_coe.symm.subset hgood
    have hexp : (-2 : ℝ) * γ = -4 / 7 := by dsimp [γ]; ring
    rw [hexp] at hg
    exact hg.trans hCδ_le_A
  · push Not at hgood
    have hb := card_occupiedGridBoxes_ge_of_bad hδ₀ hδ hE_sph hE_symm hE_sep hE_card hreal
      hCδ_coe.symm.subset hgood
    have hmin : δ ^ (-4 / 7 : ℝ) ≤ min (δ ^ (-(1 - γ))) (δ ^ (-(2 - γ) / 3)) := by
      refine le_min ?_ ?_
      · have hexp1 : -(1 - γ) = (-5 / 7 : ℝ) := by dsimp [γ]; ring
        rw [hexp1]
        exact Real.rpow_le_rpow_of_exponent_ge hδ₀ (by linarith) (by norm_num)
      · have hexp2 : -(2 - γ) / 3 = (-4 / 7 : ℝ) := by dsimp [γ]; ring
        rw [hexp2]
    have hlog_ge_one : 1 ≤ Real.log (2 / δ) := by
      have hexp_lt : Real.exp 1 ≤ 2 / δ := by
        have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h20 : (3 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ₀]; linarith
        exact he3.trans h20
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp_lt)
    have hlog_pos : 0 < Real.log (2 / δ) := zero_lt_one.trans_le hlog_ge_one
    have hdiv_le : (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) / Real.log (2 / δ) ≤
        (1 / 158400 : ℝ) * min (δ ^ (-(1 - γ))) (δ ^ (-(2 - γ) / 3)) := by
      have h1 : (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) / Real.log (2 / δ) ≤
          (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) :=
        div_le_self (by positivity) hlog_ge_one
      have h2 : (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) ≤
          (1 / 158400 : ℝ) * δ ^ (-4 / 7 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hmin (by norm_num)))
    exact (hdiv_le.trans hb).trans hCδ_le_A

/-- **Planar lower box dimension bound.** Every planar dipole Kakeya set
$A \in \mathcal{DK}_2$ satisfies $\underline{\dim}_{\mathrm{B}}(A) \ge 4 / 7$. -/
theorem lowerBoxDim_ge_four_sevenths {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsDipoleKakeyaSet 2 A) :
    (4 / 7 : ℝ≥0∞) ≤ Metric.lowerBoxDim A := by
  classical
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra! hs_lt
  have hs_nn : s < (4 / 7 : ℝ≥0) := ENNReal.coe_lt_coe.mp (hs_lt.trans_eq (by norm_num))
  have hs_real : (s : ℝ) < 4 / 7 := by exact_mod_cast hs_nn
  let η : ℝ := (4 / 7 - (s : ℝ)) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let c₀ : ℝ := (1 / 31000000000 : ℝ) * (2 : ℝ) ^ (-4 / 7 : ℝ) * η
  have hc₀_pos : 0 < c₀ := by positivity
  let K_rhs : ℝ := 9 * ((C : ℝ) + 1)
  have hK_pos : 0 < K_rhs := by positivity
  let B_thr : ℝ := ((K_rhs + c₀) / c₀) ^ (η⁻¹)
  have hB_pos : 0 < B_thr := by positivity
  let δ_thr : ℝ := min (1 / 20000) (1 / B_thr)
  have hδ_thr_pos : 0 < δ_thr := lt_min (by norm_num) (by positivity)
  obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 (Real.toNNReal_pos.mpr hδ_thr_pos)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0
  have hε_le_thr : (ε : ℝ) ≤ δ_thr :=
    (NNReal.coe_le_coe.mpr hεδ).trans_eq (Real.coe_toNNReal _ hδ_thr_pos.le)
  have hε_le_num : (ε : ℝ) ≤ 1 / 20000 := hε_le_thr.trans (min_le_left _ _)
  have hε_le_B : (ε : ℝ) ≤ 1 / B_thr := hε_le_thr.trans (min_le_right _ _)
  have hB_le_inv : B_thr ≤ (ε : ℝ)⁻¹ := by
    rw [le_inv_comm₀ hB_pos hε_pos, ← one_div]
    exact hε_le_B
  let δ : ℝ := 2 * (ε : ℝ)
  have hδ₀ : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 10000 := by dsimp [δ]; linarith
  have hocc_ge := card_occupiedGridBoxes_ge_four_sevenths hA hδ₀ hδ_le
  have htoNN : Real.toNNReal (δ / 2) = ε := by
    have hhalf : δ / 2 = (ε : ℝ) := by dsimp [δ]; ring
    rw [hhalf, Real.toNNReal_coe]
  have hnc_enn : (((occupiedGridBoxes 2 δ A).ncard : ℕ) : ℝ≥0∞) ≤
      (9 : ℝ≥0∞) * ↑(C * ε⁻¹ ^ (s : ℝ)) := by
    have h1 := ENat.toENNReal_mono
      (occupiedGridBoxes_ncard_le_mul_coveringNumber (n := 2) (S := A) (A := A) hδ₀ Subset.rfl)
    rw [ENat.toENNReal_mul, htoNN] at h1
    have h3 : (((3 : ℕ∞) ^ 2).toENNReal) = (9 : ℝ≥0∞) := by norm_num
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcov zero_le)
  have hnc_real : ((occupiedGridBoxes 2 δ A).ncard : ℝ) ≤ K_rhs * ((ε : ℝ)⁻¹) ^ (s : ℝ) := by
    have hnn_eq : (9 : ℝ≥0∞) * ↑(C * ε⁻¹ ^ (s : ℝ)) = ↑((9 : ℝ≥0) * (C * ε⁻¹ ^ (s : ℝ))) := by
      push_cast; rfl
    rw [hnn_eq, ← ENNReal.coe_natCast, ENNReal.coe_le_coe] at hnc_enn
    have hr : ((occupiedGridBoxes 2 δ A).ncard : ℝ) ≤
        9 * ((C : ℝ) * ((ε : ℝ)⁻¹) ^ (s : ℝ)) := by exact_mod_cast hnc_enn
    have hpos_rpow : 0 ≤ ((ε : ℝ)⁻¹) ^ (s : ℝ) := by positivity
    dsimp [K_rhs]; nlinarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  have hlog_le : Real.log (2 / δ) ≤ η⁻¹ * ((ε : ℝ)⁻¹) ^ η := by
    have h2δ : 2 / δ = (ε : ℝ)⁻¹ := by dsimp [δ]; field_simp [hε_pos.ne']
    rw [h2δ]
    exact (Real.log_le_rpow_div (by positivity) hη_pos).trans_eq (by rw [div_eq_inv_mul])
  have hprod1 : (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) ≤
      (K_rhs * ((ε : ℝ)⁻¹) ^ (s : ℝ)) * (η⁻¹ * ((ε : ℝ)⁻¹) ^ η) := by
    have h1 := (div_le_iff₀ hlog_pos).mp (hocc_ge.trans hnc_real)
    exact h1.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have hlhs_eq : (1 / 31000000000 : ℝ) * δ ^ (-4 / 7 : ℝ) * η =
      c₀ * ((ε : ℝ)⁻¹) ^ ((s : ℝ) + 2 * η) := by
    have hd_rpow : δ ^ (-4 / 7 : ℝ) =
        (2 : ℝ) ^ (-4 / 7 : ℝ) * ((ε : ℝ)⁻¹) ^ (4 / 7 : ℝ) := by
      have hneg : (-4 / 7 : ℝ) = -(4 / 7 : ℝ) := by norm_num
      dsimp [δ]
      rw [Real.mul_rpow zero_le_two hε_pos.le]
      conv_lhs => rhs; rw [hneg, Real.rpow_neg hε_pos.le, ← Real.inv_rpow hε_pos.le]
    have hexp_eq : (4 / 7 : ℝ) = (s : ℝ) + 2 * η := by dsimp [η]; ring
    rw [hd_rpow, hexp_eq]
    dsimp [c₀]; ring
  have hrhs_eq : (K_rhs * ((ε : ℝ)⁻¹) ^ (s : ℝ)) * (η⁻¹ * ((ε : ℝ)⁻¹) ^ η) * η =
      K_rhs * ((ε : ℝ)⁻¹) ^ ((s : ℝ) + η) := by
    calc (K_rhs * ((ε : ℝ)⁻¹) ^ (s : ℝ)) * (η⁻¹ * ((ε : ℝ)⁻¹) ^ η) * η
        = K_rhs * (((ε : ℝ)⁻¹) ^ (s : ℝ) * ((ε : ℝ)⁻¹) ^ η) * (η⁻¹ * η) := by ring
      _ = K_rhs * ((ε : ℝ)⁻¹) ^ ((s : ℝ) + η) := by
          rw [inv_mul_cancel₀ hη_pos.ne', mul_one, ← Real.rpow_add (inv_pos.mpr hε_pos)]
  have hmul_eta := mul_le_mul_of_nonneg_right hprod1 hη_pos.le
  rw [hlhs_eq, hrhs_eq] at hmul_eta
  have hsplit_rpow : ((ε : ℝ)⁻¹) ^ ((s : ℝ) + 2 * η) =
      ((ε : ℝ)⁻¹) ^ ((s : ℝ) + η) * ((ε : ℝ)⁻¹) ^ η := by
    rw [show (s : ℝ) + 2 * η = ((s : ℝ) + η) + η by ring, Real.rpow_add (inv_pos.mpr hε_pos)]
  rw [hsplit_rpow, ← mul_assoc, mul_right_comm c₀] at hmul_eta
  have hsη_pos : 0 < ((ε : ℝ)⁻¹) ^ ((s : ℝ) + η) := Real.rpow_pos_of_pos (inv_pos.mpr hε_pos) _
  have hη_upper : c₀ * ((ε : ℝ)⁻¹) ^ η ≤ K_rhs := le_of_mul_le_mul_right hmul_eta hsη_pos
  have hη_lower : K_rhs + c₀ ≤ c₀ * ((ε : ℝ)⁻¹) ^ η := by
    have hr := Real.rpow_le_rpow (by positivity) hB_le_inv hη_pos.le
    dsimp [B_thr] at hr
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one,
      div_le_iff₀ hc₀_pos, mul_comm] at hr
    exact hr
  linarith

end FourSeventhsLowerBound

end Papers.arxiv_1912_01523

end
