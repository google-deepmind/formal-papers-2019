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

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_1904_10031.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Free Abelian Rank and Hochman's Tempelman Følner Sequence Theorem

Formalization of the free abelian rank $r(G) \in \mathbb{N}_\infty$ and Hochman's sufficient
condition for the existence of a Tempelman Følner sequence on countable abelian groups of finite
free rank, as cited in Boretsky and Zomback, *A tiling property for actions of amenable groups
along Tempelman Følner sequences* (`arXiv:1904.10031v4`), proved under standard Lean axioms.

## Main declarations

- **Free abelian rank**:
  - `Papers.arxiv_1904_10031.freeAbelianRank`:
    $r(G) := \sup \{n \in \mathbb{N} \mid G \text{ contains a subgroup isomorphic to }
    \mathbb{Z}^n\} \in \mathbb{N}_\infty$.
  - `Papers.arxiv_1904_10031.freeAbelianRank_def`,
    `Papers.arxiv_1904_10031.le_freeAbelianRank_of_injective`,
    `Papers.arxiv_1904_10031.freeAbelianRank_le_of_injective`,
    `Papers.arxiv_1904_10031.freeAbelianRank_congr`:
    definitional unfolding, lower bounds, monotonicity under injective homomorphisms, and
    invariance under group isomorphisms.
  - `Papers.arxiv_1904_10031.freeAbelianRank_eq_zero_of_finite` and
    `Papers.arxiv_1904_10031.freeAbelianRank_prod_of_finite_right`:
    $r(G) = 0$ for finite groups and $r(G \times H) = r(G)$ for finite $H$.
  - `Papers.arxiv_1904_10031.freeAbelianRank_multiplicative_fin_int`,
    `Papers.arxiv_1904_10031.freeAbelianRank_multiplicative_int`, and
    `Papers.arxiv_1904_10031.freeAbelianRank_multiplicative_nat_int`:
    $r(\mathbb{Z}^d) = d$, $r(\mathbb{Z}) = 1$, and $r(\mathbb{Z}^{\mathbb{N}}) = \infty$.
- **Automatic amenability and Hochman's theorem (2007)**:
  - `Papers.arxiv_1904_10031.isDiscreteAmenable_of_commGroup`: every countable commutative group
    satisfies `IsDiscreteAmenable`.
  - `Papers.arxiv_1904_10031.exists_isIncreasingTempelmanFolnerSeq_of_freeAbelianRank_lt_top`:
    every countable commutative group $G$ with $r(G) < \infty$ admits an increasing Tempelman
    Følner sequence (with Tempelman bound $3^d$, where $d \le r(G)$ is the maximal rank of an
    embedded $\mathbb{Z}^d$).
  - `Papers.arxiv_1904_10031.exists_isTempelmanFolnerSeq_of_freeAbelianRank_lt_top` and
    `Papers.arxiv_1904_10031.exists_isIncreasingTempelmanFolnerSeq_prod_finite`:
    direct corollary matching the source conclusion and explicit $\mathbb{Z}^d \times H$ benchmark
    with finite torsion $H$.

## Source correspondence

- `main.tex`, Section 2 (Theorem 3, lines 252–256, citing M. Hochman, *Averaging sequences and
  abelian rank in amenable groups*, Israel J. Math. 158 (2007), 119–128, Theorem 3.4).

## Formalization notes

None. The source statement qualifies the countable abelian group $G$ as amenable; because every
countable commutative group is automatically amenable (`isDiscreteAmenable_of_commGroup`), no
separate amenability hypothesis is needed in Lean.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Set
open scoped Pointwise symmDiff Topology

namespace Papers.arxiv_1904_10031

/-! ### 1. Integer cubes and free abelian rank -/

/-- Discrete $\ell^\infty$-cube $[-N, N]^d \subseteq \mathbb{Z}^d$ viewed inside
`Multiplicative (Fin d → ℤ)`. -/
private def intCube (d N : ℕ) : Finset (Multiplicative (Fin d → ℤ)) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).map
    Multiplicative.ofAdd.toEmbedding

/-- Coordinate $\ell^\infty$-norm $\max_{i < d} |w_i|$ on `Multiplicative (Fin d → ℤ)`. -/
private def infNorm {d : ℕ} (w : Multiplicative (Fin d → ℤ)) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (w.toAdd i).natAbs

private theorem mem_intCube_iff {d N : ℕ} {w : Multiplicative (Fin d → ℤ)} :
    w ∈ intCube d N ↔ ∀ i : Fin d, -(N : ℤ) ≤ w.toAdd i ∧ w.toAdd i ≤ (N : ℤ) := by
  simp only [intCube, Finset.mem_map, Equiv.toEmbedding_apply, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    exact hv i
  · intro hw
    exact ⟨w.toAdd, hw, rfl⟩

private theorem mem_intCube_iff_infNorm_le {d N : ℕ} {w : Multiplicative (Fin d → ℤ)} :
    w ∈ intCube d N ↔ infNorm w ≤ N := by
  rw [mem_intCube_iff, infNorm, Finset.sup_le_iff]
  exact forall_congr' fun i ↦
    ⟨fun _ _ ↦ by omega, fun h ↦ by have := h (Finset.mem_univ i); omega⟩

private theorem card_intCube (d N : ℕ) : (intCube d N).card = (2 * N + 1) ^ d := by
  rw [intCube, Finset.card_map, Fintype.card_piFinset_const]
  congr 1
  rw [Int.card_Icc]
  omega

private theorem infNorm_inv {d : ℕ} (w : Multiplicative (Fin d → ℤ)) :
    infNorm w⁻¹ = infNorm w := by
  simp [infNorm]

private theorem infNorm_mul_le {d : ℕ} (w₁ w₂ : Multiplicative (Fin d → ℤ)) :
    infNorm (w₁ * w₂) ≤ infNorm w₁ + infNorm w₂ := by
  rw [infNorm, Finset.sup_le_iff]
  intro i _
  have h1 : (w₁.toAdd i).natAbs ≤ infNorm w₁ :=
    Finset.le_sup (f := fun j : Fin d ↦ (w₁.toAdd j).natAbs) (Finset.mem_univ i)
  have h2 : (w₂.toAdd i).natAbs ≤ infNorm w₂ :=
    Finset.le_sup (f := fun j : Fin d ↦ (w₂.toAdd j).natAbs) (Finset.mem_univ i)
  calc
    ((w₁ * w₂).toAdd i).natAbs = (w₁.toAdd i + w₂.toAdd i).natAbs := rfl
    _ ≤ (w₁.toAdd i).natAbs + (w₂.toAdd i).natAbs := Int.natAbs_add_le _ _
    _ ≤ infNorm w₁ + infNorm w₂ := Nat.add_le_add h1 h2

private theorem infNorm_mul₃_le {d : ℕ} (u v w : Multiplicative (Fin d → ℤ)) :
    infNorm (u * v * w) ≤ infNorm u + infNorm v + infNorm w :=
  (infNorm_mul_le (u * v) w).trans (Nat.add_le_add_right (infNorm_mul_le u v) _)

/-- The **free abelian rank**
$r(G) := \sup \{n \in \mathbb{N} \mid G \text{ contains a subgroup isomorphic to } \mathbb{Z}^n\}
\in \mathbb{N}_\infty$ of a group $G$. -/
def freeAbelianRank (G : Type*) [Group G] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ φ : Multiplicative (Fin n → ℤ) →* G, Function.Injective φ), (n : ℕ∞)

/-- Definitional equation for `freeAbelianRank`. -/
theorem freeAbelianRank_def (G : Type*) [Group G] :
    freeAbelianRank G =
      ⨆ (n : ℕ) (_ : ∃ φ : Multiplicative (Fin n → ℤ) →* G, Function.Injective φ), (n : ℕ∞) :=
  rfl

/-- Any injective homomorphism $\mathbb{Z}^n \hookrightarrow G$ witnesses $n \le r(G)$. -/
theorem le_freeAbelianRank_of_injective {G : Type*} [Group G] {n : ℕ}
    (φ : Multiplicative (Fin n → ℤ) →* G) (hφ : Function.Injective φ) :
    (n : ℕ∞) ≤ freeAbelianRank G :=
  le_iSup₂_of_le n ⟨φ, hφ⟩ le_rfl

/-- Monotonicity of `freeAbelianRank` under injective group homomorphisms. -/
theorem freeAbelianRank_le_of_injective {G H : Type*} [Group G] [Group H]
    (ψ : G →* H) (hψ : Function.Injective ψ) :
    freeAbelianRank G ≤ freeAbelianRank H :=
  iSup₂_le fun _ ⟨φ, hφ⟩ ↦ le_freeAbelianRank_of_injective (ψ.comp φ) (hψ.comp hφ)

/-- Invariance of `freeAbelianRank` under group isomorphism. -/
theorem freeAbelianRank_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    freeAbelianRank G = freeAbelianRank H :=
  le_antisymm (freeAbelianRank_le_of_injective e.toMonoidHom e.injective)
    (freeAbelianRank_le_of_injective e.symm.toMonoidHom e.symm.injective)

/-- Every finite group has free abelian rank `0`. -/
@[simp, grind =]
theorem freeAbelianRank_eq_zero_of_finite (G : Type*) [Group G] [Finite G] :
    freeAbelianRank G = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun n ⟨φ, hφ⟩ ↦ ?_)
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let embedInt : ℤ → G := fun z ↦ φ (Multiplicative.ofAdd fun _ ↦ z)
    have hinj : Function.Injective embedInt := fun z₁ z₂ heq ↦ by
      have h := congr_arg (fun w ↦ w.toAdd ⟨0, hpos⟩) (hφ heq)
      exact h
    exact absurd hinj (not_injective_infinite_finite embedInt)

private theorem rank_le_of_injective_multiplicative_fin_int {m d : ℕ}
    (φ : Multiplicative (Fin m → ℤ) →* Multiplicative (Fin d → ℤ))
    (hφ : Function.Injective φ) : m ≤ d := by
  let ψ : (Fin m → ℤ) →+ (Fin d → ℤ) :=
    AddMonoidHom.mk' (fun v ↦ (φ (Multiplicative.ofAdd v)).toAdd) fun u v ↦ by
      change (φ (Multiplicative.ofAdd u * Multiplicative.ofAdd v)).toAdd = _
      rw [map_mul]
      rfl
  let K : ℕ := ∑ j : Fin m, ∑ i : Fin d, (ψ (Pi.single j 1) i).natAbs
  have hsub : ∀ N : ℕ, (intCube m N).map ⟨φ, hφ⟩ ⊆ intCube d (K * N) := fun N y hy ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    rw [mem_intCube_iff] at hw
    rw [mem_intCube_iff_infNorm_le, infNorm, Finset.sup_le_iff]
    intro i _
    have hv : w.toAdd = ∑ j : Fin m, w.toAdd j • Pi.single j (1 : ℤ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hψw : (φ w).toAdd i = ∑ j : Fin m, w.toAdd j * ψ (Pi.single j 1) i := by
      have h1 : (φ w).toAdd = ψ w.toAdd := rfl
      conv_lhs => rw [h1, hv, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    have hle_sum : ((φ w).toAdd i).natAbs ≤
        ∑ j : Fin m, (w.toAdd j).natAbs * (ψ (Pi.single j 1) i).natAbs := by
      rw [hψw]
      refine (Int.natAbs_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Int.natAbs_mul]
    calc
      ((φ w).toAdd i).natAbs
          ≤ ∑ j : Fin m, (w.toAdd j).natAbs * (ψ (Pi.single j 1) i).natAbs := hle_sum
      _ ≤ ∑ j : Fin m, N * (ψ (Pi.single j 1) i).natAbs :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (by have := hw j; omega)
      _ = N * ∑ j : Fin m, (ψ (Pi.single j 1) i).natAbs := (Finset.mul_sum _ _ _).symm
      _ ≤ N * K := Nat.mul_le_mul_left N
        (Finset.sum_le_sum fun j _ ↦
          Finset.le_sup_of_le (Finset.mem_univ i) (le_rfl : (ψ (Pi.single j 1) i).natAbs ≤ _)
            |>.trans (Finset.sup_le fun k _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ k)))
      _ = K * N := Nat.mul_comm N K
  have hcard : ∀ N : ℕ, (2 * N + 1) ^ m ≤ (K + 1) ^ d * (2 * N + 1) ^ d := fun N ↦ by
    have h1 := Finset.card_le_card (hsub N)
    rw [Finset.card_map, card_intCube, card_intCube] at h1
    have h2 : 2 * (K * N) + 1 ≤ (K + 1) * (2 * N + 1) := by nlinarith
    exact h1.trans ((Nat.pow_le_pow_left h2 d).trans_eq (Nat.mul_pow (K + 1) (2 * N + 1) d))
  by_contra! hlt
  let N : ℕ := (K + 1) ^ d
  have hpow : (2 * N + 1) * (2 * N + 1) ^ d ≤ (2 * N + 1) ^ m := by
    calc
      (2 * N + 1) * (2 * N + 1) ^ d = (2 * N + 1) ^ (d + 1) := (pow_succ' _ d).symm
      _ ≤ (2 * N + 1) ^ m := Nat.pow_le_pow_right (by omega) hlt
  have hle : (2 * N + 1) * (2 * N + 1) ^ d ≤ N * (2 * N + 1) ^ d := hpow.trans (hcard N)
  have hN : 2 * N + 1 ≤ N := Nat.le_of_mul_le_mul_right hle (by positivity)
  omega

/-- Exact free abelian rank of $\mathbb{Z}^d$: `freeAbelianRank (Multiplicative (Fin d → ℤ)) = d`.
-/
@[simp]
theorem freeAbelianRank_multiplicative_fin_int (d : ℕ) :
    freeAbelianRank (Multiplicative (Fin d → ℤ)) = d := by
  refine le_antisymm ?_ (le_freeAbelianRank_of_injective (MonoidHom.id _) Function.injective_id)
  exact iSup₂_le fun m ⟨φ, hφ⟩ ↦ Nat.cast_le.mpr (rank_le_of_injective_multiplicative_fin_int φ hφ)

/-- Exact free abelian rank of $\mathbb{Z}$: `freeAbelianRank (Multiplicative ℤ) = 1`. -/
@[simp, grind =]
theorem freeAbelianRank_multiplicative_int :
    freeAbelianRank (Multiplicative ℤ) = 1 := by
  let e : Multiplicative (Fin 1 → ℤ) ≃* Multiplicative ℤ :=
    { toFun := fun w ↦ Multiplicative.ofAdd (w.toAdd 0)
      invFun := fun z ↦ Multiplicative.ofAdd (fun _ ↦ z.toAdd)
      left_inv := fun w ↦ by
        ext i
        rw [Fin.eq_zero i]
        rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  simpa using (freeAbelianRank_congr e).symm.trans (freeAbelianRank_multiplicative_fin_int 1)

/-- Taking a direct product with a finite group leaves `freeAbelianRank` unchanged:
$r(G \times H) = r(G)$ whenever $H$ is finite. -/
theorem freeAbelianRank_prod_of_finite_right (G H : Type*) [Group G] [Group H] [Finite H] :
    freeAbelianRank (G × H) = freeAbelianRank G := by
  classical
  refine le_antisymm (iSup₂_le fun n ⟨φ, hφ⟩ ↦ ?_)
    (freeAbelianRank_le_of_injective (MonoidHom.inl G H) fun _ _ h ↦ (Prod.mk.inj h).1)
  have htorsH : ∀ h : H, ∃ k : ℕ, 0 < k ∧ h ^ k = 1 := fun h ↦ by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ h ^ m)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, mul_left_cancel (a := h ^ a) ?_⟩
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, mul_left_cancel (a := h ^ b) ?_⟩
      rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, heq.symm]
  let _ : Fintype H := Fintype.ofFinite H
  let ord : H → ℕ := fun h ↦ Classical.choose (htorsH h)
  have hord_pos : ∀ h : H, 0 < ord h := fun h ↦ (Classical.choose_spec (htorsH h)).1
  have hord_pow : ∀ h : H, h ^ ord h = 1 := fun h ↦ (Classical.choose_spec (htorsH h)).2
  let K : ℕ := ∏ h : H, ord h
  have hK_pos : 0 < K := Finset.prod_pos fun h _ ↦ hord_pos h
  have hpow_K : ∀ h : H, h ^ K = 1 := fun h ↦ by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem ord (Finset.mem_univ h)
    change h ^ (∏ i : H, ord i) = 1
    rw [hc, pow_mul, hord_pow h, one_pow]
  let scaleK : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin n → ℤ) :=
    { toFun := fun w ↦ w ^ K
      map_one' := one_pow K
      map_mul' := fun x y ↦ mul_pow x y K }
  let ψ : Multiplicative (Fin n → ℤ) →* G := ((MonoidHom.fst G H).comp φ).comp scaleK
  refine le_freeAbelianRank_of_injective ψ ((injective_iff_map_eq_one ψ).mpr fun w hw ↦ ?_)
  have hφ_one : φ (w ^ K) = 1 := by
    refine Prod.ext hw ?_
    change ((MonoidHom.snd G H).comp φ) (w ^ K) = 1
    rw [map_pow]
    exact hpow_K _
  have hwK : w ^ K = 1 := hφ (hφ_one.trans φ.map_one.symm)
  ext i
  have hi : K • w.toAdd i = 0 := congr_arg (fun u : Multiplicative (Fin n → ℤ) ↦ u.toAdd i) hwK
  rw [nsmul_eq_mul] at hi
  rcases mul_eq_zero.mp hi with hK0 | hwi
  · exact absurd (Nat.cast_eq_zero.mp hK0) hK_pos.ne'
  · exact hwi

/-- Infinite-rank benchmark: `freeAbelianRank (Multiplicative (ℕ → ℤ)) = ⊤`. -/
@[simp, grind =]
theorem freeAbelianRank_multiplicative_nat_int :
    freeAbelianRank (Multiplicative (ℕ → ℤ)) = ⊤ := by
  by_contra hne
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
  let n : ℕ := r + 1
  let φ : Multiplicative (Fin n → ℤ) →* Multiplicative (ℕ → ℤ) :=
    { toFun := fun w ↦ Multiplicative.ofAdd fun k ↦ if hk : k < n then w.toAdd ⟨k, hk⟩ else 0
      map_one' := by
        ext k
        simp
      map_mul' := fun x y ↦ by
        ext k
        change (if hk : k < n then (x.toAdd + y.toAdd) ⟨k, hk⟩ else 0) =
          (if hk : k < n then x.toAdd ⟨k, hk⟩ else 0) +
            (if hk : k < n then y.toAdd ⟨k, hk⟩ else 0)
        split_ifs <;> simp }
  have hφ : Function.Injective φ := fun x y hxy ↦ by
    ext ⟨k, hk⟩
    have h := congr_arg (fun u : Multiplicative (ℕ → ℤ) ↦ u.toAdd k) hxy
    simpa [φ, hk] using h
  have hle : (n : ℕ∞) ≤ (r : ℕ∞) := (le_freeAbelianRank_of_injective φ hφ).trans_eq hr.symm
  have hnat : r + 1 ≤ r := Nat.cast_le.mp hle
  omega

/-! ### 2. Automatic amenability and Hochman's theorem -/

/-- Every countable commutative group is amenable in the discrete Følner-sequence sense
`IsDiscreteAmenable`. -/
theorem isDiscreteAmenable_of_commGroup (G : Type*) [CommGroup G] [Countable G] :
    IsDiscreteAmenable G := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  exact isDiscreteAmenable_iff_amenable.mpr inferInstance

private theorem exists_pow_mem_range_of_maximal {G : Type*} [CommGroup G] {d : ℕ}
    (ι : Multiplicative (Fin d → ℤ) →* G) (hι : Function.Injective ι)
    (hmax : ¬ ∃ φ : Multiplicative (Fin (d + 1) → ℤ) →* G, Function.Injective φ) (g : G) :
    ∃ k : ℕ, 0 < k ∧ g ^ k ∈ ι.range := by
  by_contra! hg
  let proj : Multiplicative (Fin (d + 1) → ℤ) →* Multiplicative (Fin d → ℤ) :=
    { toFun := fun w ↦ Multiplicative.ofAdd fun i ↦ w.toAdd i.castSucc
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φ : Multiplicative (Fin (d + 1) → ℤ) →* G :=
    { toFun := fun w ↦ ι (proj w) * g ^ (w.toAdd (Fin.last d))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change ι (proj (x * y)) * g ^ (x.toAdd (Fin.last d) + y.toAdd (Fin.last d)) = _
        rw [map_mul, map_mul, zpow_add, mul_mul_mul_comm] }
  refine hmax ⟨φ, (injective_iff_map_eq_one φ).mpr fun w hw ↦ ?_⟩
  let z : ℤ := w.toAdd (Fin.last d)
  have hmul : ι (proj w) * g ^ z = 1 := hw
  have hz : z = 0 := by
    by_cases hpos : 0 < z
    · let k : ℕ := z.natAbs
      have hk : 0 < k := Int.natAbs_pos.mpr hpos.ne'
      have hzk : (k : ℤ) = z := Int.natAbs_of_nonneg hpos.le
      have hpow : g ^ k = ι (proj w)⁻¹ := by
        rw [← zpow_natCast, hzk, map_inv]
        exact eq_inv_of_mul_eq_one_right hmul
      exact absurd ⟨(proj w)⁻¹, hpow.symm⟩ (hg k hk)
    · by_cases hneg : z < 0
      · let k : ℕ := z.natAbs
        have hk : 0 < k := Int.natAbs_pos.mpr hneg.ne
        have hzk : -(k : ℤ) = z := by
          have h := Int.ofNat_natAbs_of_nonpos hneg.le
          omega
        have hpow : g ^ k = ι (proj w) := by
          have h1 : ι (proj w) * (g ^ (k : ℤ))⁻¹ = 1 := by
            rwa [← zpow_neg, hzk]
          rw [← zpow_natCast]
          exact (mul_inv_eq_one.mp h1).symm
        exact absurd ⟨proj w, hpow.symm⟩ (hg k hk)
      · omega
  have hproj_one : proj w = 1 := by
    have h1 : ι (proj w) = 1 := by
      change z = 0 at hz
      simpa [z, hz] using hmul
    exact hι (h1.trans ι.map_one.symm)
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact hz
  · exact congr_arg (fun u ↦ u.toAdd i) hproj_one

private theorem finite_closure_of_forall_exists_pow_eq_one {Q : Type*} [CommGroup Q]
    (htors : ∀ q : Q, ∃ k : ℕ, 0 < k ∧ q ^ k = 1) (A : Finset Q) :
    (Subgroup.closure (A : Set Q) : Set Q).Finite := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Subgroup.closure_empty]
    exact Set.finite_singleton 1
  | insert q B _ ih =>
    obtain ⟨k, hk, hqk⟩ := htors q
    let H : Subgroup Q := Subgroup.closure (B : Set Q)
    have hpow_mod : ∀ n : ℕ, q ^ n = q ^ (n % k) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n k]
      rw [pow_add, pow_mul, hqk, one_pow, one_mul]
    let K : Subgroup Q :=
      { carrier := {x : Q | ∃ h ∈ H, ∃ r : Fin k, x = h * q ^ (r : ℕ)}
        one_mem' := ⟨1, H.one_mem, ⟨0, hk⟩, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, r₁, rfl⟩ ⟨h₂, hh₂, r₂, rfl⟩
          refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, ⟨(r₁ + r₂) % k, Nat.mod_lt _ hk⟩, ?_⟩
          rw [mul_mul_mul_comm, ← pow_add, hpow_mod]
        inv_mem' := by
          rintro _ ⟨h, hh, r, rfl⟩
          let s : ℕ := (k - (r : ℕ)) % k
          have hrs : q ^ (r : ℕ) * q ^ s = 1 := by
            rw [← pow_add, hpow_mod]
            by_cases hr0 : (r : ℕ) = 0
            · simp [s, hr0]
            · have hs : s = k - (r : ℕ) := Nat.mod_eq_of_lt (by omega)
              have hsum : (r : ℕ) + s = k := by omega
              simp [hsum]
          refine ⟨h⁻¹, H.inv_mem hh, ⟨s, Nat.mod_lt _ hk⟩, ?_⟩
          rw [mul_inv_rev, mul_comm, eq_inv_of_mul_eq_one_right hrs] }
    have hle : Subgroup.closure (insert q (B : Set Q) : Set Q) ≤ K := by
      rw [Subgroup.closure_le]
      rintro x (rfl | hxB)
      · refine ⟨1, H.one_mem, ⟨1 % k, Nat.mod_lt _ hk⟩, ?_⟩
        rw [one_mul, ← hpow_mod 1, pow_one]
      · exact ⟨x, Subgroup.subset_closure hxB, ⟨0, hk⟩, by simp⟩
    have hK_eq : (K : Set Q) =
        (fun p : Q × Fin k ↦ p.1 * q ^ (p.2 : ℕ)) '' ((H : Set Q) ×ˢ Set.univ) := by
      ext x
      simp [K, eq_comm]
    have hsub_K : (Subgroup.closure (insert q (B : Set Q) : Set Q) : Set Q) ⊆ (K : Set Q) := hle
    rw [Finset.coe_insert]
    exact ((ih.prod Set.finite_univ).image _).subset (hK_eq ▸ hsub_K)

private theorem pow_sub_pow_le :
    ∀ (d a b : ℕ), b ≤ a → a ^ (d + 1) - b ^ (d + 1) ≤ (d + 1) * (a - b) * a ^ d
  | 0, a, b, _ => by simp
  | d + 1, a, b, hab => by
    have ih := pow_sub_pow_le d a b hab
    have hpow_le : b ^ (d + 1) ≤ a ^ (d + 1) := Nat.pow_le_pow_left hab (d + 1)
    have hsplit : a ^ (d + 2) - b ^ (d + 2) ≤
        (a - b) * a ^ (d + 1) + b * (a ^ (d + 1) - b ^ (d + 1)) := by
      rw [pow_succ' a (d + 1), pow_succ' b (d + 1)]
      have h1 : b * b ^ (d + 1) ≤ b * a ^ (d + 1) := Nat.mul_le_mul_left b hpow_le
      have h2 : b * a ^ (d + 1) ≤ a * a ^ (d + 1) := Nat.mul_le_mul_right _ hab
      zify [hab, hpow_le, h1.trans h2]
      ring_nf
      exact le_rfl
    have hmul_ih : b * (a ^ (d + 1) - b ^ (d + 1)) ≤ (d + 1) * (a - b) * a ^ (d + 1) := by
      calc
        b * (a ^ (d + 1) - b ^ (d + 1))
            ≤ a * ((d + 1) * (a - b) * a ^ d) := Nat.mul_le_mul hab ih
        _ = (d + 1) * (a - b) * a ^ (d + 1) := by rw [pow_succ' a d]; ring
    calc
      a ^ (d + 2) - b ^ (d + 2)
          ≤ (a - b) * a ^ (d + 1) + b * (a ^ (d + 1) - b ^ (d + 1)) := hsplit
      _ ≤ (a - b) * a ^ (d + 1) + (d + 1) * (a - b) * a ^ (d + 1) :=
        Nat.add_le_add_left hmul_ih _
      _ = (d + 2) * (a - b) * a ^ (d + 1) := by ring

private theorem pow_sub_pow_mul_le (d a b : ℕ) (hab : b ≤ a) :
    (a ^ d - b ^ d) * a ≤ d * (a - b) * a ^ d := by
  cases d with
  | zero => simp
  | succ k =>
    calc
      (a ^ (k + 1) - b ^ (k + 1)) * a
          ≤ ((k + 1) * (a - b) * a ^ k) * a := Nat.mul_le_mul_right a (pow_sub_pow_le k a b hab)
      _ = (k + 1) * (a - b) * a ^ (k + 1) := by rw [pow_succ a k]; ring

private theorem card_symmDiff_eq_two_mul_sub_inter {α : Type*} [DecidableEq α] {A B : Finset α}
    (hcard : A.card = B.card) :
    (A ∆ B).card = 2 * (B.card - (A ∩ B).card) := by
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hunion : A ∆ B = (A \ B) ∪ (B \ A) := symmDiff_def A B
  have hAB : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have hBA : (B \ A).card + (A ∩ B).card = B.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter B A
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

private theorem tendsto_finset_sum_nhds_zero {α : Type*} (A : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ A, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ A, f a n) atTop (𝓝 0) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a B)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem isFolnerSeq_of_smul_symmDiff {Γ : Type*} [Group Γ] [DecidableEq Γ]
    {F : ℕ → Finset Γ} (hne : ∀ n, (F n).Nonempty) (hU : (⋃ n, (F n : Set Γ)) = Set.univ)
    (hlim : ∀ g : Γ,
      Tendsto (fun n ↦ (((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0)) :
    IsFolnerSeq F := by
  refine (isFolnerSeq_def F).mpr ⟨hne, hU, fun R ↦ squeeze_zero (fun _ ↦ by positivity)
    (fun n ↦ ?_) (tendsto_finset_sum_nhds_zero R _ fun r _ ↦
      tendsto_finset_sum_nhds_zero R _ fun q _ ↦ hlim (r * q⁻¹))⟩
  calc
    ((setBoundary R (F n : Set Γ)).ncard : ℝ) / ((F n).card : ℝ)
        ≤ ((∑ r ∈ R, ∑ q ∈ R, (((r * q⁻¹) • F n) ∆ F n).card : ℕ) : ℝ) / ((F n).card : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ncard_setBoundary_le_sum_card_smul_symmDiff R (F n))) (Nat.cast_nonneg _)
    _ = ∑ r ∈ R, ∑ q ∈ R, ((((r * q⁻¹) • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ) := by
      simp [Nat.cast_sum, Finset.sum_div]

private theorem exists_maximal_freeAbelian_embedding {G : Type*} [CommGroup G]
    (hr : freeAbelianRank G < ⊤) :
    ∃ (d : ℕ) (ι : Multiplicative (Fin d → ℤ) →* G),
      Function.Injective ι ∧ ∀ g : G, ∃ k : ℕ, 0 < k ∧ g ^ k ∈ ι.range := by
  classical
  obtain ⟨r, hr_eq⟩ := WithTop.ne_top_iff_exists.mp hr.ne
  let hasRank (n : ℕ) : Prop := ∃ φ : Multiplicative (Fin n → ℤ) →* G, Function.Injective φ
  have hRank_zero : hasRank 0 :=
    ⟨1, fun x y _ ↦ by
      ext i
      exact Fin.elim0 i⟩
  have hRank_le : ∀ n : ℕ, hasRank n → n ≤ r := fun n ⟨φ, hφ⟩ ↦ by
    have hle : (n : ℕ∞) ≤ (r : ℕ∞) := (le_freeAbelianRank_of_injective φ hφ).trans_eq hr_eq.symm
    exact Nat.cast_le.mp hle
  let validRanks : Finset ℕ := (Finset.range (r + 1)).filter hasRank
  have hvalid_ne : validRanks.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), hRank_zero⟩⟩
  let d : ℕ := validRanks.max' hvalid_ne
  have hd_mem : d ∈ validRanks := Finset.max'_mem validRanks hvalid_ne
  obtain ⟨ι, hι⟩ := (Finset.mem_filter.mp hd_mem).2
  have hmax : ¬ hasRank (d + 1) := fun hd1 ↦ by
    have hmem : d + 1 ∈ validRanks :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hRank_le _ hd1)), hd1⟩
    have hle : d + 1 ≤ d := Finset.le_max' validRanks (d + 1) hmem
    omega
  exact ⟨d, ι, hι, exists_pow_mem_range_of_maximal ι hι hmax⟩

private theorem exists_coset_coord_decomp {G : Type*} [CommGroup G] {d : ℕ}
    (ι : Multiplicative (Fin d → ℤ) →* G) (hι : Function.Injective ι) :
    ∃ (sec : G ⧸ ι.range → G) (coord : G → Multiplicative (Fin d → ℤ))
      (decomp : (G ⧸ ι.range) × Multiplicative (Fin d → ℤ) ≃ G),
      (∀ x : G, decomp.symm x = (QuotientGroup.mk' ι.range x, coord x)) ∧
      (∀ g x : G,
        coord (g * x) =
          coord (sec (QuotientGroup.mk' ι.range g) * sec (QuotientGroup.mk' ι.range x)) *
            coord g * coord x) ∧
      (∀ x y : G,
        coord (x⁻¹ * y) =
          coord ((sec (QuotientGroup.mk' ι.range x))⁻¹ * sec (QuotientGroup.mk' ι.range y)) *
            (coord x)⁻¹ * coord y) := by
  classical
  let L : Subgroup G := ι.range
  let π : G →* G ⧸ L := QuotientGroup.mk' L
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective L
  have hπ_ι : ∀ w : Multiplicative (Fin d → ℤ), π (ι w) = 1 := fun w ↦
    (QuotientGroup.eq_one_iff (ι w)).mpr ⟨w, rfl⟩
  let sec : G ⧸ L → G := fun q ↦ if q = 1 then 1 else Classical.choose (hπ_surj q)
  have hπ_sec : ∀ q : G ⧸ L, π (sec q) = q := fun q ↦ by
    dsimp only [sec]
    split_ifs with hq
    · simp [hq]
    · exact Classical.choose_spec (hπ_surj q)
  have hmem_L : ∀ g : G, (sec (π g))⁻¹ * g ∈ L := fun g ↦ by
    refine (QuotientGroup.eq_one_iff ((sec (π g))⁻¹ * g)).mp ?_
    change π ((sec (π g))⁻¹ * g) = 1
    rw [map_mul, map_inv, hπ_sec, inv_mul_cancel]
  let coord : G → Multiplicative (Fin d → ℤ) := fun g ↦ Classical.choose (hmem_L g)
  have hι_coord : ∀ g : G, ι (coord g) = (sec (π g))⁻¹ * g :=
    fun g ↦ Classical.choose_spec (hmem_L g)
  have hsec_coord : ∀ g : G, sec (π g) * ι (coord g) = g := fun g ↦ by
    rw [hι_coord, mul_inv_cancel_left]
  let decomp : (G ⧸ L) × Multiplicative (Fin d → ℤ) ≃ G :=
    { toFun := fun p ↦ sec p.1 * ι p.2
      invFun := fun g ↦ (π g, coord g)
      left_inv := fun ⟨q, w⟩ ↦ by
        have hπ_eq : π (sec q * ι w) = q := by
          rw [map_mul, hπ_sec, hπ_ι, mul_one]
        refine Prod.ext hπ_eq (hι ?_)
        rw [hι_coord, hπ_eq, inv_mul_cancel_left]
      right_inv := hsec_coord }
  have hcoord_mul : ∀ g x : G,
      coord (g * x) = coord (sec (π g) * sec (π x)) * coord g * coord x := fun g x ↦ by
    let t : G := sec (π g) * sec (π x)
    have hπt : π (g * x) = π t := by simp [t, map_mul, hπ_sec]
    have h1 : sec (π (g * x)) * ι (coord t * coord g * coord x) =
        sec (π (g * x)) * ι (coord (g * x)) := by
      calc
        sec (π (g * x)) * ι (coord t * coord g * coord x)
            = (sec (π t) * ι (coord t)) * (ι (coord g) * ι (coord x)) := by
          rw [hπt, ι.map_mul, ι.map_mul]
          simp only [mul_assoc]
        _ = (sec (π g) * sec (π x)) * (ι (coord g) * ι (coord x)) := by
          rw [hsec_coord t]
        _ = (sec (π g) * ι (coord g)) * (sec (π x) * ι (coord x)) :=
          mul_mul_mul_comm _ _ _ _
        _ = g * x := by rw [hsec_coord g, hsec_coord x]
        _ = sec (π (g * x)) * ι (coord (g * x)) := (hsec_coord (g * x)).symm
    exact hι (mul_left_cancel h1.symm)
  have hcoord_inv_mul : ∀ x y : G,
      coord (x⁻¹ * y) = coord ((sec (π x))⁻¹ * sec (π y)) * (coord x)⁻¹ * coord y := fun x y ↦ by
    let s : G := (sec (π x))⁻¹ * sec (π y)
    have hπs : π (x⁻¹ * y) = π s := by simp [s, map_mul, map_inv, hπ_sec]
    have h1 : sec (π (x⁻¹ * y)) * ι (coord s * (coord x)⁻¹ * coord y) =
        sec (π (x⁻¹ * y)) * ι (coord (x⁻¹ * y)) := by
      calc
        sec (π (x⁻¹ * y)) * ι (coord s * (coord x)⁻¹ * coord y)
            = (sec (π s) * ι (coord s)) * ((ι (coord x))⁻¹ * ι (coord y)) := by
          rw [hπs, ι.map_mul, ι.map_mul, ι.map_inv]
          simp only [mul_assoc]
        _ = ((sec (π x))⁻¹ * sec (π y)) * ((ι (coord x))⁻¹ * ι (coord y)) := by
          rw [hsec_coord s]
        _ = ((sec (π x))⁻¹ * (ι (coord x))⁻¹) * (sec (π y) * ι (coord y)) :=
          mul_mul_mul_comm _ _ _ _
        _ = (sec (π x) * ι (coord x))⁻¹ * (sec (π y) * ι (coord y)) := by
          rw [← mul_inv_rev, mul_comm (ι (coord x)) (sec (π x))]
        _ = x⁻¹ * y := by rw [hsec_coord x, hsec_coord y]
        _ = sec (π (x⁻¹ * y)) * ι (coord (x⁻¹ * y)) := (hsec_coord (x⁻¹ * y)).symm
    exact hι (mul_left_cancel h1.symm)
  exact ⟨sec, coord, decomp, fun _ ↦ rfl, hcoord_mul, hcoord_inv_mul⟩

private theorem exists_exhausting_finite_subgroups {Q : Type*} [CommGroup Q]
    (htors : ∀ q : Q, ∃ k : ℕ, 0 < k ∧ q ^ k = 1) (f : ℕ → Q) :
    ∃ QFin : ℕ → Finset Q,
      Monotone QFin ∧
      (∀ m : ℕ, (1 : Q) ∈ QFin m) ∧
      (∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m → q₁ * q₂ ∈ QFin m) ∧
      (∀ (m : ℕ) {q : Q}, q ∈ QFin m → q⁻¹ ∈ QFin m) ∧
      (∀ m j : ℕ, j ≤ m → f j ∈ QFin m) := by
  classical
  let QSub (m : ℕ) : Subgroup Q :=
    Subgroup.closure (((Finset.range (m + 1)).image f : Finset Q) : Set Q)
  have hQSub_mono : Monotone QSub := fun m₁ m₂ hm ↦
    Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.image_subset_image
      (Finset.range_mono (Nat.add_le_add_right hm 1))))
  have hQSub_fin : ∀ m : ℕ, (QSub m : Set Q).Finite := fun m ↦
    finite_closure_of_forall_exists_pow_eq_one htors _
  let QFin (m : ℕ) : Finset Q := (hQSub_fin m).toFinset
  have hmem_QFin : ∀ (m : ℕ) (q : Q), q ∈ QFin m ↔ q ∈ QSub m :=
    fun m q ↦ Set.Finite.mem_toFinset (hQSub_fin m)
  refine ⟨QFin,
    fun m₁ m₂ hm q hq ↦ (hmem_QFin m₂ q).mpr (hQSub_mono hm ((hmem_QFin m₁ q).mp hq)),
    fun m ↦ (hmem_QFin m 1).mpr (QSub m).one_mem,
    fun m {q₁ q₂} h₁ h₂ ↦
      (hmem_QFin m _).mpr ((QSub m).mul_mem ((hmem_QFin m _).mp h₁) ((hmem_QFin m _).mp h₂)),
    fun m {q} hq ↦ (hmem_QFin m _).mpr ((QSub m).inv_mem ((hmem_QFin m _).mp hq)),
    fun m j hjm ↦ (hmem_QFin m _).mpr (Subgroup.subset_closure (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjm), rfl⟩)))⟩

private def hochmanBox {G Q : Type*} {d : ℕ}
    (decomp : Q × Multiplicative (Fin d → ℤ) ≃ G) (QFin : Finset Q) (R : ℕ) : Finset G :=
  (QFin ×ˢ intCube d R).map decomp.toEmbedding

private theorem mem_hochmanBox {G Q : Type*} {d : ℕ} {π : G → Q}
    {coord : G → Multiplicative (Fin d → ℤ)}
    {decomp : Q × Multiplicative (Fin d → ℤ) ≃ G}
    (hsymm : ∀ x : G, decomp.symm x = (π x, coord x))
    {QFin : Finset Q} {R : ℕ} {x : G} :
    x ∈ hochmanBox decomp QFin R ↔ π x ∈ QFin ∧ infNorm (coord x) ≤ R := by
  rw [hochmanBox, Finset.mem_map_equiv, hsymm x, Finset.mem_product, mem_intCube_iff_infNorm_le]

private theorem card_hochmanBox {G Q : Type*} {d : ℕ}
    (decomp : Q × Multiplicative (Fin d → ℤ) ≃ G) (QFin : Finset Q) (R : ℕ) :
    (hochmanBox decomp QFin R).card = QFin.card * (2 * R + 1) ^ d := by
  rw [hochmanBox, Finset.card_map, Finset.card_product, card_intCube]

private theorem isTempelmanBound_hochmanBox {G Q : Type*} [CommGroup G] [CommGroup Q] {d : ℕ}
    (π : G →* Q) (sec : Q → G) (coord : G → Multiplicative (Fin d → ℤ))
    (decomp : Q × Multiplicative (Fin d → ℤ) ≃ G)
    (hsymm : ∀ x : G, decomp.symm x = (π x, coord x))
    (hcoord_inv_mul : ∀ x y : G,
      coord (x⁻¹ * y) = coord ((sec (π x))⁻¹ * sec (π y)) * (coord x)⁻¹ * coord y)
    (QFin : ℕ → Finset Q) (M N : ℕ → ℕ)
    (hQFin_mono : Monotone QFin)
    (hQFin_mul : ∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m → q₁ * q₂ ∈ QFin m)
    (hQFin_inv : ∀ (m : ℕ) {q : Q}, q ∈ QFin m → q⁻¹ ∈ QFin m)
    (hM_inv_mul : ∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m →
      infNorm (coord ((sec q₁)⁻¹ * sec q₂)) ≤ M m)
    (hN_mono : Monotone N) (h2M_le_N : ∀ m : ℕ, 2 * M m ≤ N m) :
    IsTempelmanBound (fun m ↦ hochmanBox decomp (QFin m) (N m)) (3 ^ d) := by
  let F (m : ℕ) : Finset G := hochmanBox decomp (QFin m) (N m)
  have hF_mono : Monotone F := fun m₁ m₂ hm x hx ↦ by
    rw [mem_hochmanBox hsymm] at hx ⊢
    exact ⟨hQFin_mono hm hx.1, hx.2.trans (hN_mono hm)⟩
  refine (isTempelmanBound_iff_of_monotone hF_mono (3 ^ d)).mpr fun m ↦ ?_
  have hsub : (F m : Set G)⁻¹ * (F m : Set G) ⊆
      (hochmanBox decomp (QFin m) (3 * N m) : Set G) := by
    rintro z ⟨a, ha, y, hy, rfl⟩
    rw [Set.mem_inv, Finset.mem_coe] at ha
    rw [Finset.mem_coe] at hy ⊢
    obtain ⟨hxQ, hxN⟩ := (mem_hochmanBox hsymm).mp ha
    obtain ⟨hyQ, hyN⟩ := (mem_hochmanBox hsymm).mp hy
    rw [← inv_inv a]
    refine (mem_hochmanBox hsymm).mpr ⟨?_, ?_⟩
    · rw [map_mul, map_inv]
      exact hQFin_mul m (hQFin_inv m hxQ) hyQ
    · rw [hcoord_inv_mul]
      calc
        infNorm (coord ((sec (π a⁻¹))⁻¹ * sec (π y)) * (coord a⁻¹)⁻¹ * coord y)
            ≤ infNorm (coord ((sec (π a⁻¹))⁻¹ * sec (π y))) +
                infNorm (coord a⁻¹)⁻¹ + infNorm (coord y) := infNorm_mul₃_le _ _ _
        _ ≤ M m + N m + N m := by
          rw [infNorm_inv]
          exact Nat.add_le_add (Nat.add_le_add (hM_inv_mul m hxQ hyQ) hxN) hyN
        _ ≤ 3 * N m := by
          have h2M := h2M_le_N m
          omega
  have h3 : 2 * (3 * N m) + 1 ≤ 3 * (2 * N m + 1) := by omega
  calc
    ((F m : Set G)⁻¹ * (F m : Set G)).ncard
        ≤ (hochmanBox decomp (QFin m) (3 * N m) : Set G).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (hochmanBox decomp (QFin m) (3 * N m)).card := Set.ncard_coe_finset _
    _ = (QFin m).card * (2 * (3 * N m) + 1) ^ d := card_hochmanBox decomp (QFin m) (3 * N m)
    _ ≤ (QFin m).card * (3 * (2 * N m + 1)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 d)
    _ = 3 ^ d * ((QFin m).card * (2 * N m + 1) ^ d) := by rw [Nat.mul_pow]; ring
    _ = 3 ^ d * (F m).card := by rw [card_hochmanBox]

private theorem isFolnerSeq_hochmanBox {G Q : Type*} [CommGroup G] [CommGroup Q] {d : ℕ}
    (π : G →* Q) (sec : Q → G) (coord : G → Multiplicative (Fin d → ℤ))
    (decomp : Q × Multiplicative (Fin d → ℤ) ≃ G)
    (hsymm : ∀ x : G, decomp.symm x = (π x, coord x))
    (hcoord_mul : ∀ g x : G, coord (g * x) = coord (sec (π g) * sec (π x)) * coord g * coord x)
    (e : ℕ → G) (he : Function.Surjective e)
    (QFin : ℕ → Finset Q) (M N : ℕ → ℕ)
    (hQFin_one : ∀ m : ℕ, (1 : Q) ∈ QFin m)
    (hQFin_mul : ∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m → q₁ * q₂ ∈ QFin m)
    (he_QFin : ∀ m j : ℕ, j ≤ m → π (e j) ∈ QFin m)
    (hM_e : ∀ m j : ℕ, j ≤ m → infNorm (coord (e j)) ≤ M m)
    (hM_mul : ∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m →
      infNorm (coord (sec q₁ * sec q₂)) ≤ M m)
    (hN_ge : ∀ m : ℕ, (m + 1) * (2 * M m + 1) ≤ N m)
    (h2M_le_N : ∀ m : ℕ, 2 * M m ≤ N m) :
    IsFolnerSeq (fun m ↦ hochmanBox decomp (QFin m) (N m)) := by
  classical
  let F (m : ℕ) : Finset G := hochmanBox decomp (QFin m) (N m)
  have hF_pos : ∀ m : ℕ, 0 < (F m).card := fun m ↦ by
    rw [card_hochmanBox]
    exact Nat.mul_pos (Finset.card_pos.mpr ⟨1, hQFin_one m⟩) (by positivity)
  have hU : (⋃ m, (F m : Set G)) = Set.univ := Set.eq_univ_of_forall fun g ↦ by
    obtain ⟨m, rfl⟩ := he g
    have hMN : M m ≤ N m := by have := h2M_le_N m; omega
    exact Set.mem_iUnion.mpr ⟨m, Finset.mem_coe.mpr
      ((mem_hochmanBox hsymm).mpr ⟨he_QFin m m le_rfl, (hM_e m m le_rfl).trans hMN⟩)⟩
  refine isFolnerSeq_of_smul_symmDiff (fun m ↦ Finset.card_pos.mp (hF_pos m)) hU fun g ↦ ?_
  obtain ⟨j, rfl⟩ := he g
  have hlim_rhs : Tendsto (fun m : ℕ ↦ (4 * (d : ℝ)) * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * (d : ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop j] with m hjm
  let F_in : Finset G := hochmanBox decomp (QFin m) (N m - 2 * M m)
  have hmap_sub : F_in.map ⟨(e j * ·), mul_right_injective (e j)⟩ ⊆ (e j • F m) ∩ F m := by
    intro y hy
    obtain ⟨x, hx_in, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hxQ, hxN⟩ := (mem_hochmanBox hsymm).mp hx_in
    have hxF : x ∈ F m := (mem_hochmanBox hsymm).mpr ⟨hxQ, hxN.trans (Nat.sub_le _ _)⟩
    have hgjQ : π (e j) ∈ QFin m := he_QFin m j hjm
    have hgxF : e j * x ∈ F m := by
      refine (mem_hochmanBox hsymm).mpr ⟨?_, ?_⟩
      · rw [map_mul]
        exact hQFin_mul m hgjQ hxQ
      · rw [hcoord_mul]
        calc
          infNorm (coord (sec (π (e j)) * sec (π x)) * coord (e j) * coord x)
              ≤ infNorm (coord (sec (π (e j)) * sec (π x))) +
                  infNorm (coord (e j)) + infNorm (coord x) := infNorm_mul₃_le _ _ _
          _ ≤ M m + M m + (N m - 2 * M m) :=
            Nat.add_le_add (Nat.add_le_add (hM_mul m hgjQ hxQ) (hM_e m j hjm)) hxN
          _ ≤ N m := by
            have h2M := h2M_le_N m
            omega
    exact Finset.mem_inter.mpr ⟨Finset.mem_smul_finset.mpr ⟨x, hxF, rfl⟩, hgxF⟩
  have hinter_ge : F_in.card ≤ ((e j • F m) ∩ F m).card := by
    simpa using Finset.card_le_card hmap_sub
  have hsymm_le : ((e j • F m) ∆ F m).card ≤ 2 * ((F m).card - F_in.card) := by
    rw [card_symmDiff_eq_two_mul_sub_inter (Finset.card_smul_finset (e j) (F m))]
    exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left hinter_ge _)
  let a : ℕ := 2 * N m + 1
  let b : ℕ := 2 * (N m - 2 * M m) + 1
  have h2M : 2 * M m ≤ N m := h2M_le_N m
  have hab : b ≤ a := by omega
  have hab_sub : a - b = 4 * M m := by omega
  have hmul_a : ((e j • F m) ∆ F m).card * a ≤ 8 * d * M m * (F m).card := by
    have hcard_Fm : (F m).card = (QFin m).card * a ^ d := card_hochmanBox decomp (QFin m) (N m)
    have hcard_Fin : F_in.card = (QFin m).card * b ^ d :=
      card_hochmanBox decomp (QFin m) (N m - 2 * M m)
    calc
      ((e j • F m) ∆ F m).card * a
          ≤ (2 * ((F m).card - F_in.card)) * a := Nat.mul_le_mul_right a hsymm_le
      _ = 2 * (QFin m).card * ((a ^ d - b ^ d) * a) := by
        rw [hcard_Fm, hcard_Fin, ← Nat.mul_sub_left_distrib]
        ring
      _ ≤ 2 * (QFin m).card * (d * (a - b) * a ^ d) :=
        Nat.mul_le_mul_left _ (pow_sub_pow_mul_le d a b hab)
      _ = 8 * d * M m * ((QFin m).card * a ^ d) := by rw [hab_sub]; ring
      _ = 8 * d * M m * (F m).card := by rw [hcard_Fm]
  have h2mM_le_a : 2 * (m + 1) * M m ≤ a := by
    have h := hN_ge m
    have h1 : 2 * (m + 1) * M m ≤ (m + 1) * (2 * M m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      calc
        2 * (m + 1) * M m = (m + 1) * (2 * M m) := by ring
        _ ≤ (m + 1) * (2 * M m) + (m + 1) := Nat.le_add_right _ _
    have h2 : N m ≤ a := by omega
    exact h1.trans (h.trans h2)
  have hnat_bound : ((e j • F m) ∆ F m).card * (m + 1) ≤ 4 * d * (F m).card := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < a)
    calc
      (((e j • F m) ∆ F m).card * (m + 1)) * a
          = (((e j • F m) ∆ F m).card * a) * (m + 1) := by ring
      _ ≤ (8 * d * M m * (F m).card) * (m + 1) := Nat.mul_le_mul_right (m + 1) hmul_a
      _ = (4 * d * (F m).card) * (2 * (m + 1) * M m) := by ring
      _ ≤ (4 * d * (F m).card) * a := Nat.mul_le_mul_left _ h2mM_le_a
  have hcast : (((e j • F m) ∆ F m).card : ℝ) * ((m : ℝ) + 1) ≤
      4 * (d : ℝ) * ((F m).card : ℝ) := by exact_mod_cast hnat_bound
  have hFm_pos_real : (0 : ℝ) < ((F m).card : ℝ) := Nat.cast_pos.mpr (hF_pos m)
  have hm_pos_real : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrearr : (4 * (d : ℝ)) * (1 / ((m : ℝ) + 1)) * ((F m).card : ℝ) =
      (4 * (d : ℝ) * ((F m).card : ℝ)) / ((m : ℝ) + 1) := by ring
  rw [div_le_iff₀ hFm_pos_real, hrearr, le_div_iff₀ hm_pos_real]
  exact hcast

private theorem exists_increasingTempelman_of_decomp
    {G Q : Type*} [CommGroup G] [Countable G] [CommGroup Q] {d : ℕ}
    (π : G →* Q) (sec : Q → G) (coord : G → Multiplicative (Fin d → ℤ))
    (decomp : Q × Multiplicative (Fin d → ℤ) ≃ G)
    (hsymm : ∀ x : G, decomp.symm x = (π x, coord x))
    (htors : ∀ q : Q, ∃ k : ℕ, 0 < k ∧ q ^ k = 1)
    (hcoord_mul : ∀ g x : G, coord (g * x) = coord (sec (π g) * sec (π x)) * coord g * coord x)
    (hcoord_inv_mul : ∀ x y : G,
      coord (x⁻¹ * y) = coord ((sec (π x))⁻¹ * sec (π y)) * (coord x)⁻¹ * coord y) :
    ∃ F : ℕ → Finset G, IsIncreasingTempelmanFolnerSeq F := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  obtain ⟨QFin, hQFin_mono, hQFin_one, hQFin_mul, hQFin_inv, he_QFin⟩ :=
    exists_exhausting_finite_subgroups htors (π ∘ e)
  let M (m : ℕ) : ℕ :=
    max ((Finset.range (m + 1)).sup fun j ↦ infNorm (coord (e j)))
      (max ((QFin m ×ˢ QFin m).sup fun p ↦ infNorm (coord (sec p.1 * sec p.2)))
        ((QFin m ×ˢ QFin m).sup fun p ↦ infNorm (coord ((sec p.1)⁻¹ * sec p.2))))
  have hM_e : ∀ m j : ℕ, j ≤ m → infNorm (coord (e j)) ≤ M m := fun m j hjm ↦
    (Finset.le_sup (f := fun k ↦ infNorm (coord (e k)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))).trans (le_max_left _ _)
  have hM_mul : ∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m →
      infNorm (coord (sec q₁ * sec q₂)) ≤ M m := fun m {q₁ q₂} hq₁ hq₂ ↦
    (Finset.le_sup (f := fun p : Q × Q ↦ infNorm (coord (sec p.1 * sec p.2))) (b := (q₁, q₂))
      (Finset.mem_product.mpr ⟨hq₁, hq₂⟩)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM_inv_mul : ∀ (m : ℕ) {q₁ q₂ : Q}, q₁ ∈ QFin m → q₂ ∈ QFin m →
      infNorm (coord ((sec q₁)⁻¹ * sec q₂)) ≤ M m := fun m {q₁ q₂} hq₁ hq₂ ↦
    (Finset.le_sup (f := fun p : Q × Q ↦ infNorm (coord ((sec p.1)⁻¹ * sec p.2))) (b := (q₁, q₂))
      (Finset.mem_product.mpr ⟨hq₁, hq₂⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let N : ℕ → ℕ :=
    Nat.rec (2 * M 0 + 1) fun m prev ↦ max prev ((m + 2) * (2 * M (m + 1) + 1))
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hN_ge : ∀ m : ℕ, (m + 1) * (2 * M m + 1) ≤ N m := fun m ↦ by
    cases m with
    | zero => simp [N]
    | succ _ => exact le_max_right _ _
  have h2M_le_N : ∀ m : ℕ, 2 * M m ≤ N m := fun m ↦ by
    have h1 : 2 * M m + 1 ≤ (m + 1) * (2 * M m + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    exact (Nat.le_succ _).trans (h1.trans (hN_ge m))
  let F (m : ℕ) : Finset G := hochmanBox decomp (QFin m) (N m)
  have hF_mono : Monotone F := fun m₁ m₂ hm x hx ↦ by
    rw [mem_hochmanBox hsymm] at hx ⊢
    exact ⟨hQFin_mono hm hx.1, hx.2.trans (hN_mono hm)⟩
  have hTemp : IsTempelmanBound F (3 ^ d) :=
    isTempelmanBound_hochmanBox π sec coord decomp hsymm hcoord_inv_mul QFin M N
      hQFin_mono hQFin_mul hQFin_inv hM_inv_mul hN_mono h2M_le_N
  have hFolner : IsFolnerSeq F :=
    isFolnerSeq_hochmanBox π sec coord decomp hsymm hcoord_mul e he QFin M N
      hQFin_one hQFin_mul he_QFin hM_e hM_mul hN_ge h2M_le_N
  exact ⟨F, (isIncreasingTempelmanFolnerSeq_def F).mpr
    ⟨(isTempelmanFolnerSeq_def F).mpr ⟨hFolner, ⟨3 ^ d, hTemp⟩⟩, hF_mono⟩⟩

/-- Strengthened increasing form of Hochman's theorem (2007): every countable commutative group $G$
with finite free abelian rank $r(G) < \infty$ admits an increasing Tempelman Følner sequence. -/
theorem exists_isIncreasingTempelmanFolnerSeq_of_freeAbelianRank_lt_top
    {G : Type*} [CommGroup G] [Countable G] (hr : freeAbelianRank G < ⊤) :
    ∃ F : ℕ → Finset G, IsIncreasingTempelmanFolnerSeq F := by
  obtain ⟨d, ι, hι, htors_G⟩ := exists_maximal_freeAbelian_embedding hr
  obtain ⟨sec, coord, decomp, hsymm, hcoord_mul, hcoord_inv_mul⟩ :=
    exists_coset_coord_decomp ι hι
  have htors : ∀ q : G ⧸ ι.range, ∃ k : ℕ, 0 < k ∧ q ^ k = 1 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective ι.range q
    obtain ⟨k, hk, hgk⟩ := htors_G g
    exact ⟨k, hk, by rw [← map_pow]; exact (QuotientGroup.eq_one_iff (g ^ k)).mpr hgk⟩
  exact exists_increasingTempelman_of_decomp (QuotientGroup.mk' ι.range) sec coord decomp
    hsymm htors hcoord_mul hcoord_inv_mul

/-- Hochman's theorem (2007): every countable commutative group $G$ with finite free abelian rank
$r(G) < \infty$ possesses at least one Tempelman Følner sequence. -/
theorem exists_isTempelmanFolnerSeq_of_freeAbelianRank_lt_top
    {G : Type*} [CommGroup G] [Countable G] (hr : freeAbelianRank G < ⊤) :
    ∃ F : ℕ → Finset G, IsTempelmanFolnerSeq F := by
  obtain ⟨F, hF⟩ := exists_isIncreasingTempelmanFolnerSeq_of_freeAbelianRank_lt_top hr
  exact ⟨F, hF.isTempelmanFolnerSeq⟩

/-- Non-vacuity and torsion-product benchmark for Hochman's theorem: every direct product
$\mathbb{Z}^d \times H$ of a finite-rank free abelian group with a finite commutative group $H$
admits an increasing Tempelman Følner sequence. -/
theorem exists_isIncreasingTempelmanFolnerSeq_prod_finite
    (d : ℕ) (H : Type*) [CommGroup H] [Finite H] :
    ∃ F : ℕ → Finset (Multiplicative (Fin d → ℤ) × H), IsIncreasingTempelmanFolnerSeq F := by
  have _ : Countable (Multiplicative (Fin d → ℤ)) :=
    Countable.of_equiv (Fin d → ℤ) Multiplicative.ofAdd
  apply exists_isIncreasingTempelmanFolnerSeq_of_freeAbelianRank_lt_top
  rw [freeAbelianRank_prod_of_finite_right, freeAbelianRank_multiplicative_fin_int]
  exact ENat.natCast_lt_top d

end Papers.arxiv_1904_10031
