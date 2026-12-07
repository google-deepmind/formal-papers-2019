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

public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_1908_02001.RegularSpectra

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectra of Polynomial Compositions of Spectral Total Signed Graphs

This module formalizes Section 4.2 of *"Total graph of a signed graph"* by Francesco Belardo,
Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Minkowski sums and multiplicity scaling of real multisets**:
   `multisetAdd`, `multisetScale`, `multisetScale_eq_multisetAdd_replicate_zero`,
   `multisetFinsetSum`, and `multisetListSum`.
2. **Signed Cartesian product and Kronecker-sum spectra**:
   `boxProdSign` on `G₁ □ G₂`, `signedAdjMatrix_boxProdSign`, `charpoly_kroneckerSum_eq_prod_add`,
   `charpoly_boxProdSign_eq`, and `roots_charpoly_boxProdSign`.
3. **Disjoint-union scalar multiples and signed sums**:
   `replicateGraph`, `replicateSign`, `sumSign`, `signedAdjMatrix_sumSign`, `charpoly_sumSign`,
   `roots_charpoly_sumSign`, `charpoly_replicateSign`, and `roots_charpoly_replicateSign`.
4. **Iterated spectral total powers and Theorem 4.3**:
   `specTotalPowVertex`, `specTotalPowGraph`, `specTotalPowSign`, `rSeq`, `nSeq`,
   `totalGraph_isRegularOfDegree`, `specTotalPowGraph_isRegularOfDegree`,
   `card_specTotalPowVertex_cast_real`, `roots_charpoly_specTotalPowSign_of_two_le`,
   `polyComposeVertex`, `polyComposeGraph`, `polyComposeSign`, `roots_charpoly_polyComposeSigned`,
   `theorem43_composition_spectrum`, and `exists_polyCompose_k3_witness`.

## Source correspondence

* **Section 4.2 (`main.tex` lines 673–713, )**: all declarations in this module
  formalize Section 4.2.

## Formalization Notes

None in Section 4.2. (In graph-polynomial notation $p(G_\sigma) = \sum_{i=0}^k c_i G_\sigma^i$,
indices with $c_i = 0$ are omitted from the Cartesian product because multiplying by a `0`-vertex
graph annihilates the product; $c_k \neq 0$ ensures at least one active summand.)
-/

public section

namespace Papers.arxiv_1908_02001

open Finset Function Matrix Polynomial SimpleGraph

universe u

/-! ### 1. Minkowski Sums and Multiplicity Scaling of Real Multisets -/

section MultisetMinkowski

/-- Minkowski sum $\mathcal{S}_1 + \mathcal{S}_2$ of two real multisets, containing all pairwise
sums `a + b` counted with multiplicity. -/
def multisetAdd (S₁ S₂ : Multiset ℝ) : Multiset ℝ :=
  (S₁ ×ˢ S₂).map (fun p ↦ p.1 + p.2)

theorem multisetAdd_def (S₁ S₂ : Multiset ℝ) :
    multisetAdd S₁ S₂ = (S₁ ×ˢ S₂).map (fun p ↦ p.1 + p.2) := by rfl

/-- Bind characterization of `multisetAdd`. -/
theorem multisetAdd_eq_bind (S₁ S₂ : Multiset ℝ) :
    multisetAdd S₁ S₂ = S₁.bind fun a ↦ S₂.map fun b ↦ a + b := by
  change (Multiset.product S₁ S₂).map (fun p ↦ p.1 + p.2) = _
  rw [Multiset.product, Multiset.map_bind]
  simp [Multiset.map_map]

@[simp] theorem multisetAdd_zero_left (S : Multiset ℝ) : multisetAdd 0 S = 0 := by
  simp [multisetAdd_eq_bind]

@[simp] theorem multisetAdd_zero_right (S : Multiset ℝ) : multisetAdd S 0 = 0 := by
  simp [multisetAdd_eq_bind]

@[simp] theorem multisetAdd_singleton (a b : ℝ) : multisetAdd {a} {b} = {a + b} := by
  simp [multisetAdd_eq_bind]

theorem multisetAdd_add_left (S₁ S₁' S₂ : Multiset ℝ) :
    multisetAdd (S₁ + S₁') S₂ = multisetAdd S₁ S₂ + multisetAdd S₁' S₂ := by
  simp [multisetAdd_eq_bind, Multiset.add_bind]

theorem multisetAdd_add_right (S₁ S₂ S₂' : Multiset ℝ) :
    multisetAdd S₁ (S₂ + S₂') = multisetAdd S₁ S₂ + multisetAdd S₁ S₂' := by
  simp [multisetAdd_eq_bind, Multiset.bind_add]

@[simp] theorem multisetAdd_singleton_zero_left (S : Multiset ℝ) :
    multisetAdd {(0 : ℝ)} S = S := by
  simp [multisetAdd_eq_bind]

@[simp] theorem multisetAdd_singleton_zero_right (S : Multiset ℝ) :
    multisetAdd S {(0 : ℝ)} = S := by
  rw [multisetAdd_eq_bind]
  simp only [Multiset.map_singleton, add_zero]
  rw [Multiset.bind_singleton, Multiset.map_id']

private lemma multisetAdd_singleton_comm (a : ℝ) (S : Multiset ℝ) :
    multisetAdd {a} S = multisetAdd S {a} := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons b S ih =>
    rw [← Multiset.singleton_add, multisetAdd_add_right, multisetAdd_add_left, ih,
      multisetAdd_singleton, multisetAdd_singleton, add_comm a b,
      add_comm ({b + a} : Multiset ℝ)]

/-- Minkowski addition of real multisets is commutative. -/
theorem multisetAdd_comm (S₁ S₂ : Multiset ℝ) : multisetAdd S₁ S₂ = multisetAdd S₂ S₁ := by
  induction S₁ using Multiset.induction_on with
  | empty => simp
  | cons a S₁ ih =>
    rw [← Multiset.singleton_add, multisetAdd_add_left, multisetAdd_add_right, ih,
      multisetAdd_singleton_comm]

private lemma multisetAdd_singleton_assoc (a b : ℝ) (S₃ : Multiset ℝ) :
    multisetAdd (multisetAdd {a} {b}) S₃ = multisetAdd {a} (multisetAdd {b} S₃) := by
  induction S₃ using Multiset.induction_on with
  | empty => simp
  | cons c S₃ ih =>
    rw [← Multiset.singleton_add, multisetAdd_add_right, multisetAdd_add_right,
      multisetAdd_add_right, ih, multisetAdd_singleton, multisetAdd_singleton,
      multisetAdd_singleton, multisetAdd_singleton, add_assoc]

private lemma multisetAdd_singleton_left_assoc (a : ℝ) (S₂ S₃ : Multiset ℝ) :
    multisetAdd (multisetAdd {a} S₂) S₃ = multisetAdd {a} (multisetAdd S₂ S₃) := by
  induction S₂ using Multiset.induction_on with
  | empty => simp
  | cons b S₂ ih =>
    rw [← Multiset.singleton_add, multisetAdd_add_right, multisetAdd_add_left,
      multisetAdd_add_left, multisetAdd_add_right, ih, multisetAdd_singleton_assoc]

/-- Minkowski addition of real multisets is associative. -/
theorem multisetAdd_assoc (S₁ S₂ S₃ : Multiset ℝ) :
    multisetAdd (multisetAdd S₁ S₂) S₃ = multisetAdd S₁ (multisetAdd S₂ S₃) := by
  induction S₁ using Multiset.induction_on with
  | empty => simp
  | cons a S₁ ih =>
    rw [← Multiset.singleton_add, multisetAdd_add_left, multisetAdd_add_left,
      multisetAdd_add_left, ih, multisetAdd_singleton_left_assoc]

/-- Minkowski scaling $\mathcal{S}^c$ increasing every multiplicity by factor `c`. -/
def multisetScale (S : Multiset ℝ) (c : ℕ) : Multiset ℝ := c • S

theorem multisetScale_def (S : Multiset ℝ) (c : ℕ) : multisetScale S c = c • S := by rfl

@[simp] theorem multisetScale_zero (S : Multiset ℝ) : multisetScale S 0 = 0 := by
  simp [multisetScale_def]

@[simp] theorem multisetScale_one (S : Multiset ℝ) : multisetScale S 1 = S := by
  simp [multisetScale_def]

/-- Adding `c` copies of `0` under Minkowski addition scales every multiplicity of `S` by `c`
(matching `main.tex:686` for `c ≥ 1`, and holding for all `c : ℕ`). -/
theorem multisetScale_eq_multisetAdd_replicate_zero (S : Multiset ℝ) (c : ℕ) :
    multisetScale S c = multisetAdd S (Multiset.replicate c (0 : ℝ)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [multisetScale_def, succ_nsmul', Multiset.replicate_succ, ← Multiset.singleton_add,
      multisetAdd_add_right, multisetAdd_singleton_zero_right, ← multisetScale_def, ih]

local instance instCommutativeMultisetAdd : Std.Commutative multisetAdd := ⟨multisetAdd_comm⟩
local instance instAssociativeMultisetAdd : Std.Associative multisetAdd := ⟨multisetAdd_assoc⟩

/-- Iterated Minkowski sum over a finite index set `s : Finset ι`, with empty product `{0}`. -/
def multisetFinsetSum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℝ) : Multiset ℝ :=
  s.fold multisetAdd {(0 : ℝ)} f

theorem multisetFinsetSum_def {ι : Type*} (s : Finset ι) (f : ι → Multiset ℝ) :
    multisetFinsetSum s f = s.fold multisetAdd {(0 : ℝ)} f := by rfl

@[simp] theorem multisetFinsetSum_empty {ι : Type*} (f : ι → Multiset ℝ) :
    multisetFinsetSum ∅ f = {(0 : ℝ)} := by simp [multisetFinsetSum_def]

@[simp] theorem multisetFinsetSum_singleton {ι : Type*} (a : ι) (f : ι → Multiset ℝ) :
    multisetFinsetSum ({a} : Finset ι) f = f a := by simp [multisetFinsetSum_def]

theorem multisetFinsetSum_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (f : ι → Multiset ℝ) :
    multisetFinsetSum (insert a s) f = multisetAdd (f a) (multisetFinsetSum s f) := by
  rw [multisetFinsetSum_def, Finset.fold_insert ha, ← multisetFinsetSum_def]

/-- Iterated Minkowski sum over a list of multisets. -/
def multisetListSum : List (Multiset ℝ) → Multiset ℝ
  | [] => {(0 : ℝ)}
  | [S] => S
  | S :: T :: rest => multisetAdd S (multisetListSum (T :: rest))

@[simp] theorem multisetListSum_nil : multisetListSum [] = {(0 : ℝ)} := by rfl

@[simp] theorem multisetListSum_singleton (S : Multiset ℝ) : multisetListSum [S] = S := by rfl

theorem multisetListSum_cons (S : Multiset ℝ) (l : List (Multiset ℝ)) :
    multisetListSum (S :: l) = multisetAdd S (multisetListSum l) := by
  cases l with | nil => simp [multisetListSum] | cons _ _ => rfl

/-- Over any duplicate-free list `l`, `multisetFinsetSum l.toFinset f` equals
`multisetListSum (l.map f)`. -/
theorem multisetFinsetSum_toFinset_eq_multisetListSum {ι : Type*} [DecidableEq ι] (l : List ι)
    (hl : l.Nodup) (f : ι → Multiset ℝ) :
    multisetFinsetSum l.toFinset f = multisetListSum (l.map f) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ t.toFinset := by simpa using hl.1
    rw [List.toFinset_cons, multisetFinsetSum_insert ha, ih hl.2, List.map_cons,
      multisetListSum_cons]

end MultisetMinkowski

/-! ### 2. Signed Cartesian Product and Kronecker-Sum Spectra -/

section SignedBoxProd

/-- Left adjacency projection for a box-product edge with equal second coordinates. -/
theorem boxProd_adj_fst_of_snd_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (hadj : (G₁ □ G₂).Adj x y) (h2 : x.2 = y.2) : G₁.Adj x.1 y.1 := by
  rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h2adj, _⟩
  · exact h1
  · exact False.elim (G₂.ne_of_adj h2adj h2)

/-- Right adjacency projection for a box-product edge with distinct second coordinates. -/
theorem boxProd_adj_snd_of_snd_ne {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ × V₂} (hadj : (G₁ □ G₂).Adj x y) (h2 : x.2 ≠ y.2) :
    G₂.Adj x.2 y.2 ∧ x.1 = y.1 := by
  rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨h2adj, h1⟩
  · exact False.elim (h2 heq)
  · exact ⟨h2adj, h1⟩

/-- The *signed Cartesian product* signature `boxProdSign σ₁ σ₂` on `G₁ □ G₂`:
* `σ₁(u₁, v₁)` when `u₂ = v₂` (and `G₁.Adj u₁ v₁`),
* `σ₂(u₂, v₂)` when `u₁ = v₁` (and `G₂.Adj u₂ v₂`). -/
noncomputable def boxProdSign {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) : (G₁ □ G₂).EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun x y hadj ↦
      let _ : Decidable (x.2 = y.2) := Classical.propDecidable _
      if h : x.2 = y.2 then σ₁.get x.1 y.1 (boxProd_adj_fst_of_snd_eq hadj h)
      else σ₂.get x.2 y.2 (boxProd_adj_snd_of_snd_ne hadj h).1)
    (fun x y hadj ↦ by
      classical
      by_cases h : x.2 = y.2
      · rw [dite_eq_left h, dite_eq_left h.symm]
        exact EdgeLabeling.get_comm x.1 y.1 (boxProd_adj_fst_of_snd_eq hadj.symm h.symm)
      · have hy : y.2 ≠ x.2 := fun h' ↦ h h'.symm
        rw [dite_eq_right h, dite_eq_right hy]
        exact EdgeLabeling.get_comm x.2 y.2 (boxProd_adj_snd_of_snd_ne hadj.symm hy).1)

/-- Sign of a horizontal edge `((u₁, u₂), (v₁, u₂))` in `boxProdSign σ₁ σ₂`. -/
@[simp, grind =]
theorem boxProdSign_get_left {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) {u₁ v₁ : V₁} (u₂ : V₂)
    (h : G₁.Adj u₁ v₁) :
    (boxProdSign σ₁ σ₂).get (u₁, u₂) (v₁, u₂) (SimpleGraph.boxProd_adj_left.mpr h) =
      σ₁.get u₁ v₁ h := by
  rw [boxProdSign, EdgeLabeling.get_mk]; exact dite_eq_left rfl

/-- Sign of a vertical edge `((u₁, u₂), (u₁, v₂))` in `boxProdSign σ₁ σ₂`. -/
@[simp, grind =]
theorem boxProdSign_get_right {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (u₁ : V₁) {u₂ v₂ : V₂}
    (h : G₂.Adj u₂ v₂) :
    (boxProdSign σ₁ σ₂).get (u₁, u₂) (u₁, v₂) (SimpleGraph.boxProd_adj_right.mpr h) =
      σ₂.get u₂ v₂ h := by
  rw [boxProdSign, EdgeLabeling.get_mk]; exact dite_eq_right (G₂.ne_of_adj h)

/-- Sign of an edge `(x, y)` in `boxProdSign σ₁ σ₂` when `x.2 = y.2`. -/
theorem boxProdSign_get_of_snd_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) {x y : V₁ × V₂}
    (hadj : (G₁ □ G₂).Adj x y) (h : x.2 = y.2) :
    (boxProdSign σ₁ σ₂).get x y hadj = σ₁.get x.1 y.1 (boxProd_adj_fst_of_snd_eq hadj h) := by
  rw [boxProdSign, EdgeLabeling.get_mk]; exact dite_eq_left h

/-- Sign of an edge `(x, y)` in `boxProdSign σ₁ σ₂` when `x.1 = y.1`. -/
theorem boxProdSign_get_of_fst_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) {x y : V₁ × V₂}
    (hadj : (G₁ □ G₂).Adj x y) (h : x.1 = y.1) :
    (boxProdSign σ₁ σ₂).get x y hadj =
      σ₂.get x.2 y.2 (by
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact False.elim (G₁.ne_of_adj h1 h)
        · exact h2) := by
  have hne : x.2 ≠ y.2 := by
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact False.elim (G₁.ne_of_adj h1 h)
    · exact G₂.ne_of_adj h2
  rw [boxProdSign, EdgeLabeling.get_mk]; exact dite_eq_right hne

/-- The signed adjacency matrix of `boxProdSign σ₁ σ₂` equals the Kronecker sum
`Matrix.kroneckerSum (signedAdjMatrix R σ₁) (signedAdjMatrix R σ₂)`. -/
theorem signedAdjMatrix_boxProdSign (R : Type*) [Ring R]
    {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    signedAdjMatrix R (boxProdSign σ₁ σ₂) =
      Matrix.kroneckerSum (signedAdjMatrix R σ₁) (signedAdjMatrix R σ₂) := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  rw [signedAdjMatrix_apply, Matrix.kroneckerSum_apply, signedAdjMatrix_apply,
    signedAdjMatrix_apply]
  by_cases h1 : u₁ = v₁
  · subst h1
    by_cases h2 : u₂ = v₂
    · subst h2; simp
    · by_cases hadj2 : G₂.Adj u₂ v₂
      · simp [h2, hadj2]
      · simp [h2, hadj2]
  · by_cases h2 : u₂ = v₂
    · subst h2
      by_cases hadj1 : G₁.Adj u₁ v₁
      · simp [h1, hadj1]
      · simp [h1, hadj1]
    · simp [h1, h2]

private lemma charpoly_smul_one_sub_map_C {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (lam : m → R)
    (hM : M.charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (lam i))) (t : R[X]) :
    (t • (1 : Matrix m m R[X]) - M.map Polynomial.C).charpoly =
      ∏ i : m, (Polynomial.X - Polynomial.C (t - Polynomial.C (lam i))) := by
  let cc : R →+* R[X][X] := Polynomial.C.comp Polynomial.C
  let φ : R[X] →+* R[X][X] := Polynomial.eval₂RingHom cc (Polynomial.C t - Polynomial.X)
  have hφX : φ Polynomial.X = Polynomial.C t - Polynomial.X := by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hφC : ∀ r : R, φ (Polynomial.C r) = Polynomial.C (Polynomial.C r) := fun r ↦ by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
  have hmat : (t • (1 : Matrix m m R[X]) - M.map Polynomial.C).charmatrix =
      -(φ.mapMatrix M.charmatrix) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, Matrix.map_apply,
        Matrix.neg_apply, RingHom.mapMatrix_apply, map_sub, hφX, hφC]
      ring
    · simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, zero_sub,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_zero,
        Matrix.map_apply, Matrix.neg_apply, RingHom.mapMatrix_apply, map_neg, hφC, neg_neg]
  rw [Matrix.charpoly, hmat, Matrix.det_neg, ← RingHom.map_det φ M.charmatrix, ← Matrix.charpoly,
    hM, map_prod]
  have hterm : ∀ i : m, φ (Polynomial.X - Polynomial.C (lam i)) =
      -(Polynomial.X - Polynomial.C (t - Polynomial.C (lam i))) := fun i ↦ by
    rw [map_sub, hφX, hφC, map_sub]; ring
  simp_rw [hterm, Finset.prod_neg, Finset.card_univ]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- **Characteristic polynomial of a Kronecker sum**: over any commutative ring `R`, if
`A.charpoly = ∏ i, (X - C (lam i))` and `B.charpoly = ∏ j, (X - C (mu j))`, then
`(kroneckerSum A B).charpoly = ∏ i, ∏ j, (X - C (lam i + mu j))`. -/
theorem charpoly_kroneckerSum_eq_prod_add {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix n n R) (lam : m → R) (mu : n → R)
    (hA : A.charpoly = ∏ i : m, (Polynomial.X - Polynomial.C (lam i)))
    (hB : B.charpoly = ∏ j : n, (Polynomial.X - Polynomial.C (mu j))) :
    (Matrix.kroneckerSum A B).charpoly =
      ∏ i : m, ∏ j : n, (Polynomial.X - Polynomial.C (lam i + mu j)) := by
  let A' : Matrix m m R[X] := (Polynomial.X : R[X]) • 1 - A.map Polynomial.C
  let B' : Matrix n n R[X] := (0 : R[X]) • 1 - B.map Polynomial.C
  have hcharmat : (Matrix.kroneckerSum A B).charmatrix = Matrix.kroneckerSum A' B' := by
    refine Matrix.ext fun ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ↦ ?_
    rw [Matrix.charmatrix_apply, Matrix.kroneckerSum_apply]
    by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂
    · subst hi; subst hj
      simp [A', B']; ring
    · subst hi; simp [A', B', hj]
    · subst hj; simp [A', B', hi]
    · simp [A', B', hi, hj]
  have hA' := charpoly_smul_one_sub_map_C A lam hA Polynomial.X
  have hB' := charpoly_smul_one_sub_map_C B mu hB 0
  rw [Matrix.charpoly, hcharmat,
    Matrix.det_kroneckerSum_eq_prod_add A' B'
      (fun i ↦ Polynomial.X - Polynomial.C (lam i)) (fun j ↦ 0 - Polynomial.C (mu j)) hA' hB']
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_add]; ring

/-- Characteristic polynomial of `boxProdSign σ₁ σ₂` over `ℝ`. -/
theorem charpoly_boxProdSign_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (boxProdSign σ₁ σ₂)).charpoly =
      ∏ i : V₁, ∏ j : V₂,
        (Polynomial.X -
          Polynomial.C ((isHermitian_signedAdjMatrix_real σ₁).eigenvalues i +
            (isHermitian_signedAdjMatrix_real σ₂).eigenvalues j)) := by
  rw [signedAdjMatrix_boxProdSign]
  exact charpoly_kroneckerSum_eq_prod_add (signedAdjMatrix ℝ σ₁) (signedAdjMatrix ℝ σ₂)
    (isHermitian_signedAdjMatrix_real σ₁).eigenvalues
    (isHermitian_signedAdjMatrix_real σ₂).eigenvalues
    (isHermitian_signedAdjMatrix_real σ₁).charpoly_eq
    (isHermitian_signedAdjMatrix_real σ₂).charpoly_eq

/-- The characteristic root multiset of `boxProdSign σ₁ σ₂` equals the Minkowski sum
`multisetAdd` of the root multisets of `σ₁` and `σ₂`. -/
theorem roots_charpoly_boxProdSign {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ □ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (boxProdSign σ₁ σ₂)).charpoly.roots =
      multisetAdd (signedAdjMatrix ℝ σ₁).charpoly.roots
        (signedAdjMatrix ℝ σ₂).charpoly.roots := by
  let lam := (isHermitian_signedAdjMatrix_real σ₁).eigenvalues
  let mu := (isHermitian_signedAdjMatrix_real σ₂).eigenvalues
  rw [charpoly_boxProdSign_eq, ← Finset.prod_product', Finset.prod_eq_multiset_prod,
    Finset.product_val]
  have hprod_map :
      ((Finset.univ.val ×ˢ Finset.univ.val).map fun p : V₁ × V₂ ↦
        Polynomial.X - Polynomial.C (lam p.1 + mu p.2)) =
      (multisetAdd (Finset.univ.val.map lam) (Finset.univ.val.map mu)).map
        fun r : ℝ ↦ Polynomial.X - Polynomial.C r := by
    rw [multisetAdd_eq_bind]
    change (Multiset.product Finset.univ.val Finset.univ.val).map _ = _
    rw [Multiset.product]
    simp [Multiset.map_bind, Multiset.bind_map, Multiset.map_map]
  rw [hprod_map, Polynomial.roots_multiset_prod_X_sub_C]
  have hr₁ : (signedAdjMatrix ℝ σ₁).charpoly.roots = Finset.univ.val.map lam := by
    simpa [lam, RCLike.ofReal_real_eq_id, Function.id_comp] using
      (isHermitian_signedAdjMatrix_real σ₁).roots_charpoly_eq_eigenvalues
  have hr₂ : (signedAdjMatrix ℝ σ₂).charpoly.roots = Finset.univ.val.map mu := by
    simpa [mu, RCLike.ofReal_real_eq_id, Function.id_comp] using
      (isHermitian_signedAdjMatrix_real σ₂).roots_charpoly_eq_eigenvalues
  rw [hr₁, hr₂]

end SignedBoxProd

/-! ### 3. Disjoint Union Scalar Multiples and Signed Sums -/

section ReplicateAndSum

/-- Disjoint union of `c` copies of a simple graph `G`, on vertex set `Fin c × V`. -/
def replicateGraph {V : Type*} (c : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin c × V) where
  Adj x y := x.1 = y.1 ∧ G.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2⟩

@[simp, grind =]
theorem replicateGraph_adj {V : Type*} (c : ℕ) (G : SimpleGraph V) (x y : Fin c × V) :
    (replicateGraph c G).Adj x y ↔ x.1 = y.1 ∧ G.Adj x.2 y.2 := by rfl

instance instDecidableRelReplicateGraphAdj {V : Type*} (c : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (replicateGraph c G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ G.Adj x.2 y.2))

/-- Signed graph scalar multiple $c \Sigma$: `c` disjoint copies of `(G, σ)`. -/
def replicateSign {V : Type*} (c : ℕ) {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    (replicateGraph c G).EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun x y h ↦ σ.get x.2 y.2 ((replicateGraph_adj c G x y).mp h).2)
    (fun x y h ↦ EdgeLabeling.get_comm x.2 y.2 ((replicateGraph_adj c G x y).mp h).2.symm)

@[simp, grind =]
theorem replicateSign_get {V : Type*} (c : ℕ) {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    {x y : Fin c × V} (h : (replicateGraph c G).Adj x y) :
    (replicateSign c σ).get x y h = σ.get x.2 y.2 ((replicateGraph_adj c G x y).mp h).2 := by
  rw [replicateSign, EdgeLabeling.get_mk]

/-- Disjoint union signature `sumSign σ₁ σ₂` on `G₁ ⊕g G₂`. -/
def sumSign {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) : (G₁ ⊕g G₂).EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun x y h ↦
      match x, y, h with
      | Sum.inl u₁, Sum.inl v₁, h => σ₁.get u₁ v₁ (SimpleGraph.sum_adj_inl.mp h)
      | Sum.inr u₂, Sum.inr v₂, h => σ₂.get u₂ v₂ (SimpleGraph.sum_adj_inr.mp h)
      | Sum.inl u₁, Sum.inr v₂, h => False.elim (SimpleGraph.not_adj_sum_inl_inr u₁ v₂ h)
      | Sum.inr u₂, Sum.inl v₁, h => False.elim (SimpleGraph.not_adj_sum_inl_inr v₁ u₂ h.symm))
    (fun x y h ↦ by
      cases x <;> cases y
      · exact EdgeLabeling.get_comm _ _ _
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h)
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm)
      · exact EdgeLabeling.get_comm _ _ _)

@[simp, grind =]
theorem sumSign_get_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) {u₁ v₁ : V₁}
    (h : (G₁ ⊕g G₂).Adj (Sum.inl u₁) (Sum.inl v₁)) :
    (sumSign σ₁ σ₂).get (Sum.inl u₁) (Sum.inl v₁) h =
      σ₁.get u₁ v₁ (SimpleGraph.sum_adj_inl.mp h) := by
  rw [sumSign, EdgeLabeling.get_mk]

@[simp, grind =]
theorem sumSign_get_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) {u₂ v₂ : V₂}
    (h : (G₁ ⊕g G₂).Adj (Sum.inr u₂) (Sum.inr v₂)) :
    (sumSign σ₁ σ₂).get (Sum.inr u₂) (Sum.inr v₂) h =
      σ₂.get u₂ v₂ (SimpleGraph.sum_adj_inr.mp h) := by
  rw [sumSign, EdgeLabeling.get_mk]

/-- The signed adjacency matrix of `sumSign σ₁ σ₂` is block diagonal `fromBlocks A₁ 0 0 A₂`. -/
theorem signedAdjMatrix_sumSign (R : Type*) [Ring R]
    {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    signedAdjMatrix R (sumSign σ₁ σ₂) =
      Matrix.fromBlocks (signedAdjMatrix R σ₁) 0 0 (signedAdjMatrix R σ₂) := by
  ext (u₁ | u₂) (v₁ | v₂)
  · by_cases h : G₁.Adj u₁ v₁ <;> simp [signedAdjMatrix_apply, h]
  · simp [signedAdjMatrix_apply]
  · simp [signedAdjMatrix_apply]
  · by_cases h : G₂.Adj u₂ v₂ <;> simp [signedAdjMatrix_apply, h]

private lemma charpoly_fromBlocks_zero₁₂ {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 B).charpoly = A.charpoly * B.charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks]
  have hzero₁ : -((0 : Matrix m n R).map Polynomial.C) = 0 := by ext i j; simp
  have hzero₂ : -((0 : Matrix n m R).map Polynomial.C) = 0 := by ext i j; simp
  rw [hzero₁, hzero₂, Matrix.det_fromBlocks_zero₁₂]
  rfl

/-- Characteristic polynomial of a disjoint union `sumSign σ₁ σ₂`. -/
theorem charpoly_sumSign (R : Type*) [CommRing R]
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) :
    (signedAdjMatrix R (sumSign σ₁ σ₂)).charpoly =
      (signedAdjMatrix R σ₁).charpoly * (signedAdjMatrix R σ₂).charpoly := by
  rw [signedAdjMatrix_sumSign, charpoly_fromBlocks_zero₁₂]

/-- Eigenvalue multiset of a disjoint union `sumSign σ₁ σ₂`. -/
theorem roots_charpoly_sumSign {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) [DecidableRel (G₁ ⊕g G₂).Adj] :
    (signedAdjMatrix ℝ (sumSign σ₁ σ₂)).charpoly.roots =
      (signedAdjMatrix ℝ σ₁).charpoly.roots + (signedAdjMatrix ℝ σ₂).charpoly.roots := by
  rw [charpoly_sumSign, Polynomial.roots_mul
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]

/-- The signed adjacency matrix of `replicateSign c σ` equals `1 ⊗ₖ signedAdjMatrix R σ`. -/
theorem signedAdjMatrix_replicateSign_eq_one_kronecker (R : Type*) [Ring R]
    {V : Type*} (c : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel (replicateGraph c G).Adj] (σ : G.EdgeLabeling ℤˣ) :
    signedAdjMatrix R (replicateSign c σ) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin c) (Fin c) R) (signedAdjMatrix R σ) := by
  ext ⟨i₁, u⟩ ⟨i₂, v⟩
  rw [signedAdjMatrix_apply, Matrix.kroneckerMap_apply, signedAdjMatrix_apply]
  by_cases hi : i₁ = i₂
  · subst hi; by_cases hadj : G.Adj u v <;> simp [hadj]
  · simp [hi]

private lemma charpoly_submatrix_equiv_self {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R] (e : n ≃ m) (A : Matrix m m R) :
    (A.submatrix e e).charpoly = A.charpoly := by
  have hchar : (A.submatrix e e).charmatrix = A.charmatrix.submatrix e e := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have he : e i ≠ e j := fun h ↦ hij (e.injective h)
      simp [hij, he]
  rw [Matrix.charpoly, hchar, Matrix.det_submatrix_equiv_self]
  rfl

private def finSuccProdEquiv (c : ℕ) (V : Type*) : V ⊕ (Fin c × V) ≃ Fin (c + 1) × V where
  toFun
    | Sum.inl v => (0, v)
    | Sum.inr (i, v) => (i.succ, v)
  invFun p := Fin.cases (fun v ↦ Sum.inl v) (fun i v ↦ Sum.inr (i, v)) p.1 p.2
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  right_inv p := by rcases p with ⟨i, _⟩; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma charpoly_one_kronecker (R : Type*) [CommRing R] (c : ℕ)
    {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V R) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin c) (Fin c) R) A).charpoly =
      A.charpoly ^ c := by
  induction c with
  | zero =>
    have : IsEmpty (Fin 0 × V) := ⟨fun p ↦ Fin.elim0 p.1⟩
    rw [Matrix.charpoly, Matrix.det_isEmpty, pow_zero]
  | succ c ih =>
    let e := finSuccProdEquiv c V
    have hsub :
        (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (c + 1)) (Fin (c + 1)) R) A).submatrix
            e e =
          Matrix.fromBlocks A 0 0
            (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin c) (Fin c) R) A) := by
      ext (u | ⟨i, u⟩) (v | ⟨j, v⟩) <;>
        simp [e, finSuccProdEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [← charpoly_submatrix_equiv_self e, hsub, charpoly_fromBlocks_zero₁₂, ih, pow_succ']

/-- Characteristic polynomial of `replicateSign c σ`:
`(signedAdjMatrix R (replicateSign c σ)).charpoly = (signedAdjMatrix R σ).charpoly ^ c`. -/
theorem charpoly_replicateSign (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (replicateGraph c G).Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix R (replicateSign c σ)).charpoly = (signedAdjMatrix R σ).charpoly ^ c := by
  rw [signedAdjMatrix_replicateSign_eq_one_kronecker, charpoly_one_kronecker]

/-- Root multiset of `replicateSign c σ`:
`(signedAdjMatrix ℝ (replicateSign c σ)).charpoly.roots = c • (signedAdjMatrix ℝ σ).charpoly.roots`.
-/
theorem roots_charpoly_replicateSign {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (replicateGraph c G).Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (replicateSign c σ)).charpoly.roots =
      c • (signedAdjMatrix ℝ σ).charpoly.roots := by
  rw [charpoly_replicateSign, Polynomial.roots_pow]

/-- Same identity expressed with `multisetScale`. -/
theorem roots_charpoly_replicateSign_eq_multisetScale {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel (replicateGraph c G).Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (replicateSign c σ)).charpoly.roots =
      multisetScale (signedAdjMatrix ℝ σ).charpoly.roots c :=
  roots_charpoly_replicateSign c σ

end ReplicateAndSum

/-! ### 4. Iterated Spectral Total Powers and Polynomial Composition (Theorem 4.3) -/

section CompositionSpectra

/-- Recursive bundle of vertex type and underlying graph for the `i`-th spectral total power
$G^i$ (`i = 0` gives $K_1$ on `PUnit.{u + 1}`, `i = 1` gives `G`, and `i + 2` gives
`(G^{i+1}).totalGraph`), preserving universe `u`. -/
def specTotalPowData {V : Type u} (G : SimpleGraph V) : (i : ℕ) → Σ W : Type u, SimpleGraph W
  | 0 => ⟨PUnit.{u + 1}, (⊥ : SimpleGraph PUnit.{u + 1})⟩
  | 1 => ⟨V, G⟩
  | i + 2 =>
    let prev := specTotalPowData G (i + 1)
    ⟨prev.1 ⊕ prev.2.edgeSet, prev.2.totalGraph⟩

/-- Vertex type of the `i`-th spectral total power $G^i$. -/
def specTotalPowVertex {V : Type u} (G : SimpleGraph V) (i : ℕ) : Type u :=
  (specTotalPowData G i).1

/-- Underlying simple graph of the `i`-th spectral total power $G^i$. -/
def specTotalPowGraph {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    SimpleGraph (specTotalPowVertex G i) :=
  (specTotalPowData G i).2

theorem finite_specTotalPowVertex {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∀ i : ℕ, Finite (specTotalPowVertex G i)
  | 0 => inferInstanceAs (Finite PUnit.{u + 1})
  | 1 => ‹Finite V›
  | i + 2 => by
    have : Finite (specTotalPowVertex G (i + 1)) := finite_specTotalPowVertex G (i + 1)
    have : Finite (specTotalPowGraph G (i + 1)).edgeSet := Subtype.finite
    exact inferInstanceAs (Finite (specTotalPowVertex G (i + 1) ⊕
      (specTotalPowGraph G (i + 1)).edgeSet))

noncomputable instance instFintypeSpecTotalPowVertex {V : Type u} [Fintype V]
    (G : SimpleGraph V) (i : ℕ) : Fintype (specTotalPowVertex G i) :=
  @Fintype.ofFinite _ (finite_specTotalPowVertex G i)

noncomputable instance instDecidableEqSpecTotalPowVertex {V : Type u}
    (G : SimpleGraph V) (i : ℕ) : DecidableEq (specTotalPowVertex G i) :=
  Classical.decEq _

noncomputable instance instDecidableRelSpecTotalPowGraphAdj {V : Type u}
    (G : SimpleGraph V) (i : ℕ) : DecidableRel (specTotalPowGraph G i).Adj :=
  Classical.decRel _

/-- Signature of the `i`-th spectral total power $G_\sigma^i$:
* `i = 0`: `allPositiveSignature (⊥ : SimpleGraph PUnit.{u + 1})` ($K_1$),
* `i = 1`: `σ`,
* `i = 2`: `specTotalSignOf η` (using `η` at step `1 → 2`),
* `i + 3`: `specTotalSign` (using `defaultOrientation` at subsequent steps). -/
noncomputable def specTotalPowSign {V : Type u} {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : (i : ℕ) → (specTotalPowGraph G i).EdgeLabeling ℤˣ
  | 0 => SimpleGraph.allPositiveSignature (⊥ : SimpleGraph PUnit.{u + 1})
  | 1 => σ
  | 2 => specTotalSignOf η
  | i + 3 => specTotalSign (specTotalPowSign η (i + 2))

private noncomputable def specTotalPowOrient {V : Type u} {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (i : ℕ) → 1 ≤ i → Orientation (specTotalPowSign η i)
  | 0, h => absurd h (by decide)
  | 1, _ => η
  | i + 2, _ => defaultOrientation (specTotalPowSign η (i + 2))

private lemma specTotalPowSign_add_two_eq {V : Type u} {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (m : ℕ) :
    specTotalPowSign η (m + 2) =
      specTotalSignOf (specTotalPowOrient η (m + 1) (Nat.succ_pos m)) := by
  cases m <;> rfl

/-- Degree sequence $r_i = 2^{i-1} r$ for $i \ge 1$. -/
def rSeq (r i : ℕ) : ℕ := 2 ^ (i - 1) * r

theorem rSeq_def (r i : ℕ) : rSeq r i = 2 ^ (i - 1) * r := by rfl

@[simp]
theorem rSeq_one (r : ℕ) : rSeq r 1 = r := by simp [rSeq]

theorem rSeq_succ {r i : ℕ} (hi : 1 ≤ i) : rSeq r (i + 1) = 2 * rSeq r i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [rSeq, Nat.add_sub_cancel, pow_succ']
  ring

/-- Vertex-cardinality sequence $n_i$ for iterated spectral total graphs (`n_0 = 1`, `n_1 = n`,
and `n_{i+1} = n_i + n_i * r_i / 2`). -/
def nSeq (n r : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n
  | i + 2 => nSeq n r (i + 1) + nSeq n r (i + 1) * rSeq r (i + 1) / 2

@[simp]
theorem nSeq_zero (n r : ℕ) : nSeq n r 0 = 1 := by rfl

@[simp]
theorem nSeq_one (n r : ℕ) : nSeq n r 1 = n := by rfl

theorem nSeq_succ {n r i : ℕ} (hi : 1 ≤ i) :
    nSeq n r (i + 1) = nSeq n r i + nSeq n r i * rSeq r i / 2 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hi; rfl

private lemma card_neighborSet_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) : Fintype.card (G.neighborSet v) = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.toFinset_card (G.neighborSet v)]
  congr 1

private lemma sym2_other_mk_left {α : Type*} {x y : α} (hne : x ≠ y) (h : x ∈ s(x, y)) :
    Sym2.Mem.other h = y := by
  have hs := Sym2.other_spec h
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact False.elim (hne h1)

private lemma isRegularOfDegree_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : V₁ ≃ V₂) (he : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v)) {r : ℕ}
    (h : G₁.IsRegularOfDegree r) : G₂.IsRegularOfDegree r := by
  intro v₂
  classical
  rw [← card_neighborSet_eq_degree, ← h (e.symm v₂), ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ ↦ ⟨e.symm u, (SimpleGraph.mem_neighborSet _ _ _).mpr
        ((he _ _).mpr (by simpa using (SimpleGraph.mem_neighborSet _ _ _).mp hu))⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e w, (SimpleGraph.mem_neighborSet _ _ _).mpr
        (by simpa using (he _ _).mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw))⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w) }

private lemma charpoly_signedAdjMatrix_congr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (e : V₁ ≃ V₂)
    (he : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (hσ : ∀ u v (h₁ : G₁.Adj u v), σ₁.get u v h₁ = σ₂.get (e u) (e v) ((he u v).mp h₁)) :
    (signedAdjMatrix ℝ σ₁).charpoly = (signedAdjMatrix ℝ σ₂).charpoly := by
  rw [← charpoly_submatrix_equiv_self e (signedAdjMatrix ℝ σ₂)]
  congr 1
  ext u v
  rw [Matrix.submatrix_apply, signedAdjMatrix_apply, signedAdjMatrix_apply]
  by_cases h : G₁.Adj u v
  · simp [h, (he u v).mp h, hσ u v h]
  · simp [h, mt (he u v).mpr h]

/-- Regularity preservation for the total graph: if `G` is `r`-regular, then `G.totalGraph` is
`2 * r`-regular. -/
theorem totalGraph_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.totalGraph.IsRegularOfDegree (2 * r) := by
  classical
  intro x
  rw [← card_neighborSet_eq_degree]
  cases x with
  | inl v =>
    let eqv : G.totalGraph.neighborSet (Sum.inl v) ≃ G.neighborSet v ⊕ G.neighborSet v :=
      { toFun := fun ⟨y, hy⟩ ↦ match y, hy with
          | Sum.inl u, hy => Sum.inl ⟨u, SimpleGraph.totalGraph_adj_inl_inl.mp hy⟩
          | Sum.inr e, hy =>
            let hv : v ∈ (e : Sym2 V) := SimpleGraph.totalGraph_adj_inl_inr.mp hy
            Sum.inr ⟨Sym2.Mem.other hv,
              (SimpleGraph.mem_edgeSet G).mp ((Sym2.other_spec hv).symm ▸ e.2)⟩
        invFun := fun
          | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, SimpleGraph.totalGraph_adj_inl_inl.mpr hu⟩
          | Sum.inr ⟨w, hw⟩ =>
            ⟨Sum.inr ⟨s(v, w), hw⟩, SimpleGraph.totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left v w)⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          cases y with
          | inl _ => rfl
          | inr e => exact Subtype.ext (congrArg Sum.inr (Subtype.ext
              (Sym2.other_spec (SimpleGraph.totalGraph_adj_inl_inr.mp hy))))
        right_inv := fun
          | Sum.inl _ => rfl
          | Sum.inr ⟨w, hw⟩ =>
            congrArg Sum.inr (Subtype.ext (sym2_other_mk_left (G.ne_of_adj hw)
              (Sym2.mem_mk_left v w))) }
    rw [Fintype.card_congr eqv, Fintype.card_sum, card_neighborSet_eq_degree, hreg v]; omega
  | inr e =>
    rcases e with ⟨e1, he1⟩
    induction e1 using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).mp he1
      have hne : a ≠ b := G.ne_of_adj hab
      have hdisj : ∀ e' : G.edgeSet, e' ≠ ⟨s(a, b), he1⟩ →
          ¬ (a ∈ (e' : Sym2 V) ∧ b ∈ (e' : Sym2 V)) := fun e' hne_e ⟨ha, hb⟩ ↦
        hne_e (Subtype.ext (by
          have ha' := Sym2.other_spec ha
          rw [← ha', Sym2.mem_iff] at hb
          rcases hb with rfl | rfl
          · exact False.elim (hne rfl)
          · exact ha'.symm))
      let S₁ := (G.neighborFinset a).erase b
      let S₂ := (G.neighborFinset b).erase a
      let eqv : G.totalGraph.neighborSet (Sum.inr ⟨s(a, b), he1⟩) ≃ Bool ⊕ (S₁ ⊕ S₂) :=
        { toFun := fun ⟨y, hy⟩ ↦ match y, hy with
            | Sum.inl v, _ => Sum.inl (decide (v = a))
            | Sum.inr e', hy =>
              have hadj := SimpleGraph.totalGraph_adj_inr_inr.mp hy
              if ha' : a ∈ (e' : Sym2 V) then
                let w := Sym2.Mem.other ha'
                have hw_adj : G.Adj a w :=
                  (SimpleGraph.mem_edgeSet G).mp ((Sym2.other_spec ha').symm ▸ e'.2)
                have hw_ne : w ≠ b := fun hwb ↦ hdisj e' hadj.1.symm
                  ⟨ha', hwb ▸ Sym2.other_spec ha' ▸ Sym2.mem_mk_right a w⟩
                Sum.inr (Sum.inl ⟨w, Finset.mem_erase.mpr
                  ⟨hw_ne, (SimpleGraph.mem_neighborFinset G a w).mpr hw_adj⟩⟩)
              else
                have hb' : b ∈ (e' : Sym2 V) := by
                  rcases hadj.2 with ⟨v, hv1, hv2⟩
                  rcases Sym2.mem_iff.mp hv1 with rfl | rfl
                  · exact False.elim (ha' hv2)
                  · exact hv2
                let w := Sym2.Mem.other hb'
                have hw_adj : G.Adj b w :=
                  (SimpleGraph.mem_edgeSet G).mp ((Sym2.other_spec hb').symm ▸ e'.2)
                have hw_ne : w ≠ a := fun hwa ↦
                  ha' (hwa ▸ Sym2.other_spec hb' ▸ Sym2.mem_mk_right b w)
                Sum.inr (Sum.inr ⟨w, Finset.mem_erase.mpr
                  ⟨hw_ne, (SimpleGraph.mem_neighborFinset G b w).mpr hw_adj⟩⟩)
          invFun := fun
            | Sum.inl true => ⟨Sum.inl a, SimpleGraph.totalGraph_adj_inr_inl.mpr
                (Sym2.mem_mk_left a b)⟩
            | Sum.inl false => ⟨Sum.inl b, SimpleGraph.totalGraph_adj_inr_inl.mpr
                (Sym2.mem_mk_right a b)⟩
            | Sum.inr (Sum.inl ⟨w, hw⟩) =>
              have hwa : w ≠ b ∧ G.Adj a w := by
                simpa [S₁, SimpleGraph.mem_neighborFinset] using Finset.mem_erase.mp hw
              have hne_e : (⟨s(a, b), he1⟩ : G.edgeSet) ≠ ⟨s(a, w), hwa.2⟩ := fun heq ↦ hwa.1 (by
                have hs : s(a, b) = s(a, w) := congrArg Subtype.val heq
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact h2.symm
                · exact False.elim (hne h2.symm))
              ⟨Sum.inr ⟨s(a, w), hwa.2⟩, SimpleGraph.totalGraph_adj_inr_inr.mpr
                ⟨hne_e, a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a w⟩⟩
            | Sum.inr (Sum.inr ⟨w, hw⟩) =>
              have hwb : w ≠ a ∧ G.Adj b w := by
                simpa [S₂, SimpleGraph.mem_neighborFinset] using Finset.mem_erase.mp hw
              have hne_e : (⟨s(a, b), he1⟩ : G.edgeSet) ≠ ⟨s(b, w), hwb.2⟩ := fun heq ↦ hwb.1 (by
                have hs : s(a, b) = s(b, w) := congrArg Subtype.val heq
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact False.elim (hne h1)
                · exact h1.symm)
              ⟨Sum.inr ⟨s(b, w), hwb.2⟩, SimpleGraph.totalGraph_adj_inr_inr.mpr
                ⟨hne_e, b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b w⟩⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            cases y with
            | inl v =>
              rcases Sym2.mem_iff.mp (SimpleGraph.totalGraph_adj_inr_inl.mp hy) with rfl | rfl <;>
                simp [hne.symm]
            | inr e' =>
              by_cases ha' : a ∈ (e' : Sym2 V)
              · simp only [ha', ↓reduceDIte]
                exact Subtype.ext (congrArg Sum.inr (Subtype.ext (Sym2.other_spec ha')))
              · simp only [ha', ↓reduceDIte]
                exact Subtype.ext (congrArg Sum.inr (Subtype.ext (Sym2.other_spec _)))
          right_inv := fun
            | Sum.inl true => by simp
            | Sum.inl false => by simp [hne.symm]
            | Sum.inr (Sum.inl ⟨w, hw⟩) => by
              have hwa : w ≠ b ∧ G.Adj a w := by
                simpa [S₁, SimpleGraph.mem_neighborFinset] using Finset.mem_erase.mp hw
              have ha' : a ∈ (⟨s(a, w), hwa.2⟩ : G.edgeSet).1 := Sym2.mem_mk_left a w
              simp only [ha', ↓reduceDIte]
              exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext
                (sym2_other_mk_left (G.ne_of_adj hwa.2) ha')))
            | Sum.inr (Sum.inr ⟨w, hw⟩) => by
              have hwb : w ≠ a ∧ G.Adj b w := by
                simpa [S₂, SimpleGraph.mem_neighborFinset] using Finset.mem_erase.mp hw
              have hna : a ∉ (⟨s(b, w), hwb.2⟩ : G.edgeSet).1 := by
                simp [Sym2.mem_iff, hne, hwb.1.symm]
              simp only [hna, ↓reduceDIte]
              exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext
                (sym2_other_mk_left (G.ne_of_adj hwb.2) (Sym2.mem_mk_left b w)))) }
      rw [Fintype.card_congr eqv, Fintype.card_sum, Fintype.card_bool, Fintype.card_sum,
        Fintype.card_coe, Fintype.card_coe]
      have hS₁ : S₁.card = r - 1 := by
        dsimp [S₁]
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a b).mpr hab),
          SimpleGraph.card_neighborFinset_eq_degree, hreg a]
      have hS₂ : S₂.card = r - 1 := by
        dsimp [S₂]
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G b a).mpr hab.symm),
          SimpleGraph.card_neighborFinset_eq_degree, hreg b]
      have hr1 : 1 ≤ r := by
        rw [← hreg a, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
      omega

/-- For `i ≥ 1`, `specTotalPowGraph G i` is `(rSeq r i)`-regular whenever `G` is `r`-regular. -/
theorem specTotalPowGraph_isRegularOfDegree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    ∀ i : ℕ, 1 ≤ i → (specTotalPowGraph G i).IsRegularOfDegree (rSeq r i)
  | 0, h => absurd h (by decide)
  | 1, _ => by
    rw [rSeq_one]
    exact isRegularOfDegree_congr G (specTotalPowGraph G 1) (Equiv.refl _)
      (fun _ _ ↦ Iff.rfl) hreg
  | i + 2, _ => by
    have hprev := specTotalPowGraph_isRegularOfDegree hreg (i + 1) (Nat.succ_pos i)
    let _ : DecidableRel (specTotalPowGraph G (i + 1)).totalGraph.Adj := Classical.decRel _
    have htot := totalGraph_isRegularOfDegree hprev
    rw [rSeq_succ (Nat.succ_pos i)]
    exact isRegularOfDegree_congr (specTotalPowGraph G (i + 1)).totalGraph
      (specTotalPowGraph G (i + 2)) (Equiv.refl _) (fun _ _ ↦ Iff.rfl) htot

private lemma card_edgeSet_eq_card_edgeFinset' {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card G.edgeSet = G.edgeFinset.card := by
  classical
  have h1 : Fintype.card G.edgeSet = Fintype.card (G.edgeSet : Set (Sym2 V)) :=
    Fintype.card_congr (Equiv.refl G.edgeSet)
  rw [h1, ← Set.toFinset_card (G.edgeSet : Set (Sym2 V))]
  exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

private lemma two_mul_card_edgeSet_of_isRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) :
    2 * Fintype.card G.edgeSet = Fintype.card V * r := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  rw [card_edgeSet_eq_card_edgeFinset']
  have hsub : G.fintypeEdgeSet = ‹Fintype G.edgeSet› := Subsingleton.elim _ _
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hsub] at hsum
  simpa [hreg _, Finset.sum_const, smul_eq_mul] using hsum.symm

/-- Vertex count of `specTotalPowVertex G i` equals `nSeq (Fintype.card V) r i`. -/
theorem card_specTotalPowVertex_eq_nSeq {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    ∀ i : ℕ, Fintype.card (specTotalPowVertex G i) = nSeq (Fintype.card V) r i
  | 0 => by
    have hc : Fintype.card (specTotalPowVertex G 0) = Fintype.card PUnit.{u + 1} :=
      Fintype.card_congr (Equiv.refl _)
    rw [hc, Fintype.card_punit, nSeq_zero]
  | 1 => by
    rw [nSeq_one]
    exact Fintype.card_congr (Equiv.refl _)
  | i + 2 => by
    have hprev_card := card_specTotalPowVertex_eq_nSeq hreg (i + 1)
    have hprev_reg := specTotalPowGraph_isRegularOfDegree hreg (i + 1) (Nat.succ_pos i)
    let _ : Fintype (specTotalPowGraph G (i + 1)).edgeSet := Fintype.ofFinite _
    have hedge := two_mul_card_edgeSet_of_isRegular hprev_reg
    have hdiv : Fintype.card (specTotalPowGraph G (i + 1)).edgeSet =
        nSeq (Fintype.card V) r (i + 1) * rSeq r (i + 1) / 2 := by
      rw [← hprev_card]; omega
    have hsum_eq :
        Fintype.card (specTotalPowVertex G (i + 2)) =
          Fintype.card (specTotalPowVertex G (i + 1)) +
            Fintype.card (specTotalPowGraph G (i + 1)).edgeSet := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.refl _)
    rw [hsum_eq, hprev_card, hdiv, nSeq_succ (Nat.succ_pos i)]

private lemma two_dvd_nSeq_mul_rSeq {n r : ℕ} (hdvd : 2 ∣ n * r) :
    ∀ i : ℕ, 1 ≤ i → 2 ∣ nSeq n r i * rSeq r i
  | 0, h => absurd h (by decide)
  | 1, _ => by simpa [nSeq_one, rSeq_one] using hdvd
  | i + 2, _ => by
    have hpow : 2 ∣ 2 ^ (i + 1) := ⟨2 ^ i, by rw [pow_succ']⟩
    simpa [rSeq] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow r) (nSeq n r (i + 2))

/-- Closed-form real product formula for `nSeq n r i` (`i ≥ 1`) when `2 ∣ n * r`:
$n_i = n \prod_{j=2}^i (2^{j-3} r + 1)$. -/
theorem nSeq_cast_real_eq_prod {n r : ℕ} (hdvd : 2 ∣ n * r) :
    ∀ i : ℕ, 1 ≤ i →
      (nSeq n r i : ℝ) =
        (n : ℝ) * ∏ j ∈ Finset.Icc 2 i, ((2 : ℝ) ^ ((j : ℤ) - 3) * (r : ℝ) + 1)
  | 0, h => absurd h (by decide)
  | 1, _ => by simp
  | i + 2, _ => by
    have hi : 1 ≤ i + 1 := Nat.succ_pos i
    have ih := nSeq_cast_real_eq_prod hdvd (i + 1) hi
    have hrec : (nSeq n r (i + 2) : ℝ) =
        (nSeq n r (i + 1) : ℝ) * ((rSeq r (i + 1) : ℝ) / 2 + 1) := by
      rw [nSeq_succ hi, Nat.cast_add,
        Nat.cast_div (two_dvd_nSeq_mul_rSeq hdvd (i + 1) hi) (by norm_num)]
      push_cast; ring
    have hIcc : Finset.Icc 2 (i + 2) = insert (i + 2) (Finset.Icc 2 (i + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : i + 2 ∉ Finset.Icc 2 (i + 1) := by simp only [Finset.mem_Icc]; omega
    have hfactor : (2 : ℝ) ^ (((i + 2 : ℕ) : ℤ) - 3) * (r : ℝ) + 1 =
        (rSeq r (i + 1) : ℝ) / 2 + 1 := by
      rw [show (((i + 2 : ℕ) : ℤ) - 3) = (i : ℤ) - 1 by omega,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_one, rSeq]
      simp only [Nat.add_sub_cancel]
      push_cast; ring
    rw [hrec, ih, hIcc, Finset.prod_insert hnot, hfactor]; ring

/-- Closed-form vertex count of `specTotalPowVertex G i` over `ℝ` (`i ≥ 1`) for an `r`-regular
graph `G`: $|V(G^i)| = |V(G)| \prod_{j=2}^i (2^{j-3} r + 1)$. -/
theorem card_specTotalPowVertex_cast_real {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {i : ℕ} (hi : 1 ≤ i) :
    (Fintype.card (specTotalPowVertex G i) : ℝ) =
      (Fintype.card V : ℝ) * ∏ j ∈ Finset.Icc 2 i, ((2 : ℝ) ^ ((j : ℤ) - 3) * (r : ℝ) + 1) := by
  have hdvd : 2 ∣ Fintype.card V * r := ⟨Fintype.card G.edgeSet, by
    simpa [mul_comm] using (two_mul_card_edgeSet_of_isRegular hreg).symm⟩
  rw [card_specTotalPowVertex_eq_nSeq hreg i]
  exact nSeq_cast_real_eq_prod hdvd i hi

/-- Base case `i = 0`: `specTotalPowSign η 0` ($K_1$) has characteristic polynomial `X`. -/
theorem charpoly_specTotalPowSign_zero {V : Type u} [Fintype V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (specTotalPowSign η 0)).charpoly = Polynomial.X := by
  let e : PUnit.{u + 1} ≃ specTotalPowVertex G 0 := Equiv.refl _
  rw [← charpoly_submatrix_equiv_self e]
  have hmat : (signedAdjMatrix ℝ (specTotalPowSign η 0)).submatrix e e = 0 := by
    ext _ _
    rw [Matrix.submatrix_apply, signedAdjMatrix_apply]
    exact dite_eq_right fun h ↦ h
  rw [hmat, Matrix.charpoly, Matrix.charmatrix_zero, Matrix.det_unique]
  simp

/-- Base case `i = 0`: `specTotalPowSign η 0` ($K_1$) has eigenvalue multiset `{0}`. -/
@[simp]
theorem roots_charpoly_specTotalPowSign_zero {V : Type u} [Fintype V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (specTotalPowSign η 0)).charpoly.roots = {(0 : ℝ)} := by
  rw [charpoly_specTotalPowSign_zero, Polynomial.roots_X]

/-- Base case `i = 1`: `specTotalPowSign η 1` equals `σ`, so its characteristic polynomial matches
`signedAdjMatrix ℝ σ`. -/
theorem charpoly_specTotalPowSign_one {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (specTotalPowSign η 1)).charpoly = (signedAdjMatrix ℝ σ).charpoly :=
  charpoly_signedAdjMatrix_congr (specTotalPowSign η 1) σ
    (Equiv.refl _ : specTotalPowVertex G 1 ≃ V) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)

/-- Base case `i = 1`: root multiset of `specTotalPowSign η 1` equals that of `σ`. -/
@[simp]
theorem roots_charpoly_specTotalPowSign_one {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (specTotalPowSign η 1)).charpoly.roots =
      (signedAdjMatrix ℝ σ).charpoly.roots := by
  rw [charpoly_specTotalPowSign_one]

/-- **Recursive spectrum formula for $G_\sigma^i$ ($i \ge 2$)**:
for an `r`-regular signed graph `(G, σ)` with `r ≥ 2`, the eigenvalue multiset of
`specTotalPowSign η i` consists of `-2` with multiplicity `n_{i-1} * r_{i-1} / 2 - n_{i-1}`,
together with `specTotalEigPlus r_{i-1}` and `specTotalEigMinus r_{i-1}` applied to each
eigenvalue of step `i - 1`. -/
theorem roots_charpoly_specTotalPowSign_of_two_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) {i : ℕ} (hi : 2 ≤ i) :
    (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots =
      Multiset.replicate
          (Fintype.card (specTotalPowVertex G (i - 1)) * rSeq r (i - 1) / 2 -
            Fintype.card (specTotalPowVertex G (i - 1)))
          (-2 : ℝ) +
        (signedAdjMatrix ℝ (specTotalPowSign η (i - 1))).charpoly.roots.map
          (specTotalEigPlus (rSeq r (i - 1))) +
        (signedAdjMatrix ℝ (specTotalPowSign η (i - 1))).charpoly.roots.map
          (specTotalEigMinus (rSeq r (i - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  rw [show m + 2 - 1 = m + 1 by omega]
  have hsign := specTotalPowSign_add_two_eq η m
  let W := specTotalPowVertex G (m + 1)
  let H := specTotalPowGraph G (m + 1)
  have hreg_m := specTotalPowGraph_isRegularOfDegree hreg (m + 1) hm1
  have hr_m : 2 ≤ rSeq r (m + 1) := by
    simpa [rSeq] using Nat.mul_le_mul (Nat.one_le_pow m 2 (by decide)) hr
  let _ : DecidableRel H.totalGraph.Adj := Classical.decRel _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let _ : DecidableEq H.edgeSet := Classical.decEq _
  have hroots := roots_charpoly_specTotalSignOf hreg_m hr_m (specTotalPowOrient η (m + 1) hm1)
  have hchar_eq :
      (signedAdjMatrix ℝ (specTotalPowSign η (m + 2))).charpoly =
        (signedAdjMatrix ℝ (specTotalSignOf (specTotalPowOrient η (m + 1) hm1))).charpoly :=
    charpoly_signedAdjMatrix_congr (specTotalPowSign η (m + 2))
      (specTotalSignOf (specTotalPowOrient η (m + 1) hm1))
      (Equiv.refl _ : specTotalPowVertex G (m + 2) ≃ W ⊕ H.edgeSet)
      (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ by rw [hsign]; rfl)
  rw [hchar_eq, hroots]
  have hedge_card : H.edgeFinset.card = Fintype.card W * rSeq r (m + 1) / 2 := by
    have h1 := two_mul_card_edgeSet_of_isRegular hreg_m
    rw [card_edgeSet_eq_card_edgeFinset' (specTotalPowGraph G (m + 1))] at h1
    change 2 * H.edgeFinset.card = Fintype.card W * rSeq r (m + 1) at h1
    omega
  have hprev_roots :
      (signedAdjMatrix ℝ (specTotalPowSign η (m + 1))).charpoly.roots =
        Finset.univ.val.map
          (isHermitian_signedAdjMatrix_real (specTotalPowSign η (m + 1))).eigenvalues₀ := by
    simpa [RCLike.ofReal_real_eq_id, Function.id_comp] using
      (isHermitian_signedAdjMatrix_real (specTotalPowSign η (m + 1))).roots_charpoly_eq_eigenvalues₀
  rw [hedge_card, hprev_roots, Multiset.map_map, Multiset.map_map]
  rfl

/-- Multiplicity of `-2` in `specTotalPowSign η i` (`i ≥ 2`) expressed using `nSeq`, and its
real identity `= (r_{i-1} / 2 - 1) * n_{i-1}` matching `main.tex:693`. -/
theorem multiplicity_neg_two_specTotalPowSign {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) {i : ℕ} (hi : 2 ≤ i) :
    Fintype.card (specTotalPowVertex G (i - 1)) * rSeq r (i - 1) / 2 -
        Fintype.card (specTotalPowVertex G (i - 1)) =
      nSeq (Fintype.card V) r (i - 1) * rSeq r (i - 1) / 2 -
        nSeq (Fintype.card V) r (i - 1) ∧
    ((nSeq (Fintype.card V) r (i - 1) * rSeq r (i - 1) / 2 -
        nSeq (Fintype.card V) r (i - 1) : ℕ) : ℝ) =
      ((rSeq r (i - 1) : ℝ) / 2 - 1) * (nSeq (Fintype.card V) r (i - 1) : ℝ) := by
  have hi1 : 1 ≤ i - 1 := by omega
  have hcard := card_specTotalPowVertex_eq_nSeq hreg (i - 1)
  have hreg1 := specTotalPowGraph_isRegularOfDegree hreg (i - 1) hi1
  have hr1 : 2 ≤ rSeq r (i - 1) := by
    simpa [rSeq] using Nat.mul_le_mul (Nat.one_le_pow _ 2 (by decide)) hr
  have hedge := card_edges_sub_card_vertices_cast hreg1 hr1
  have hmul := two_mul_card_edgeSet_of_isRegular hreg1
  rw [card_edgeSet_eq_card_edgeFinset' (specTotalPowGraph G (i - 1))] at hmul
  have hdiv : (specTotalPowGraph G (i - 1)).edgeFinset.card =
      nSeq (Fintype.card V) r (i - 1) * rSeq r (i - 1) / 2 := by
    rw [← hcard]; omega
  refine ⟨by rw [hcard], ?_⟩
  rw [← hdiv, ← hcard]
  exact hedge

/-- Active exponent indices of $p(G_\sigma) = \sum_{i=0}^k c_i G_\sigma^i$, omitting terms with
`c i = 0` so that the Cartesian product does not collapse by an empty `0`-vertex factor. -/
def activeIndices (c : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range (k + 1)).filter fun i ↦ decide (0 < c i)

theorem mem_activeIndices {c : ℕ → ℕ} {k i : ℕ} :
    i ∈ activeIndices c k ↔ i ≤ k ∧ 0 < c i := by
  simp [activeIndices]

theorem nodup_activeIndices (c : ℕ → ℕ) (k : ℕ) : (activeIndices c k).Nodup :=
  List.nodup_range.filter _

theorem activeIndices_ne_nil {c : ℕ → ℕ} {k : ℕ} (hk : c k ≠ 0) :
    activeIndices c k ≠ [] := by
  intro h
  have hk_mem : k ∈ activeIndices c k := mem_activeIndices.mpr ⟨le_rfl, Nat.pos_of_ne_zero hk⟩
  rw [h] at hk_mem
  simp at hk_mem

theorem toFinset_activeIndices (c : ℕ → ℕ) (k : ℕ) :
    (activeIndices c k).toFinset = (Finset.range (k + 1)).filter (fun i ↦ 0 < c i) := by
  ext i; simp [activeIndices]

/-- Iterated signed Cartesian product over a nonempty list of active degree indices. -/
def listBoxProdData {V : Type u} (G : SimpleGraph V) (c : ℕ → ℕ) :
    (l : List ℕ) → l ≠ [] → Σ W : Type u, SimpleGraph W
  | [], h => absurd rfl h
  | [i], _ =>
    ⟨Fin (c i) × specTotalPowVertex G i, replicateGraph (c i) (specTotalPowGraph G i)⟩
  | i :: j :: rest, _ =>
    let tail := listBoxProdData G c (j :: rest) (List.cons_ne_nil j rest)
    ⟨(Fin (c i) × specTotalPowVertex G i) × tail.1,
      replicateGraph (c i) (specTotalPowGraph G i) □ tail.2⟩

/-- Signature on the iterated Cartesian product `listBoxProdData G c l hl`. -/
noncomputable def listBoxProdSign {V : Type u} {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (c : ℕ → ℕ) :
    (l : List ℕ) → (hl : l ≠ []) → (listBoxProdData G c l hl).2.EdgeLabeling ℤˣ
  | [], h => absurd rfl h
  | [i], _ => replicateSign (c i) (specTotalPowSign η i)
  | i :: j :: rest, _ =>
    boxProdSign (replicateSign (c i) (specTotalPowSign η i))
      (listBoxProdSign η c (j :: rest) (List.cons_ne_nil j rest))

theorem finite_listBoxProdData {V : Type u} [Finite V] (G : SimpleGraph V) (c : ℕ → ℕ) :
    ∀ (l : List ℕ) (hl : l ≠ []), Finite (listBoxProdData G c l hl).1
  | [], h => absurd rfl h
  | [i], _ => by
    have : Finite (specTotalPowVertex G i) := finite_specTotalPowVertex G i
    exact inferInstanceAs (Finite (Fin (c i) × specTotalPowVertex G i))
  | i :: j :: rest, _ => by
    have : Finite (specTotalPowVertex G i) := finite_specTotalPowVertex G i
    have : Finite (listBoxProdData G c (j :: rest) (List.cons_ne_nil j rest)).1 :=
      finite_listBoxProdData G c (j :: rest) (List.cons_ne_nil j rest)
    exact inferInstanceAs (Finite ((Fin (c i) × specTotalPowVertex G i) ×
      (listBoxProdData G c (j :: rest) (List.cons_ne_nil j rest)).1))

/-- Vertex set of the polynomial composition $p(G_\sigma) = \sum_{i=0}^k c_i G_\sigma^i$, omitting
zero-coefficient terms (`c i = 0`) so that empty factors do not annihilate the Cartesian product.
-/
def polyComposeVertex {V : Type u} (G : SimpleGraph V) (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    Type u :=
  (listBoxProdData G c (activeIndices c k) (activeIndices_ne_nil hk)).1

/-- Underlying simple graph of the polynomial composition $p(G_\sigma)$. -/
def polyComposeGraph {V : Type u} (G : SimpleGraph V) (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    SimpleGraph (polyComposeVertex G c k hk) :=
  (listBoxProdData G c (activeIndices c k) (activeIndices_ne_nil hk)).2

/-- Signature of the polynomial composition $p(G_\sigma)$. -/
noncomputable def polyComposeSign {V : Type u} {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    (polyComposeGraph G c k hk).EdgeLabeling ℤˣ :=
  listBoxProdSign η c (activeIndices c k) (activeIndices_ne_nil hk)

theorem finite_polyComposeVertex {V : Type u} [Finite V] (G : SimpleGraph V) (c : ℕ → ℕ)
    (k : ℕ) (hk : c k ≠ 0) : Finite (polyComposeVertex G c k hk) :=
  finite_listBoxProdData G c (activeIndices c k) (activeIndices_ne_nil hk)

noncomputable instance instFintypePolyComposeVertex {V : Type u} [Fintype V]
    (G : SimpleGraph V) (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    Fintype (polyComposeVertex G c k hk) :=
  @Fintype.ofFinite _ (finite_polyComposeVertex G c k hk)

noncomputable instance instDecidableEqPolyComposeVertex {V : Type u}
    (G : SimpleGraph V) (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    DecidableEq (polyComposeVertex G c k hk) :=
  Classical.decEq _

noncomputable instance instDecidableRelPolyComposeGraphAdj {V : Type u}
    (G : SimpleGraph V) (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    DecidableRel (polyComposeGraph G c k hk).Adj :=
  Classical.decRel _

private lemma roots_charpoly_listBoxProdSign {V : Type u} [Fintype V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (c : ℕ → ℕ) :
    ∀ (l : List ℕ) (hl : l ≠ [])
      [Fintype (listBoxProdData G c l hl).1] [DecidableEq (listBoxProdData G c l hl).1]
      [DecidableRel (listBoxProdData G c l hl).2.Adj],
      (signedAdjMatrix ℝ (listBoxProdSign η c l hl)).charpoly.roots =
        multisetListSum (l.map fun i ↦
          multisetScale (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots (c i))
  | [], h, _, _, _ => absurd rfl h
  | [i], _, _, _, _ => by
    have hchar :
        (signedAdjMatrix ℝ (listBoxProdSign η c [i] (List.cons_ne_nil i []))).charpoly =
          (signedAdjMatrix ℝ (replicateSign (c i) (specTotalPowSign η i))).charpoly :=
      charpoly_signedAdjMatrix_congr
        (listBoxProdSign η c [i] (List.cons_ne_nil i []))
        (replicateSign (c i) (specTotalPowSign η i))
        (Equiv.refl _) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    rw [hchar, roots_charpoly_replicateSign_eq_multisetScale]
    rfl
  | i :: j :: rest, _, _, _, _ => by
    let tail := listBoxProdData G c (j :: rest) (List.cons_ne_nil j rest)
    let _ : Fintype tail.1 :=
      @Fintype.ofFinite _ (finite_listBoxProdData G c (j :: rest) (List.cons_ne_nil j rest))
    let _ : DecidableEq tail.1 := Classical.decEq _
    let _ : DecidableRel tail.2.Adj := Classical.decRel _
    have ih := roots_charpoly_listBoxProdSign η c (j :: rest) (List.cons_ne_nil j rest)
    let _ : DecidableRel (replicateGraph (c i) (specTotalPowGraph G i) □ tail.2).Adj :=
      Classical.decRel _
    have hbox := roots_charpoly_boxProdSign
      (replicateSign (c i) (specTotalPowSign η i))
      (listBoxProdSign η c (j :: rest) (List.cons_ne_nil j rest))
    have hchar :
        (signedAdjMatrix ℝ (listBoxProdSign η c (i :: j :: rest)
            (List.cons_ne_nil i (j :: rest)))).charpoly =
          (signedAdjMatrix ℝ (boxProdSign (replicateSign (c i) (specTotalPowSign η i))
            (listBoxProdSign η c (j :: rest) (List.cons_ne_nil j rest)))).charpoly :=
      charpoly_signedAdjMatrix_congr
        (listBoxProdSign η c (i :: j :: rest) (List.cons_ne_nil i (j :: rest)))
        (boxProdSign (replicateSign (c i) (specTotalPowSign η i))
          (listBoxProdSign η c (j :: rest) (List.cons_ne_nil j rest)))
        (Equiv.refl _) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
    rw [hchar, hbox, roots_charpoly_replicateSign_eq_multisetScale, ih]
    rfl

/-- **Equation `(eq:Sp)` of Theorem 4.3**: the eigenvalue multiset of the polynomial composition
$p(G_\sigma) = \sum_{i=0}^k c_i G_\sigma^i$ equals the iterated Minkowski sum over active indices
$i \le k$ ($c_i > 0$) of $\spec(G_\sigma^i)^{c_i}$. -/
theorem roots_charpoly_polyComposeSigned {V : Type u} [Fintype V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    (signedAdjMatrix ℝ (polyComposeSign η c k hk)).charpoly.roots =
      multisetFinsetSum ((Finset.range (k + 1)).filter fun i ↦ 0 < c i)
        fun i ↦ multisetScale (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots (c i) := by
  let l := activeIndices c k
  have hl : l ≠ [] := activeIndices_ne_nil hk
  let _ : Fintype (listBoxProdData G c l hl).1 :=
    @Fintype.ofFinite _ (finite_listBoxProdData G c l hl)
  let _ : DecidableEq (listBoxProdData G c l hl).1 := Classical.decEq _
  let _ : DecidableRel (listBoxProdData G c l hl).2.Adj := Classical.decRel _
  have hchar :
      (signedAdjMatrix ℝ (polyComposeSign η c k hk)).charpoly =
        (signedAdjMatrix ℝ (listBoxProdSign η c l hl)).charpoly :=
    charpoly_signedAdjMatrix_congr (polyComposeSign η c k hk) (listBoxProdSign η c l hl)
      (Equiv.refl _) (fun _ _ ↦ Iff.rfl) (fun _ _ _ ↦ rfl)
  have hlist := roots_charpoly_listBoxProdSign η c l hl
  have hfin := multisetFinsetSum_toFinset_eq_multisetListSum l (nodup_activeIndices c k)
    fun i ↦ multisetScale (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots (c i)
  rw [toFinset_activeIndices] at hfin
  rw [hchar, hlist, ← hfin]

/-- Specialization of `roots_charpoly_polyComposeSigned` when every coefficient `c i` (`i ≤ k`) is
strictly positive (including `c = 1`), summing over the entire `Finset.range (k + 1)`. -/
theorem roots_charpoly_polyComposeSigned_of_pos {V : Type u} [Fintype V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (c : ℕ → ℕ) (k : ℕ) (hc : ∀ i ≤ k, 0 < c i) :
    (signedAdjMatrix ℝ (polyComposeSign η c k (Nat.ne_of_gt (hc k le_rfl)))).charpoly.roots =
      multisetFinsetSum (Finset.range (k + 1))
        fun i ↦ multisetScale (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots (c i) := by
  have hfilt : (Finset.range (k + 1)).filter (fun i ↦ 0 < c i) = Finset.range (k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact fun hi ↦ hc i (Nat.lt_succ_iff.mp hi)
  rw [← hfilt]
  exact roots_charpoly_polyComposeSigned η c k (Nat.ne_of_gt (hc k le_rfl))

/-- **Theorem 4.3**: for an `r`-regular signed graph $G_\sigma$ ($r \ge 2$)
with $n$ vertices, orientation $\eta$, and graph polynomial
$p(G_\sigma) = \sum_{i=0}^k c_i G_\sigma^i$ ($c_k \neq 0$):
1. `polyComposeSign η c k hk` has eigenvalue multiset equal to the iterated Minkowski sum over
   active `i ≤ k` (`0 < c i`) of `multisetScale (spec(G_σ^i)) (c i)`;
2. for all `i ≥ 1`, `specTotalPowGraph G i` is `(rSeq r i)`-regular with real vertex count
   $|V| \prod_{j=2}^i (2^{j-3} r + 1)$;
3. for all `i ≥ 2`, `spec(G_σ^i)` consists of `-2` with multiplicity
   `n_{i-1} * r_{i-1} / 2 - n_{i-1}` (cast to `(r_{i-1} / 2 - 1) * n_{i-1}` over `ℝ`), together
   with `specTotalEigPlus r_{i-1}` and `specTotalEigMinus r_{i-1}` applied to the eigenvalues of
   `specTotalPowSign η (i - 1)`. -/
theorem theorem43_composition_spectrum {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (c : ℕ → ℕ) (k : ℕ) (hk : c k ≠ 0) :
    ((signedAdjMatrix ℝ (polyComposeSign η c k hk)).charpoly.roots =
      multisetFinsetSum ((Finset.range (k + 1)).filter fun i ↦ 0 < c i)
        fun i ↦ multisetScale (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots (c i)) ∧
    (∀ i : ℕ, 1 ≤ i →
      (specTotalPowGraph G i).IsRegularOfDegree (rSeq r i) ∧
      (Fintype.card (specTotalPowVertex G i) : ℝ) =
        (Fintype.card V : ℝ) * ∏ j ∈ Finset.Icc 2 i, ((2 : ℝ) ^ ((j : ℤ) - 3) * (r : ℝ) + 1)) ∧
    (∀ i : ℕ, 2 ≤ i →
      (signedAdjMatrix ℝ (specTotalPowSign η i)).charpoly.roots =
        Multiset.replicate
            (nSeq (Fintype.card V) r (i - 1) * rSeq r (i - 1) / 2 -
              nSeq (Fintype.card V) r (i - 1))
            (-2 : ℝ) +
          (signedAdjMatrix ℝ (specTotalPowSign η (i - 1))).charpoly.roots.map
            (specTotalEigPlus (rSeq r (i - 1))) +
          (signedAdjMatrix ℝ (specTotalPowSign η (i - 1))).charpoly.roots.map
            (specTotalEigMinus (rSeq r (i - 1))) ∧
      ((nSeq (Fintype.card V) r (i - 1) * rSeq r (i - 1) / 2 -
          nSeq (Fintype.card V) r (i - 1) : ℕ) : ℝ) =
        ((rSeq r (i - 1) : ℝ) / 2 - 1) * (nSeq (Fintype.card V) r (i - 1) : ℝ)) := by
  refine ⟨roots_charpoly_polyComposeSigned η c k hk,
    fun i hi ↦ ⟨specTotalPowGraph_isRegularOfDegree hreg i hi,
      card_specTotalPowVertex_cast_real hreg hi⟩,
    fun i hi ↦ ?_⟩
  have hmult := multiplicity_neg_two_specTotalPowSign hreg hr hi
  have hroots := roots_charpoly_specTotalPowSign_of_two_le hreg hr η hi
  rw [hmult.1] at hroots
  exact ⟨hroots, hmult.2⟩

private lemma card_listBoxProdData_eq_pair {V : Type u} [Fintype V] (G : SimpleGraph V)
    (c : ℕ → ℕ) (l : List ℕ) (hl : l ≠ []) (a b : ℕ) (heq : l = [a, b])
    [Fintype (listBoxProdData G c l hl).1] :
    Fintype.card (listBoxProdData G c l hl).1 =
      (c a * Fintype.card (specTotalPowVertex G a)) *
        (c b * Fintype.card (specTotalPowVertex G b)) := by
  subst heq
  have hcard :
      Fintype.card (listBoxProdData G c [a, b] hl).1 =
        Fintype.card ((Fin (c a) × specTotalPowVertex G a) ×
          (Fin (c b) × specTotalPowVertex G b)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- **Non-vacuity witness on $+K_3$**: for $G = K_3$ ($n = 3$, $r = 2$), all-positive signature
$\sigma$, and $p(G_\sigma) = G_\sigma + G_\sigma^2$ ($k = 2$, $c = [0, 1, 1]$), all hypotheses of
Theorem 4.3 hold jointly, giving $r_2 = 4$, $n_2 = 6$, $|V(p(G_\sigma))| = 18$,
$\spec(G_\sigma) = \{2, -1, -1\}$, $\spec(G_\sigma^2) = \{2, 2, 2, -2, -2, -2\}$, and
$\spec(p(G_\sigma)) = \spec(G_\sigma) + \spec(G_\sigma^2)$. -/
theorem exists_polyCompose_k3_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let σ := SimpleGraph.allPositiveSignature G
    let η := defaultOrientation σ
    let c : ℕ → ℕ := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
    have hc : c 2 ≠ 0 := by decide
    G.IsRegularOfDegree 2 ∧ 2 ≤ 2 ∧
      (specTotalPowGraph G 2).IsRegularOfDegree 4 ∧
      Fintype.card (specTotalPowVertex G 2) = 6 ∧
      (Fintype.card (specTotalPowVertex G 2) : ℝ) =
        (3 : ℝ) * ∏ j ∈ Finset.Icc 2 2, ((2 : ℝ) ^ ((j : ℤ) - 3) * (2 : ℝ) + 1) ∧
      Fintype.card (polyComposeVertex G c 2 hc) = 18 ∧
      (signedAdjMatrix ℝ σ).charpoly.roots = ({2, -1, -1} : Multiset ℝ) ∧
      (signedAdjMatrix ℝ (specTotalPowSign η 2)).charpoly.roots =
        ({2, 2, 2, -2, -2, -2} : Multiset ℝ) ∧
      (signedAdjMatrix ℝ (polyComposeSign η c 2 hc)).charpoly.roots =
        multisetAdd ({2, -1, -1} : Multiset ℝ) ({2, 2, 2, -2, -2, -2} : Multiset ℝ) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let σ := SimpleGraph.allPositiveSignature G
  let η := defaultOrientation σ
  let c : ℕ → ℕ := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
  have hc : c 2 ≠ 0 := by decide
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by simp [G]
  have hthm := theorem43_composition_spectrum hreg (le_refl 2) η c 2 hc
  have hreg2 : (specTotalPowGraph G 2).IsRegularOfDegree 4 := by
    simpa [rSeq] using (hthm.2.1 2 (by decide)).1
  have hcard2 : Fintype.card (specTotalPowVertex G 2) = 6 := by
    have hr := (hthm.2.1 2 (by decide)).2
    have hprod : ∏ j ∈ Finset.Icc (2 : ℕ) 2, ((2 : ℝ) ^ ((j : ℤ) - 3) * (2 : ℝ) + 1) = 2 := by
      norm_num
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hr
    rw [hprod] at hr
    norm_num at hr
    exact_mod_cast hr
  have hcard_real2 : (Fintype.card (specTotalPowVertex G 2) : ℝ) =
      (3 : ℝ) * ∏ j ∈ Finset.Icc 2 2, ((2 : ℝ) ^ ((j : ℤ) - 3) * (2 : ℝ) + 1) := by
    simpa using (hthm.2.1 2 (by decide)).2
  have hcard_poly : Fintype.card (polyComposeVertex G c 2 hc) = 18 := by
    have hact : activeIndices c 2 = [1, 2] := by decide
    let _ : Fintype (listBoxProdData G c (activeIndices c 2) (activeIndices_ne_nil hc)).1 :=
      @Fintype.ofFinite _ (finite_listBoxProdData G c (activeIndices c 2) (activeIndices_ne_nil hc))
    have h1 : Fintype.card (polyComposeVertex G c 2 hc) =
        Fintype.card (listBoxProdData G c (activeIndices c 2) (activeIndices_ne_nil hc)).1 :=
      Fintype.card_congr (Equiv.refl _)
    have h2 : Fintype.card (specTotalPowVertex G 1) = Fintype.card (Fin 3) :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1, card_listBoxProdData_eq_pair G c (activeIndices c 2) (activeIndices_ne_nil hc) 1 2 hact,
      h2, Fintype.card_fin, hcard2]
    norm_num [c]
  have hroots1 : (signedAdjMatrix ℝ σ).charpoly.roots = ({2, -1, -1} : Multiset ℝ) := by
    have hchar : (signedAdjMatrix ℝ σ).charpoly =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
      rw [Matrix.charpoly, Matrix.det_fin_three]
      simp [G, σ, map_ofNat]
      ring
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero (-1)) (Polynomial.X_sub_C_ne_zero (-1)))),
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero (-1)) (Polynomial.X_sub_C_ne_zero (-1))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hroots2 : (signedAdjMatrix ℝ (specTotalPowSign η 2)).charpoly.roots =
      ({2, 2, 2, -2, -2, -2} : Multiset ℝ) := by
    have h2 := (hthm.2.2 2 (by decide)).1
    have hmult0 : nSeq (Fintype.card (Fin 3)) 2 1 * rSeq 2 1 / 2 -
        nSeq (Fintype.card (Fin 3)) 2 1 = 0 := by decide
    have hsqrt : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp2 : specTotalEigPlus 2 2 = 2 := by
      rw [specTotalEigPlus_def]; norm_num [hsqrt]
    have hpm1 : specTotalEigPlus 2 (-1) = 2 := by
      rw [specTotalEigPlus_def]; norm_num [hsqrt]
    have hm2 : specTotalEigMinus 2 2 = -2 := by
      rw [specTotalEigMinus_def]; norm_num [hsqrt]
    have hmm1 : specTotalEigMinus 2 (-1) = -2 := by
      rw [specTotalEigMinus_def]; norm_num [hsqrt]
    rw [h2, show (2 - 1 : ℕ) = 1 by rfl, hmult0, Multiset.replicate_zero, zero_add,
      roots_charpoly_specTotalPowSign_one, hroots1, rSeq_one]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      hp2, hpm1, hm2, hmm1]
    norm_num
    simp only [← Multiset.singleton_add]
    abel
  have hroots_poly : (signedAdjMatrix ℝ (polyComposeSign η c 2 hc)).charpoly.roots =
      multisetAdd ({2, -1, -1} : Multiset ℝ) ({2, 2, 2, -2, -2, -2} : Multiset ℝ) := by
    have hsp := hthm.1
    have hfilt : (Finset.range 3).filter (fun i ↦ 0 < c i) = ({1, 2} : Finset ℕ) := by decide
    rw [hsp, hfilt, multisetFinsetSum_insert (by decide), multisetFinsetSum_singleton,
      show c 1 = 1 by decide, show c 2 = 1 by decide, multisetScale_one, multisetScale_one,
      roots_charpoly_specTotalPowSign_one, hroots1, hroots2]
  exact ⟨hreg, le_rfl, hreg2, hcard2, hcard_real2, hcard_poly, hroots1, hroots2, hroots_poly⟩

end CompositionSpectra

end Papers.arxiv_1908_02001
