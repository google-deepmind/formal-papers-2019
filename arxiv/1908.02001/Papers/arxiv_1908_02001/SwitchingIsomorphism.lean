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

public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1908_02001.SignedBasics

/-!
# Switching Similarity of Laplacians and Switching Isomorphism

This module completes the formalization of Section 1 (`main.tex` lines 113–119) of
*"Total graph of a signed graph"* by Francesco Belardo, Zoran Stanić, and Thomas Zaslavsky
(`arXiv:1908.02001`) in Lean with standard axioms:

1. **Switching similarity and characteristic polynomial invariance**:
   - `switchingMatrix_inv`: every diagonal `±1` switching matrix satisfies $S^{-1} = S$.
   - `signedLapMatrix_switchSet`: $L_{\Sigma^U} = S L_\Sigma S$.
   - `charpoly_signedAdjMatrix_switchSet`, `IsSwitchingEquiv.charpoly_signedAdjMatrix_eq`,
     `charpoly_signedLapMatrix_switchSet`, `IsSwitchingEquiv.charpoly_signedLapMatrix_eq`:
     switching-equivalent signed graphs share the characteristic polynomials (and hence
     eigenvalues) of both $A_\Sigma$ and $L_\Sigma$.
2. **Switching isomorphism (`SwitchingIso`)**:
   - `SwitchingIso`: an isomorphism $G \simeq_g H$ of underlying graphs together with a finite
     switching set equating $\sigma$ with the pullback of $\tau$, with constructors `refl`, `symm`,
     `trans`, and `SignedIso.toSwitchingIso`.
   - Invariance of balance (`SwitchingIso.isBalanced_iff`), antibalance
     (`SwitchingIso.isAntibalanced_iff`), frustration index (`SwitchingIso.frustrationIndex_eq`),
     and frustration number (`SwitchingIso.frustrationNum_eq`).
   - Monomial signed-permutation conjugation
     `SwitchingIso.exists_perm_switchingMatrix_signedAdjMatrix` and
     `SwitchingIso.exists_perm_switchingMatrix_signedLapMatrix`, characteristic polynomial
     invariance (`SwitchingIso.charpoly_signedAdjMatrix_eq`,
     `SwitchingIso.charpoly_signedLapMatrix_eq`), and the full `ℝ`-matrix characterization
     `switchingIso_iff_exists_perm_switchingMatrix` ($A_\tau = (PS)^{-1} A_\sigma (PS)$).

## Main declarations

* `switchingMatrix_inv`, `signedLapMatrix_switchSet`, `charpoly_signedAdjMatrix_switchSet`,
  `IsSwitchingEquiv.charpoly_signedAdjMatrix_eq`, `charpoly_signedLapMatrix_switchSet`,
  `IsSwitchingEquiv.charpoly_signedLapMatrix_eq`.
* `SwitchingIso`, `SignedIso.toSwitchingIso`, `SwitchingIso.refl`, `SwitchingIso.symm`,
  `SwitchingIso.trans`, `SwitchingIso.isBalanced_iff`, `SwitchingIso.isAntibalanced_iff`,
  `SwitchingIso.frustrationIndex_eq`, `SwitchingIso.frustrationNum_eq`.
* `SwitchingIso.exists_perm_switchingMatrix_signedAdjMatrix`,
  `SwitchingIso.exists_perm_switchingMatrix_signedLapMatrix`,
  `SwitchingIso.charpoly_signedAdjMatrix_eq`, `SwitchingIso.charpoly_signedLapMatrix_eq`,
  `switchingIso_iff_exists_perm_switchingMatrix`.

## Source correspondence

* **Section 1 (`main.tex` lines 113–119)**: all declarations formalize switching similarity of
  $L_\Sigma$, characteristic polynomial invariance of $A_\Sigma$ and $L_\Sigma$, and switching
  isomorphism via $(PS)^{-1} A_\Sigma (PS)$.

## Formalization Notes

None in Section 1.
-/

public section

open Finset Function Matrix SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Laplacian Switching Similarity and Characteristic Polynomial Invariance -/

section LaplacianSwitching

variable {V : Type*}

/-- A switching matrix is its own inverse over any commutative ring. -/
@[simp, grind =]
theorem switchingMatrix_inv (R : Type*) [CommRing R] [Fintype V] [DecidableEq V] (s : V → ℤˣ) :
    (switchingMatrix R s)⁻¹ = switchingMatrix R s :=
  Matrix.inv_eq_right_inv (switchingMatrix_mul_self R s)

/-- Switching the signature at `U` conjugates `signedLapMatrix` by `switchingMatrix` of
`switchSetSign U`. -/
theorem signedLapMatrix_switchSet (R : Type*) [Ring R] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (U : Finset V) :
    signedLapMatrix R (SimpleGraph.switchSet σ U) =
      switchingMatrix R (switchSetSign U) * signedLapMatrix R σ *
        switchingMatrix R (switchSetSign U) := by
  have hdeg : switchingMatrix R (switchSetSign U) * G.degMatrix R *
      switchingMatrix R (switchSetSign U) = G.degMatrix R := by
    rw [switchingMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext v
    by_cases hv : v ∈ U <;> simp [hv]
  rw [signedLapMatrix_def, signedAdjMatrix_switchSet, signedLapMatrix_def, Matrix.mul_sub,
    Matrix.sub_mul, hdeg]

/-- Switching preserves the characteristic polynomial of the signed adjacency matrix `A_Σ`. -/
theorem charpoly_signedAdjMatrix_switchSet (R : Type*) [CommRing R] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (U : Finset V) :
    (signedAdjMatrix R (SimpleGraph.switchSet σ U)).charpoly = (signedAdjMatrix R σ).charpoly := by
  rw [signedAdjMatrix_switchSet, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    switchingMatrix_mul_self, Matrix.mul_one]

/-- Switching-equivalent signatures have equal signed adjacency characteristic polynomials. -/
theorem IsSwitchingEquiv.charpoly_signedAdjMatrix_eq (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ σ' : G.EdgeLabeling ℤˣ}
    (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    (signedAdjMatrix R σ').charpoly = (signedAdjMatrix R σ).charpoly := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  exact charpoly_signedAdjMatrix_switchSet R σ U

/-- Switching preserves the characteristic polynomial of the signed Laplacian matrix `L_Σ`. -/
theorem charpoly_signedLapMatrix_switchSet (R : Type*) [CommRing R] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (U : Finset V) :
    (signedLapMatrix R (SimpleGraph.switchSet σ U)).charpoly = (signedLapMatrix R σ).charpoly := by
  rw [signedLapMatrix_switchSet, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
    switchingMatrix_mul_self, Matrix.mul_one]

/-- Switching-equivalent signatures have equal signed Laplacian characteristic polynomials. -/
theorem IsSwitchingEquiv.charpoly_signedLapMatrix_eq (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ σ' : G.EdgeLabeling ℤˣ}
    (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    (signedLapMatrix R σ').charpoly = (signedLapMatrix R σ).charpoly := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  exact charpoly_signedLapMatrix_switchSet R σ U

end LaplacianSwitching

/-! ### 2. Switching Isomorphisms and Monomial-Matrix Similarity -/

section SwitchingIsomorphisms

variable {V W U : Type*}

/-- A *switching isomorphism* between signed graphs `(G, σ)` and `(H, τ)`, consisting of an
isomorphism `toIso : G ≃g H` of underlying graphs together with a finite vertex-switching set
relating `σ` to the pullback of `τ` along `toIso`. -/
@[ext]
structure SwitchingIso {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G.EdgeLabeling ℤˣ) (τ : H.EdgeLabeling ℤˣ) where
  /-- The underlying graph isomorphism `G ≃g H`. -/
  toIso : G ≃g H
  /-- Existence of a finite switching set equating `σ` with the pullback of `τ`. -/
  exists_switchSet : ∃ S : Finset V, SimpleGraph.switchSet σ S = τ.pullback toIso.toHom

/-- Every signed graph isomorphism induces a switching isomorphism. -/
def SignedIso.toSwitchingIso {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ) :
    SwitchingIso σ τ where
  toIso := φ.toIso
  exists_switchSet := ⟨∅, by
    classical
    refine EdgeLabeling.ext_get fun u v h ↦ ?_
    rw [SimpleGraph.switchSet_get]
    simp [(φ.map_sign h).symm]⟩

/-- Identity switching isomorphism on `(G, σ)`. -/
def SwitchingIso.refl {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : SwitchingIso σ σ :=
  SignedIso.toSwitchingIso (SignedIso.refl σ)

/-- Inverse of a switching isomorphism. -/
def SwitchingIso.symm {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    SwitchingIso τ σ where
  toIso := φ.toIso.symm
  exists_switchSet := by
    classical
    obtain ⟨S, hS⟩ := φ.exists_switchSet
    refine ⟨S.map φ.toIso.toEquiv.toEmbedding, EdgeLabeling.ext_get fun w₁ w₂ hw ↦ ?_⟩
    have huv : G.Adj (φ.toIso.symm w₁) (φ.toIso.symm w₂) := φ.toIso.symm.map_rel_iff.mpr hw
    have hτ : τ.get w₁ w₂ hw =
        (SimpleGraph.switchSet σ S).get (φ.toIso.symm w₁) (φ.toIso.symm w₂) huv := by
      have h' := congrArg (fun ρ : G.EdgeLabeling ℤˣ ↦
        ρ.get (φ.toIso.symm w₁) (φ.toIso.symm w₂) huv) hS
      refine Eq.trans ?_ h'.symm
      change τ.get w₁ w₂ hw = τ.get (φ.toIso (φ.toIso.symm w₁)) (φ.toIso (φ.toIso.symm w₂)) _
      simp [RelIso.apply_symm_apply]
    change (SimpleGraph.switchSet τ (S.map φ.toIso.toEquiv.toEmbedding)).get w₁ w₂ hw =
      σ.get (φ.toIso.symm w₁) (φ.toIso.symm w₂) huv
    rw [SimpleGraph.switchSet_get, hτ, SimpleGraph.switchSet_get]
    have hmem : ∀ z : W, z ∈ S.map φ.toIso.toEquiv.toEmbedding ↔ φ.toIso.symm z ∈ S := by
      intro z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨v, hv, hvz⟩ ↦ hvz ▸ by simp [hv],
        fun hz ↦ ⟨φ.toIso.symm z, hz, φ.toIso.apply_symm_apply z⟩⟩
    simp only [hmem w₁, hmem w₂]
    split_ifs <;> simp

/-- Composition of switching isomorphisms. -/
def SwitchingIso.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} {υ : K.EdgeLabeling ℤˣ}
    (φ : SwitchingIso σ τ) (ψ : SwitchingIso τ υ) : SwitchingIso σ υ where
  toIso := φ.toIso.trans ψ.toIso
  exists_switchSet := by
    classical
    obtain ⟨S₁, hS₁⟩ := φ.exists_switchSet
    obtain ⟨S₂, hS₂⟩ := ψ.exists_switchSet
    let S₂' : Finset V := S₂.map φ.toIso.symm.toEquiv.toEmbedding
    refine ⟨symmDiff S₁ S₂', EdgeLabeling.ext_get fun u v huv ↦ ?_⟩
    have huv_H : H.Adj (φ.toIso u) (φ.toIso v) := φ.toIso.map_rel_iff.mpr huv
    have h1 := congrArg (fun ρ : G.EdgeLabeling ℤˣ ↦ ρ.get u v huv) hS₁
    have h2 := congrArg (fun ρ : H.EdgeLabeling ℤˣ ↦ ρ.get (φ.toIso u) (φ.toIso v) huv_H) hS₂
    change (SimpleGraph.switchSet σ S₁).get u v huv =
        τ.get (φ.toIso u) (φ.toIso v) huv_H at h1
    change (SimpleGraph.switchSet τ S₂).get (φ.toIso u) (φ.toIso v) huv_H =
        υ.get (ψ.toIso (φ.toIso u)) (ψ.toIso (φ.toIso v)) _ at h2
    rw [SimpleGraph.switchSet_get] at h1 h2 ⊢
    have hmem : ∀ z : V, z ∈ S₂' ↔ φ.toIso z ∈ S₂ := by
      intro z
      simp only [S₂', Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by simp [hw],
        fun hz ↦ ⟨φ.toIso z, hz, φ.toIso.symm_apply_apply z⟩⟩
    change _ = υ.get (ψ.toIso (φ.toIso u)) (ψ.toIso (φ.toIso v)) _
    rw [← h2, ← h1]
    simp only [Finset.mem_symmDiff, hmem]
    by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁ <;>
      by_cases hu2 : φ.toIso u ∈ S₂ <;> by_cases hv2 : φ.toIso v ∈ S₂ <;>
      simp [hu1, hv1, hu2, hv2]

private noncomputable def SwitchingIso.switchedSignedIso {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    Σ S : Finset V, SignedIso (SimpleGraph.switchSet σ S) τ :=
  let S := φ.exists_switchSet.choose
  ⟨S, { toIso := φ.toIso
        map_sign := fun u v h ↦ by
          have heq := congrArg (fun ρ : G.EdgeLabeling ℤˣ ↦ ρ.get u v h)
            φ.exists_switchSet.choose_spec
          exact heq.symm }⟩

/-- Switching-isomorphic signed graphs have the same balance state. -/
theorem SwitchingIso.isBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    SimpleGraph.IsBalanced σ ↔ SimpleGraph.IsBalanced τ := by
  let p := φ.switchedSignedIso
  exact (SimpleGraph.isBalanced_switchSet_iff σ p.1).symm.trans p.2.isBalanced_iff

/-- Switching-isomorphic signed graphs have the same antibalance state. -/
theorem SwitchingIso.isAntibalanced_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    IsAntibalanced σ ↔ IsAntibalanced τ :=
  (SwitchingIso.isBalanced_iff {
    toIso := φ.toIso
    exists_switchSet := by
      obtain ⟨S, hS⟩ := φ.exists_switchSet
      refine ⟨S, EdgeLabeling.ext_get fun u v h ↦ ?_⟩
      have heq := congrArg (fun ρ : G.EdgeLabeling ℤˣ ↦ ρ.get u v h) hS
      rw [switchSet_negSignature, negSignature_get]
      change -(SimpleGraph.switchSet σ S).get u v h = -τ.get (φ.toIso u) (φ.toIso v) _
      rw [heq]; rfl })

/-- Switching-isomorphic finite signed graphs have equal frustration index. -/
theorem SwitchingIso.frustrationIndex_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    frustrationIndex σ = frustrationIndex τ := by
  classical
  let p := φ.switchedSignedIso
  have hsw : SimpleGraph.IsSwitchingEquiv σ (SimpleGraph.switchSet σ p.1) :=
    SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr ⟨p.1, rfl⟩
  exact (IsSwitchingEquiv.frustrationIndex_eq hsw).trans p.2.frustrationIndex_eq

/-- Switching-isomorphic finite signed graphs have equal frustration number. -/
theorem SwitchingIso.frustrationNum_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    frustrationNum σ = frustrationNum τ := by
  classical
  let p := φ.switchedSignedIso
  have hsw : SimpleGraph.IsSwitchingEquiv σ (SimpleGraph.switchSet σ p.1) :=
    SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr ⟨p.1, rfl⟩
  exact (IsSwitchingEquiv.frustrationNum_eq hsw).trans p.2.frustrationNum_eq

private lemma permMatrix_mul_transpose_eq_one [Fintype W] [DecidableEq V] [DecidableEq W]
    (R : Type*) [Semiring R] (f : V ≃ W) :
    let P : Matrix V W R := f.toPEquiv.toMatrix
    P * Pᵀ = 1 := by
  intro P
  rw [show P = f.toPEquiv.toMatrix from rfl, PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  change f.toPEquiv.toMatrix j (f i) = (1 : Matrix V V R) i j
  simp [Matrix.one_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma degree_symm_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (w : W) : G.degree (φ.symm w) = H.degree w := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ φ v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ φ.injective h)
    (fun w' hw' ↦ ⟨φ.symm w', ?_, φ.apply_symm_apply w'⟩)
  · rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    simpa [RelIso.apply_symm_apply] using φ.map_rel_iff.mpr hv
  · rw [SimpleGraph.mem_neighborFinset] at hw' ⊢
    exact φ.symm.map_rel_iff.mpr hw'

/-- A switching isomorphism `φ : SwitchingIso σ τ` induces signed-permutation conjugation
$A_\tau = (PS)^\intercal A_\sigma (PS)$ for the signed adjacency matrix. -/
theorem SwitchingIso.exists_perm_switchingMatrix_signedAdjMatrix (R : Type*) [CommRing R]
    [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    ∃ s : W → ℤˣ,
      let P : Matrix V W R := φ.toIso.toEquiv.toPEquiv.toMatrix
      let S : Matrix W W R := switchingMatrix R s
      signedAdjMatrix R τ = (P * S)ᵀ * signedAdjMatrix R σ * (P * S) := by
  classical
  obtain ⟨U, hU⟩ := φ.exists_switchSet
  refine ⟨fun w ↦ switchSetSign U (φ.toIso.symm w), ?_⟩
  dsimp only
  set P : Matrix V W R := φ.toIso.toEquiv.toPEquiv.toMatrix
  set S : Matrix W W R := switchingMatrix R (fun w ↦ switchSetSign U (φ.toIso.symm w))
  have hP_sub : Pᵀ * signedAdjMatrix R σ * P =
      (signedAdjMatrix R σ).submatrix φ.toIso.symm φ.toIso.symm := by
    rw [Matrix.mul_assoc, PEquiv.mul_toMatrix_toPEquiv, ← PEquiv.toMatrix_symm,
      ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul]
    rfl
  have hassoc : (P * S)ᵀ * signedAdjMatrix R σ * (P * S) =
      S * (Pᵀ * signedAdjMatrix R σ * P) * S := by
    rw [Matrix.transpose_mul, transpose_switchingMatrix]
    simp only [Matrix.mul_assoc]
    rfl
  rw [hassoc, hP_sub]
  dsimp only [S]
  rw [switchingMatrix_def]
  ext w₁ w₂
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.submatrix_apply, signedAdjMatrix_apply]
  by_cases hw : H.Adj w₁ w₂
  · have huv : G.Adj (φ.toIso.symm w₁) (φ.toIso.symm w₂) := φ.toIso.symm.map_rel_iff.mpr hw
    have hget := congrArg (fun ρ : G.EdgeLabeling ℤˣ ↦
      ρ.get (φ.toIso.symm w₁) (φ.toIso.symm w₂) huv) hU
    change (SimpleGraph.switchSet σ U).get (φ.toIso.symm w₁) (φ.toIso.symm w₂) huv =
        τ.get (φ.toIso (φ.toIso.symm w₁)) (φ.toIso (φ.toIso.symm w₂)) _ at hget
    simp only [RelIso.apply_symm_apply] at hget
    rw [SimpleGraph.switchSet_get] at hget
    simp only [hw, huv, ↓reduceDIte, switchSetSign_apply]
    by_cases h1 : φ.toIso.symm w₁ ∈ U <;> by_cases h2 : φ.toIso.symm w₂ ∈ U <;>
      simp [h1, h2] at hget ⊢ <;> norm_cast <;> simp [hget]
  · have huv : ¬ G.Adj (φ.toIso.symm w₁) (φ.toIso.symm w₂) :=
      fun h ↦ hw (φ.toIso.symm.map_rel_iff.mp h)
    simp [hw, huv]

/-- A switching isomorphism `φ : SwitchingIso σ τ` induces signed-permutation conjugation
$L_\tau = (PS)^\intercal L_\sigma (PS)$ for the signed Laplacian matrix. -/
theorem SwitchingIso.exists_perm_switchingMatrix_signedLapMatrix (R : Type*) [CommRing R]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    ∃ s : W → ℤˣ,
      let P : Matrix V W R := φ.toIso.toEquiv.toPEquiv.toMatrix
      let S : Matrix W W R := switchingMatrix R s
      signedLapMatrix R τ = (P * S)ᵀ * signedLapMatrix R σ * (P * S) := by
  obtain ⟨s, hs⟩ := φ.exists_perm_switchingMatrix_signedAdjMatrix R
  refine ⟨s, ?_⟩
  dsimp only at hs ⊢
  set P : Matrix V W R := φ.toIso.toEquiv.toPEquiv.toMatrix
  set S : Matrix W W R := switchingMatrix R s
  have hdeg : (P * S)ᵀ * G.degMatrix R * (P * S) = H.degMatrix R := by
    have hP_sub : Pᵀ * G.degMatrix R * P = H.degMatrix R := by
      rw [Matrix.mul_assoc, PEquiv.mul_toMatrix_toPEquiv, ← PEquiv.toMatrix_symm,
        ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul]
      ext w₁ w₂
      simp only [Matrix.submatrix_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply]
      by_cases hw : w₁ = w₂
      · subst hw
        simp only [id_eq, ↓reduceIte]
        exact congrArg (Nat.cast : ℕ → R) (degree_symm_eq_of_iso φ.toIso w₁)
      · simp [hw]
    have hassoc : (P * S)ᵀ * G.degMatrix R * (P * S) =
        S * (Pᵀ * G.degMatrix R * P) * S := by
      rw [Matrix.transpose_mul, transpose_switchingMatrix]
      simp only [Matrix.mul_assoc]
      rfl
    rw [hassoc, hP_sub]
    dsimp only [S]
    rw [switchingMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext w
    rcases Int.units_eq_one_or (s w) with hw | hw <;> simp [hw]
  rw [signedLapMatrix_def, hs, signedLapMatrix_def, Matrix.mul_sub, Matrix.sub_mul, hdeg]

/-- Switching-isomorphic finite signed graphs have equal signed adjacency characteristic
polynomials. -/
theorem SwitchingIso.charpoly_signedAdjMatrix_eq (R : Type*) [CommRing R]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    (signedAdjMatrix R τ).charpoly = (signedAdjMatrix R σ).charpoly := by
  classical
  let p := φ.switchedSignedIso
  have hre : signedAdjMatrix R τ =
      (signedAdjMatrix R (SimpleGraph.switchSet σ p.1)).reindex
        φ.toIso.toEquiv φ.toIso.toEquiv := by
    ext w₁ w₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, signedAdjMatrix_apply]
    by_cases hw : H.Adj w₁ w₂
    · have huv : G.Adj (φ.toIso.toEquiv.symm w₁) (φ.toIso.toEquiv.symm w₂) :=
        φ.toIso.symm.map_rel_iff.mpr hw
      rw [dite_eq_left hw, dite_eq_left huv]
      have heq : τ.get (φ.toIso (φ.toIso.symm w₁)) (φ.toIso (φ.toIso.symm w₂))
          (φ.toIso.map_rel_iff.mpr huv) =
          (SimpleGraph.switchSet σ p.1).get (φ.toIso.toEquiv.symm w₁)
            (φ.toIso.toEquiv.symm w₂) huv := p.2.map_sign huv
      simp only [RelIso.apply_symm_apply] at heq
      exact congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) heq
    · have huv : ¬ G.Adj (φ.toIso.toEquiv.symm w₁) (φ.toIso.toEquiv.symm w₂) :=
        fun h ↦ hw (φ.toIso.symm.map_rel_iff.mp h)
      rw [dite_eq_right hw, dite_eq_right huv]
  rw [hre, Matrix.charpoly_reindex, charpoly_signedAdjMatrix_switchSet]

/-- Switching-isomorphic finite signed graphs have equal signed Laplacian characteristic
polynomials. -/
theorem SwitchingIso.charpoly_signedLapMatrix_eq (R : Type*) [CommRing R]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SwitchingIso σ τ) :
    (signedLapMatrix R τ).charpoly = (signedLapMatrix R σ).charpoly := by
  classical
  let p := φ.switchedSignedIso
  have hre : signedLapMatrix R τ =
      (signedLapMatrix R (SimpleGraph.switchSet σ p.1)).reindex
        φ.toIso.toEquiv φ.toIso.toEquiv := by
    ext w₁ w₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, signedLapMatrix_def,
      Matrix.sub_apply]
    have hdeg : H.degMatrix R w₁ w₂ =
        G.degMatrix R (φ.toIso.toEquiv.symm w₁) (φ.toIso.toEquiv.symm w₂) := by
      simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply]
      by_cases hw : w₁ = w₂
      · subst hw
        simp only [↓reduceIte]
        exact (congrArg (Nat.cast : ℕ → R) (degree_symm_eq_of_iso φ.toIso w₁)).symm
      · simp [hw]
    have hadj_mat : signedAdjMatrix R τ w₁ w₂ =
        signedAdjMatrix R (SimpleGraph.switchSet σ p.1)
          (φ.toIso.toEquiv.symm w₁) (φ.toIso.toEquiv.symm w₂) := by
      simp only [signedAdjMatrix_apply]
      by_cases hw : H.Adj w₁ w₂
      · have huv : G.Adj (φ.toIso.toEquiv.symm w₁) (φ.toIso.toEquiv.symm w₂) :=
          φ.toIso.symm.map_rel_iff.mpr hw
        rw [dite_eq_left hw, dite_eq_left huv]
        have heq : τ.get (φ.toIso (φ.toIso.symm w₁)) (φ.toIso (φ.toIso.symm w₂))
            (φ.toIso.map_rel_iff.mpr huv) =
            (SimpleGraph.switchSet σ p.1).get (φ.toIso.toEquiv.symm w₁)
              (φ.toIso.toEquiv.symm w₂) huv := p.2.map_sign huv
        simp only [RelIso.apply_symm_apply] at heq
        exact congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) heq
      · have huv : ¬ G.Adj (φ.toIso.toEquiv.symm w₁) (φ.toIso.toEquiv.symm w₂) :=
          fun h ↦ hw (φ.toIso.symm.map_rel_iff.mp h)
        rw [dite_eq_right hw, dite_eq_right huv]
    exact congrArg₂ Sub.sub hdeg hadj_mat
  rw [hre, Matrix.charpoly_reindex, charpoly_signedLapMatrix_switchSet]

/-- Over `ℝ`, two finite signed graphs on the same vertex type `V` are switching isomorphic if
and only if there exist a permutation `p` and a switching sign `s` such that
$A_\tau = (PS)^{-1} A_\sigma (PS)$. -/
theorem switchingIso_iff_exists_perm_switchingMatrix [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : G.EdgeLabeling ℤˣ) (τ : H.EdgeLabeling ℤˣ) :
    Nonempty (SwitchingIso σ τ) ↔
      ∃ (p : Equiv.Perm V) (s : V → ℤˣ),
        let P : Matrix V V ℝ := p.toPEquiv.toMatrix
        let S : Matrix V V ℝ := switchingMatrix ℝ s
        signedAdjMatrix ℝ τ = (P * S)⁻¹ * signedAdjMatrix ℝ σ * (P * S) := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨s, hs⟩ := φ.exists_perm_switchingMatrix_signedAdjMatrix ℝ
    refine ⟨φ.toIso.toEquiv, s, ?_⟩
    dsimp only at hs ⊢
    set P : Matrix V V ℝ := φ.toIso.toEquiv.toPEquiv.toMatrix
    set S : Matrix V V ℝ := switchingMatrix ℝ s
    have hQ : (P * S) * (P * S)ᵀ = 1 := by
      rw [Matrix.transpose_mul, transpose_switchingMatrix, Matrix.mul_assoc,
        ← Matrix.mul_assoc S S (Pᵀ), switchingMatrix_mul_self, Matrix.one_mul,
        permMatrix_mul_transpose_eq_one ℝ φ.toIso.toEquiv]
    rw [Matrix.inv_eq_right_inv hQ]
    exact hs
  · rintro ⟨p, s, hmat⟩
    dsimp only at hmat
    set P : Matrix V V ℝ := p.toPEquiv.toMatrix
    set S : Matrix V V ℝ := switchingMatrix ℝ s
    have hQ : (P * S) * (P * S)ᵀ = 1 := by
      rw [Matrix.transpose_mul, transpose_switchingMatrix, Matrix.mul_assoc,
        ← Matrix.mul_assoc S S (Pᵀ), switchingMatrix_mul_self, Matrix.one_mul,
        permMatrix_mul_transpose_eq_one ℝ p]
    have hP_sub : Pᵀ * signedAdjMatrix ℝ σ * P =
        (signedAdjMatrix ℝ σ).submatrix p.symm p.symm := by
      rw [Matrix.mul_assoc, PEquiv.mul_toMatrix_toPEquiv, ← PEquiv.toMatrix_symm,
        ← Equiv.toPEquiv_symm, PEquiv.toMatrix_toPEquiv_mul]
      rfl
    have hconj : signedAdjMatrix ℝ τ =
        S * ((signedAdjMatrix ℝ σ).submatrix p.symm p.symm) * S := by
      calc signedAdjMatrix ℝ τ
          = (P * S)⁻¹ * signedAdjMatrix ℝ σ * (P * S) := hmat
        _ = (P * S)ᵀ * signedAdjMatrix ℝ σ * (P * S) := by rw [Matrix.inv_eq_right_inv hQ]
        _ = S * (Pᵀ * signedAdjMatrix ℝ σ * P) * S := by
            rw [Matrix.transpose_mul, transpose_switchingMatrix]
            change S * Pᵀ * signedAdjMatrix ℝ σ * (P * S) = _
            simp only [Matrix.mul_assoc]
        _ = S * ((signedAdjMatrix ℝ σ).submatrix p.symm p.symm) * S := by rw [hP_sub]
    have heq_entry : ∀ u v : V, signedAdjMatrix ℝ τ u v =
        ((s u : ℤ) : ℝ) * signedAdjMatrix ℝ σ (p.symm u) (p.symm v) * ((s v : ℤ) : ℝ) := by
      intro u v
      have h := congr_fun (congr_fun hconj u) v
      dsimp only [S] at h
      rw [switchingMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      exact h
    have hadj : ∀ u v : V, G.Adj u v ↔ H.Adj (p u) (p v) := by
      intro u v
      have h := heq_entry (p u) (p v)
      simp only [Equiv.symm_apply_apply, signedAdjMatrix_apply] at h
      constructor
      · intro huv
        by_contra nh
        simp only [nh, huv, ↓reduceDIte] at h
        have hnz : ((s (p u) : ℤ) : ℝ) * ((σ.get u v huv : ℤ) : ℝ) *
            ((s (p v) : ℤ) : ℝ) ≠ 0 := by
          rcases Int.units_eq_one_or (s (p u)) with h1 | h1 <;>
            rcases Int.units_eq_one_or (σ.get u v huv) with h2 | h2 <;>
            rcases Int.units_eq_one_or (s (p v)) with h3 | h3 <;> simp [h1, h2, h3]
        exact hnz h.symm
      · intro huv
        by_contra nh
        simp only [huv, nh, ↓reduceDIte, mul_zero, zero_mul] at h
        have hnz : ((τ.get (p u) (p v) huv : ℤ) : ℝ) ≠ 0 := by
          rcases Int.units_eq_one_or (τ.get (p u) (p v) huv) with h1 | h1 <;> simp [h1]
        exact hnz h
    let iso : G ≃g H := { toEquiv := p, map_rel_iff' := fun {a b} ↦ (hadj a b).symm }
    let S_U : Finset V := Finset.univ.filter fun v ↦ s (p v) = -1
    refine ⟨{
      toIso := iso
      exists_switchSet := ⟨S_U, EdgeLabeling.ext_get fun u v huv ↦ ?_⟩
    }⟩
    have h := heq_entry (p u) (p v)
    have huv' : H.Adj (p u) (p v) := (hadj u v).mp huv
    simp only [Equiv.symm_apply_apply, signedAdjMatrix_apply, huv, huv', ↓reduceDIte] at h
    change (SimpleGraph.switchSet σ S_U).get u v huv = τ.get (p u) (p v) _
    rw [SimpleGraph.switchSet_get]
    apply Units.ext
    apply Int.cast_injective (α := ℝ)
    rw [h]
    have hsu : s (p u) = if u ∈ S_U then -1 else 1 := by
      rcases Int.units_eq_one_or (s (p u)) with hu | hu <;> simp [S_U, hu]
    have hsv : s (p v) = if v ∈ S_U then -1 else 1 := by
      rcases Int.units_eq_one_or (s (p v)) with hv | hv <;> simp [S_U, hv]
    by_cases hu : u ∈ S_U <;> by_cases hv : v ∈ S_U <;>
      simp [hu, hv, hsu, hsv]

end SwitchingIsomorphisms

end Papers.arxiv_1908_02001
