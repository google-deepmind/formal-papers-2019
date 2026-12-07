module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Gromov, Amit Sever, "The
   Holographic Fishchain", arXiv:1903.10508 (v3), https://arxiv.org/abs/1903.10508, DOI:
   https://doi.org/10.1103/PhysRevLett.123.081602. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_10508.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Conformal Cross-Ratio Count for `2J` Points in `ℝ⁴`

Exact `so(1,5)` Lie algebra dimension `dim so(1,5) = 15`, infinitesimal conformal ray stabilizers
for `J = 2` (4 points in `ℝ⁴`, `SO(2)` stabilizer of dimension `1`) and generic `2J`-point null
configurations for `J > 2` (trivial stabilizer of dimension `0`), and the resulting independent
conformal cross-ratio counts `2` (`J = 2`) and `8J - 15` (`J > 2`) (`main.tex:299`) for Gromov
and Sever's holographic fishchain (`arXiv:1903.10508v3`). All results use standard Lean axioms
only.

## Main declarations

* `Papers.arxiv_1903_10508.so15Submodule`,
  `Papers.arxiv_1903_10508.finrank_so15Submodule`:
  Lorentz Lie algebra `so(1,5)` and its dimension `15`.
* `Papers.arxiv_1903_10508.so15RayStabilizer`,
  `Papers.arxiv_1903_10508.fourPointRays`,
  `Papers.arxiv_1903_10508.sixPointRays`,
  `Papers.arxiv_1903_10508.twoJPointRays`,
  `Papers.arxiv_1903_10508.finrank_so15RayStabilizer_fourPointRays`,
  `Papers.arxiv_1903_10508.so15RayStabilizer_eq_bot_of_contains_sixPointRays`,
  `Papers.arxiv_1903_10508.finrank_so15RayStabilizer_twoJPointRays`:
  4-point `SO(2)` stabilizer (`dim = 1`) and generic `2J`-point trivial stabilizer (`dim = 0`).
* `Papers.arxiv_1903_10508.crossRatioCount_eq_two`,
  `Papers.arxiv_1903_10508.crossRatioCount_of_gt_two_of_contains`,
  `Papers.arxiv_1903_10508.crossRatioCount_of_gt_two`:
  conformal cross-ratio counts `2` (`J = 2`) and `8J - 15` (`J > 2`) (`main.tex:299`).

## Source correspondence

* `main.tex:299`: independent conformal cross-ratio count (`2` for `J = 2`, `8J - 15` for `J > 2`)
-/

public section

namespace Papers.arxiv_1903_10508

open Matrix

/-! ### Conformal cross-ratio count for `2J` points in `ℝ⁴` (`main.tex:299`) -/

/-- The Lorentz Lie algebra `so(1,5) = { A ∈ M₆(ℝ) | Aᵀ η + η A = 0 }`. -/
def so15Submodule : Submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ) where
  carrier := { A | Aᵀ * eta6 + eta6 * A = 0 }
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * eta6 + eta6 * (A + B) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc Aᵀ * eta6 + Bᵀ * eta6 + (eta6 * A + eta6 * B)
        = (Aᵀ * eta6 + eta6 * A) + (Bᵀ * eta6 + eta6 * B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ * eta6 + eta6 * (c • A) = 0
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hA, smul_zero]

lemma mem_so15Submodule_iff (A : Matrix (Fin 6) (Fin 6) ℝ) :
    A ∈ so15Submodule ↔ Aᵀ * eta6 + eta6 * A = 0 := Iff.rfl

private lemma eta6_transpose : eta6ᵀ = eta6 := by rw [eta6_def, Matrix.diagonal_transpose]

private lemma mem_so15Submodule_iff_skew (A : Matrix (Fin 6) (Fin 6) ℝ) :
    A ∈ so15Submodule ↔ (eta6 * A)ᵀ = -(eta6 * A) := by
  rw [mem_so15Submodule_iff, Matrix.transpose_mul, eta6_transpose, eq_neg_iff_add_eq_zero]

private abbrev strictUpperFin6 : Type := { p : Fin 6 × Fin 6 // p.1 < p.2 }

private lemma card_strictUpperFin6 : Fintype.card strictUpperFin6 = 15 := by decide

private def so15EquivStrictUpper : so15Submodule ≃ₗ[ℝ] (strictUpperFin6 → ℝ) where
  toFun A p := (eta6 * A.1) p.1.1 p.1.2
  map_add' A B := by ext p; simp [mul_add]
  map_smul' c A := by ext p; simp
  invFun f :=
    ⟨eta6 * Matrix.of fun i j ↦
      if h : i < j then f ⟨(i, j), h⟩
      else if h' : j < i then -f ⟨(j, i), h'⟩
      else 0, by
      rw [mem_so15Submodule_iff_skew, ← Matrix.mul_assoc, eta6_sq, one_mul]
      ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_gt hij]
      · simp
      · simp [hji, not_lt_of_gt hji]⟩
  left_inv A := by
    apply Subtype.ext
    have hskew : (eta6 * A.1)ᵀ = -(eta6 * A.1) := (mem_so15Submodule_iff_skew A.1).mp A.2
    have hmul : eta6 * (eta6 * A.1) = A.1 := by rw [← Matrix.mul_assoc, eta6_sq, one_mul]
    change eta6 * Matrix.of _ = A.1
    rw [← hmul]; congr 1; ext a b
    simp only [Matrix.of_apply]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [hab]
    · have hdiag : (eta6 * A.1) a a = -(eta6 * A.1) a a := by
        simpa [Matrix.transpose_apply] using congrArg (fun M ↦ M a a) hskew
      simp; linarith
    · have hswap : (eta6 * A.1) a b = -(eta6 * A.1) b a := by
        simpa [Matrix.transpose_apply] using congrArg (fun M ↦ M b a) hskew
      simp [not_lt_of_gt hba, hba, hswap]
  right_inv f := by ext ⟨⟨i, j⟩, hij⟩; simp [← Matrix.mul_assoc, eta6_sq, hij]

/-- Exact Lie algebra dimension `dim so(1,5) = 15` (`main.tex:299`). -/
theorem finrank_so15Submodule : Module.finrank ℝ so15Submodule = 15 := by
  rw [so15EquivStrictUpper.finrank_eq, Module.finrank_fintype_fun_eq_card, card_strictUpperFin6]

/-- Infinitesimal `so(1,5)` stabilizer of a tuple of projective null rays in `ℝ^{1,5}`:
`A ∈ so(1,5)` preserves the ray `[X_k]` iff `A X_k` is proportional to `X_k`. -/
def so15RayStabilizer {n : ℕ} (rays : Fin n → (Fin 6 → ℝ)) : Submodule ℝ so15Submodule where
  carrier := { A | ∀ k : Fin n, ∃ c : ℝ, A.1.mulVec (rays k) = c • rays k }
  add_mem' {A B} hA hB k := by
    rcases hA k with ⟨c₁, hc₁⟩; rcases hB k with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by
      change (A.1 + B.1).mulVec (rays k) = (c₁ + c₂) • rays k
      rw [Matrix.add_mulVec, hc₁, hc₂, add_smul]⟩
  zero_mem' k := ⟨0, by simp⟩
  smul_mem' r {A} hA k := by
    rcases hA k with ⟨c, hc⟩
    exact ⟨r * c, by
      change (r • A.1).mulVec (rays k) = (r * c) • rays k
      rw [Matrix.smul_mulVec, hc, smul_smul]⟩

/-- Four standard projective null rays in `ℝ^{1,5}` (`0, ∞, e₁, e₂` in `ℝ⁴`). -/
def fourPointRays : Fin 4 → (Fin 6 → ℝ) :=
  ![![1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0]]

/-- Six standard projective null rays in `ℝ^{1,5}` in general position (`J = 3`). -/
def sixPointRays : Fin 6 → (Fin 6 → ℝ) :=
  ![![1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]

/-- Canonical tuple of `2J` projective null rays in `ℝ^{1,5}` in general position for `J > 2`,
extending `sixPointRays` on its first 6 coordinates (`main.tex:299`). -/
def twoJPointRays (J : ℕ) : Fin (2 * J) → (Fin 6 → ℝ) :=
  fun k ↦ if h : k.1 < 6 then sixPointRays ⟨k.1, h⟩ else ![1, 1, 0, 0, 0, 0]

lemma fourPointRays_null (k : Fin 4) :
    dotProduct (fourPointRays k) (eta6.mulVec (fourPointRays k)) = 0 := by
  fin_cases k <;> simp [fourPointRays, eta6_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

lemma sixPointRays_null (k : Fin 6) :
    dotProduct (sixPointRays k) (eta6.mulVec (sixPointRays k)) = 0 := by
  fin_cases k <;> simp [sixPointRays, eta6_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

lemma twoJPointRays_null (J : ℕ) (k : Fin (2 * J)) :
    dotProduct (twoJPointRays J k) (eta6.mulVec (twoJPointRays J k)) = 0 := by
  unfold twoJPointRays
  split_ifs with h
  · exact sixPointRays_null ⟨k.1, h⟩
  · simp [eta6_def, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma so15_entry_rel {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : A ∈ so15Submodule)
    (i j : Fin 6) : eta6 i i * A i j + eta6 j j * A j i = 0 := by
  have h := congrArg (fun M ↦ M j i) ((mem_so15Submodule_iff A).mp hA)
  rw [eta6_def] at h ⊢
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Matrix.diagonal_apply] at h
  have h1 : ∑ x : Fin 6, A x j * (if x = i then (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℝ) x else 0) =
      A i j * (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℝ) i := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have h2 : ∑ x : Fin 6, (if j = x then (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℝ) j else 0) * A x i =
      (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℝ) j * A j i := by
    rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  rw [h1, h2] at h; simp only [Matrix.diagonal_apply_eq]; linarith

private lemma so15_fourPointRays_entries {A : so15Submodule}
    (hA : A ∈ so15RayStabilizer fourPointRays) :
    ∀ i j : Fin 6, (i, j) ≠ (4, 5) → (i, j) ≠ (5, 4) → A.1 i j = 0 := by
  have hrel := so15_entry_rel A.2
  have hdiag : ∀ i : Fin 6, A.1 i i = 0 := fun i ↦ by
    have hi := hrel i i
    fin_cases i <;> simp [eta6_def] at hi ⊢ <;> linarith
  rcases hA 0 with ⟨c0, hc0⟩; rcases hA 1 with ⟨c1, hc1⟩
  rcases hA 2 with ⟨c2, hc2⟩; rcases hA 3 with ⟨c3, hc3⟩
  have e0 : ∀ i : Fin 6, A.1 i 0 - A.1 i 1 = c0 * fourPointRays 0 i := fun i ↦ by
    simpa [fourPointRays, Matrix.mulVec, dotProduct, Fin.sum_univ_six, sub_eq_add_neg] using
      congrArg (fun v ↦ v i) hc0
  have e1 : ∀ i : Fin 6, A.1 i 0 + A.1 i 1 = c1 * fourPointRays 1 i := fun i ↦ by
    simpa [fourPointRays, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using
      congrArg (fun v ↦ v i) hc1
  have e2 : ∀ i : Fin 6, A.1 i 0 + A.1 i 2 = c2 * fourPointRays 2 i := fun i ↦ by
    simpa [fourPointRays, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using
      congrArg (fun v ↦ v i) hc2
  have e3 : ∀ i : Fin 6, A.1 i 0 + A.1 i 3 = c3 * fourPointRays 3 i := fun i ↦ by
    simpa [fourPointRays, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using
      congrArg (fun v ↦ v i) hc3
  have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2
  have h33 := hdiag 3; have h44 := hdiag 4; have h55 := hdiag 5
  have r01 := hrel 0 1; have r02 := hrel 0 2; have r03 := hrel 0 3
  have r04 := hrel 0 4; have r05 := hrel 0 5
  have r12 := hrel 1 2; have r13 := hrel 1 3; have r14 := hrel 1 4; have r15 := hrel 1 5
  have r23 := hrel 2 3; have r24 := hrel 2 4; have r25 := hrel 2 5
  have r34 := hrel 3 4; have r35 := hrel 3 5
  simp [eta6_def] at r01 r02 r03 r04 r05 r12 r13 r14 r15 r23 r24 r25 r34 r35
  have e00 := e0 0; have e01 := e0 1; have e02 := e0 2; have e03 := e0 3
  have e04 := e0 4; have e05 := e0 5; have e10 := e1 0; have e11 := e1 1
  have e12 := e1 2; have e13 := e1 3; have e14 := e1 4; have e15 := e1 5
  have e20 := e2 0; have e21 := e2 1; have e22 := e2 2; have e23 := e2 3
  have e24 := e2 4; have e25 := e2 5; have e30 := e3 0; have e31 := e3 1
  have e32 := e3 2; have e33 := e3 3; have e34 := e3 4; have e35 := e3 5
  simp [fourPointRays] at e00 e01 e02 e03 e04 e05 e10 e11 e12 e13 e14 e15
  simp [fourPointRays] at e20 e21 e22 e23 e24 e25 e30 e31 e32 e33 e34 e35
  intro i j hij1 hij2
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij1 hij2 ⊢ <;>
    first | exact absurd rfl hij1 | exact absurd rfl hij2 | linarith

/-- For `J = 2` (4 points in `ℝ⁴`), the conformal stabilizer is `SO(2)` of dimension `1`
(`main.tex:299`). -/
theorem finrank_so15RayStabilizer_fourPointRays :
    Module.finrank ℝ (so15RayStabilizer fourPointRays) = 1 := by
  let rot45 : so15Submodule :=
    ⟨!![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0], by
      rw [mem_so15Submodule_iff, eta6_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six]⟩
  have hrot_mem : rot45 ∈ so15RayStabilizer fourPointRays := fun k ↦
    ⟨0, by
      ext i; fin_cases k <;> fin_cases i <;>
        simp [rot45, fourPointRays, Matrix.mulVec, dotProduct, Fin.sum_univ_six]⟩
  let eqv : so15RayStabilizer fourPointRays ≃ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A.1.1 4 5
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun θ ↦ ⟨θ • rot45, Submodule.smul_mem _ θ hrot_mem⟩
      left_inv := fun A ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i j
        have hzero := so15_fourPointRays_entries A.2 i j
        have r45 := so15_entry_rel A.1.2 4 5; simp [eta6_def] at r45
        change (A.1.1 4 5 • rot45.1) i j = A.1.1 i j
        by_cases h45 : (i, j) = (4, 5)
        · rcases Prod.mk.inj h45 with ⟨rfl, rfl⟩; simp [rot45]
        · by_cases h54 : (i, j) = (5, 4)
          · rcases Prod.mk.inj h54 with ⟨rfl, rfl⟩
            have hrot54 : rot45.1 5 4 = -1 := by simp [rot45]
            rw [Matrix.smul_apply, smul_eq_mul, hrot54]; linarith
          · have hrot0 : rot45.1 i j = 0 := by
              fin_cases i <;> fin_cases j <;>
                simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h45 h54 ⊢ <;>
                first | exact absurd trivial h45 | exact absurd trivial h54 | simp [rot45]
            rw [Matrix.smul_apply, smul_eq_mul, hrot0, mul_zero, hzero h45 h54]
      right_inv := fun θ ↦ by simp [rot45] }
  rw [eqv.finrank_eq, Module.finrank_self]

/-- Any tuple of `n` projective null rays containing the 6 general-position rays `sixPointRays`
has trivial infinitesimal conformal stabilizer (`dim = 0`, `main.tex:299`). -/
theorem so15RayStabilizer_eq_bot_of_contains_sixPointRays {n : ℕ}
    {rays : Fin n → (Fin 6 → ℝ)}
    (hcontains : ∀ k : Fin 6, ∃ j : Fin n, rays j = sixPointRays k) :
    so15RayStabilizer rays = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro A hA
  have h6 : ∀ k : Fin 6, ∃ c : ℝ, A.1.mulVec (sixPointRays k) = c • sixPointRays k := fun k ↦ by
    rcases hcontains k with ⟨j, hj⟩
    rw [← hj]; exact hA j
  have h4 : A ∈ so15RayStabilizer fourPointRays := fun k ↦ by
    fin_cases k
    · simpa [fourPointRays, sixPointRays] using h6 0
    · simpa [fourPointRays, sixPointRays] using h6 1
    · simpa [fourPointRays, sixPointRays] using h6 2
    · simpa [fourPointRays, sixPointRays] using h6 3
  have hzero := so15_fourPointRays_entries h4
  rcases h6 4 with ⟨c4, hc4⟩
  have e45 : A.1 5 0 + A.1 5 4 = 0 := by
    simpa [sixPointRays, Matrix.mulVec, dotProduct, Fin.sum_univ_six] using
      congrArg (fun v ↦ v 5) hc4
  have r45 := so15_entry_rel A.2 4 5; simp [eta6_def] at r45
  have h50 := hzero 5 0 (by decide) (by decide)
  apply Subtype.ext; ext i j
  change A.1 i j = 0
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact hzero _ _ (by decide) (by decide)
    | linarith

/-- For `J ≥ 3` (6 points in general position in `ℝ⁴`), the conformal stabilizer is trivial
(`dim = 0`, `main.tex:299`). -/
theorem finrank_so15RayStabilizer_sixPointRays :
    Module.finrank ℝ (so15RayStabilizer sixPointRays) = 0 := by
  rw [so15RayStabilizer_eq_bot_of_contains_sixPointRays (fun k ↦ ⟨k, rfl⟩), finrank_bot]

/-- For every `J > 2`, the canonical `2J`-point null configuration `twoJPointRays J` has trivial
infinitesimal conformal stabilizer (`dim = 0`, `main.tex:299`). -/
theorem finrank_so15RayStabilizer_twoJPointRays {J : ℕ} (hJ : 2 < J) :
    Module.finrank ℝ (so15RayStabilizer (twoJPointRays J)) = 0 := by
  have hbot : so15RayStabilizer (twoJPointRays J) = ⊥ :=
    so15RayStabilizer_eq_bot_of_contains_sixPointRays fun k ↦
      ⟨⟨k.1, by omega⟩, by simp [twoJPointRays, k.2]⟩
  rw [hbot, finrank_bot]

private lemma finrank_vec4 : Module.finrank ℝ Vec4 = 4 :=
  finrank_euclideanSpace_fin

/-- Independent conformal cross-ratio count for `J = 2` (4 points in `ℝ⁴`):
`4 · 4 - (15 - 1) = 2` (`main.tex:299`). -/
theorem crossRatioCount_eq_two :
    Module.finrank ℝ (Fin (2 * 2) → Vec4) -
      (Module.finrank ℝ so15Submodule -
        Module.finrank ℝ (so15RayStabilizer fourPointRays)) = 2 := by
  rw [Module.finrank_pi_fintype, finrank_so15Submodule, finrank_so15RayStabilizer_fourPointRays]
  simp only [finrank_vec4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Independent conformal cross-ratio count for any `2J`-point tuple (`J > 2`) in general position
(containing the 6 general-position null rays `sixPointRays`):
`4 · (2J) - (15 - 0) = 8J - 15` (`main.tex:299`). -/
theorem crossRatioCount_of_gt_two_of_contains {J : ℕ} (hJ : 2 < J)
    {rays : Fin (2 * J) → (Fin 6 → ℝ)}
    (hcontains : ∀ k : Fin 6, ∃ j : Fin (2 * J), rays j = sixPointRays k) :
    Module.finrank ℝ (Fin (2 * J) → Vec4) -
      (Module.finrank ℝ so15Submodule -
        Module.finrank ℝ (so15RayStabilizer rays)) = 8 * J - 15 := by
  rw [Module.finrank_pi_fintype, finrank_so15Submodule,
    so15RayStabilizer_eq_bot_of_contains_sixPointRays hcontains, finrank_bot]
  simp only [finrank_vec4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.sub_zero]
  omega

/-- Independent conformal cross-ratio count for `J > 2` on the canonical `2J`-point null
configuration `twoJPointRays J`: `4 · (2J) - (15 - 0) = 8J - 15` (`main.tex:299`). -/
theorem crossRatioCount_of_gt_two {J : ℕ} (hJ : 2 < J) :
    Module.finrank ℝ (Fin (2 * J) → Vec4) -
      (Module.finrank ℝ so15Submodule -
        Module.finrank ℝ (so15RayStabilizer (twoJPointRays J))) = 8 * J - 15 :=
  crossRatioCount_of_gt_two_of_contains hJ fun k ↦
    ⟨⟨k.1, by omega⟩, by simp [twoJPointRays, k.2]⟩

end Papers.arxiv_1903_10508
