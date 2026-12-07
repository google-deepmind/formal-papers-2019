module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Papers.arxiv_1904_06562.Operators

import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Local Isometry Invariance and Unitary Equivalence of Purifications

Bipartite purification infrastructure and local isometry invariance of the $\kappa$-quantum maximal
correlation from Yu Cao and Jianfeng Lu, *Tensorization of the strong data processing inequality for
quantum chi-square divergences* (`arXiv:1904.06562v2`, §4):

## Main declarations

- `partialTraceRight_kronConj`, `partialTraceLeft_kronConj`: partial traces of a bipartite state
  conjugated by a local product isometry `U ⊗ₖ V`.
- `max_corr_isometry_of_posSemidef`, `max_corr_isometry`: invariance of `kappaMaxCorr κ ρ` under
  local isometries `U ⊗ₖ V`.
- `canonicalPurification`, `canonicalPurification_def`, `canonicalPurification_eq`,
  `canonicalPurification_apply`, `canonicalPurification_pureVecDensity_eq_sum`: canonical
  purification $\lvert \psi_c \rangle = \sum_j \sqrt{s_j} \lvert s_j, s_j \rangle$ and its
  outer-product expansion.
- `partialTraceLeft_pureVecDensity_canonicalPurification`,
  `partialTraceRight_pureVecDensity_canonicalPurification`,
  `isDensityMatrix_pureVecDensity_canonicalPurification`: reduced marginals and density-matrix
  validity of `pureVecDensity (canonicalPurification σ)`.
- `purification_unitary_equiv_vec`, `purification_unitary_equiv`: unitary equivalence of all
  purifications of a positive definite state `σ` on `n × n`.

## Source correspondence

-  (`main.tex:1151–1181`):
  `partialTraceRight_kronConj`, `partialTraceLeft_kronConj`, `max_corr_isometry_of_posSemidef`,
  `max_corr_isometry`.
-  (`main.tex:1200–1204`):
  `canonicalPurification`, `canonicalPurification_pureVecDensity_eq_sum`,
  `partialTraceLeft_pureVecDensity_canonicalPurification`,
  `partialTraceRight_pureVecDensity_canonicalPurification`,
  `isDensityMatrix_pureVecDensity_canonicalPurification`.
- Wilde 2013, Theorem 5.1.1 (`main.tex:1263–1266`):
  `purification_unitary_equiv_vec`, `purification_unitary_equiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_1904_06562

/-! ### 1. Local Isometry Invariance of `kappaMaxCorr` (`lem::max_corr_isometry`) -/

section LocalIsometryInvariance

/-- Tracing out the second subsystem after conjugating a bipartite matrix `ρ` by `U ⊗ₖ V` where
`V` is an isometry (`Vᴴ * V = 1`) yields `U * ρ.partialTraceRight * Uᴴ`. -/
theorem partialTraceRight_kronConj {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₂] [DecidableEq m₂]
    (U : Matrix n₁ m₁ ℂ) {V : Matrix n₂ m₂ ℂ} (hV : Vᴴ * V = 1)
    (ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ).partialTraceRight = U * ρ.partialTraceRight * Uᴴ := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, conjTranspose_apply, star_mul']
  have hVsum (p₂ q₂ : m₂) :
      (∑ k : n₂, V k p₂ * star (V k q₂)) = if q₂ = p₂ then 1 else 0 := by
    have h := congrFun (congrFun hV q₂) p₂
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm] using h
  have hswap :
      (∑ k : n₂, ∑ q₁ : m₁, ∑ q₂ : m₂,
          (∑ p₁ : m₁, ∑ p₂ : m₂, U i p₁ * V k p₂ * ρ (p₁, p₂) (q₁, q₂)) *
            (star (U j q₁) * star (V k q₂)))
        = ∑ q₁ : m₁, ∑ p₁ : m₁, ∑ p₂ : m₂, ∑ q₂ : m₂,
            U i p₁ * ρ (p₁, p₂) (q₁, q₂) * star (U j q₁) *
              (∑ k : n₂, V k p₂ * star (V k q₂)) := by
    conv_lhs => simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_comm]
    calc
      ∑ q₂ : m₂, ∑ k : n₂, ∑ p₁ : m₁, ∑ p₂ : m₂,
          U i p₁ * V k p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U j q₁) * star (V k q₂))
          = ∑ q₂ : m₂, ∑ p₁ : m₁, ∑ p₂ : m₂, ∑ k : n₂,
              U i p₁ * V k p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U j q₁) * star (V k q₂)) := by
            refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
      _ = ∑ p₁ : m₁, ∑ p₂ : m₂, ∑ q₂ : m₂, ∑ k : n₂,
            U i p₁ * V k p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U j q₁) * star (V k q₂)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
      _ = ∑ p₁ : m₁, ∑ p₂ : m₂, ∑ q₂ : m₂,
            U i p₁ * ρ (p₁, p₂) (q₁, q₂) * star (U j q₁) *
              (∑ k : n₂, V k p₂ * star (V k q₂)) := by
          refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
            Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  rw [hswap]
  simp_rw [hVsum]
  have hcol :
      (∑ q₁ : m₁, ∑ p₁ : m₁, ∑ p₂ : m₂, ∑ q₂ : m₂,
          U i p₁ * ρ (p₁, p₂) (q₁, q₂) * star (U j q₁) *
            (if q₂ = p₂ then (1 : ℂ) else 0))
        = ∑ q₁ : m₁, ∑ p₁ : m₁, ∑ p₂ : m₂,
            U i p₁ * ρ (p₁, p₂) (q₁, p₂) * star (U j q₁) := by
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦
      Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [Finset.sum_eq_single p₂]
    · simp
    · intro q₂ _ hq₂; simp [hq₂]
    · simp
  rw [hcol]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Tracing out the first subsystem after conjugating a bipartite matrix `ρ` by `U ⊗ₖ V` where
`U` is an isometry (`Uᴴ * U = 1`) yields `V * ρ.partialTraceLeft * Vᴴ`. -/
theorem partialTraceLeft_kronConj {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [Fintype m₂]
    {U : Matrix n₁ m₁ ℂ} (hU : Uᴴ * U = 1) (V : Matrix n₂ m₂ ℂ)
    (ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ).partialTraceLeft = V * ρ.partialTraceLeft * Vᴴ := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, conjTranspose_apply, star_mul']
  have hUsum (p₁ q₁ : m₁) :
      (∑ k : n₁, U k p₁ * star (U k q₁)) = if q₁ = p₁ then 1 else 0 := by
    have h := congrFun (congrFun hU q₁) p₁
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm] using h
  have hswap :
      (∑ k : n₁, ∑ q₁ : m₁, ∑ q₂ : m₂,
          (∑ p₁ : m₁, ∑ p₂ : m₂, U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂)) *
            (star (U k q₁) * star (V j q₂)))
        = ∑ q₂ : m₂, ∑ p₂ : m₂, ∑ p₁ : m₁, ∑ q₁ : m₁,
            V i p₂ * ρ (p₁, p₂) (q₁, q₂) * star (V j q₂) *
              (∑ k : n₁, U k p₁ * star (U k q₁)) := by
    conv_lhs => simp only [Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ k : n₁, ∑ q₁ : m₁, ∑ q₂ : m₂, ∑ p₁ : m₁, ∑ p₂ : m₂,
          U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂))
          = ∑ k : n₁, ∑ q₂ : m₂, ∑ q₁ : m₁, ∑ p₁ : m₁, ∑ p₂ : m₂,
              U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂)) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ q₂ : m₂, ∑ k : n₁, ∑ q₁ : m₁, ∑ p₁ : m₁, ∑ p₂ : m₂,
            U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂)) :=
          Finset.sum_comm
      _ = ∑ q₂ : m₂, ∑ p₂ : m₂, ∑ p₁ : m₁, ∑ q₁ : m₁, ∑ k : n₁,
            U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂)) := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [Finset.sum_comm]
          have h1 : ∀ q₁ : m₁,
              (∑ k : n₁, ∑ p₁ : m₁, ∑ p₂ : m₂,
                U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂))) =
              ∑ p₂ : m₂, ∑ p₁ : m₁, ∑ k : n₁,
                U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂)) := by
            intro q₁
            rw [Finset.sum_comm]
            calc
              ∑ p₁ : m₁, ∑ k : n₁, ∑ p₂ : m₂,
                  U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂))
                  = ∑ p₁ : m₁, ∑ p₂ : m₂, ∑ k : n₁,
                      U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) *
                        (star (U k q₁) * star (V j q₂)) :=
                    Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
              _ = ∑ p₂ : m₂, ∑ p₁ : m₁, ∑ k : n₁,
                    U k p₁ * V i p₂ * ρ (p₁, p₂) (q₁, q₂) * (star (U k q₁) * star (V j q₂)) :=
                  Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ q₂ : m₂, ∑ p₂ : m₂, ∑ p₁ : m₁, ∑ q₁ : m₁,
            V i p₂ * ρ (p₁, p₂) (q₁, q₂) * star (V j q₂) *
              (∑ k : n₁, U k p₁ * star (U k q₁)) := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
            Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  rw [hswap]
  simp_rw [hUsum]
  have hcol :
      (∑ q₂ : m₂, ∑ p₂ : m₂, ∑ p₁ : m₁, ∑ q₁ : m₁,
          V i p₂ * ρ (p₁, p₂) (q₁, q₂) * star (V j q₂) *
            (if q₁ = p₁ then (1 : ℂ) else 0))
        = ∑ q₂ : m₂, ∑ p₂ : m₂, ∑ p₁ : m₁,
            V i p₂ * ρ (p₁, p₂) (p₁, q₂) * star (V j q₂) := by
    refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
      Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_eq_single p₁]
    · simp
    · intro q₁ _ hq₁; simp [hq₁]
    · simp
  rw [hcol]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma opInner_one_mhoOp_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef)
    (B : Matrix n n ℂ) :
    opInner (mhoOp κ (W * σ * Wᴴ)) 1 B = opInner (mhoOp κ σ) 1 (Wᴴ * B * W) := by
  have hWσ : (W * σ * Wᴴ).PosSemidef :=
    (Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self hW).mpr hσ
  rw [hsInner_one_mhoOp_eq_trace hκ hWσ, hsInner_one_mhoOp_eq_trace hκ hσ]
  calc
    (W * σ * Wᴴ * B).trace = (W * (σ * (Wᴴ * B))).trace := by simp only [Matrix.mul_assoc]
    _ = (σ * (Wᴴ * B) * W).trace := Matrix.trace_mul_comm W _
    _ = (σ * (Wᴴ * B * W)).trace := by simp only [Matrix.mul_assoc]

private lemma opInner_mhoOp_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (A B : Matrix n n ℂ) :
    opInner (mhoOp κ (W * σ * Wᴴ)) A B = opInner (mhoOp κ σ) (Wᴴ * A * W) (Wᴴ * B * W) := by
  simp only [opInner_apply, hsInner_apply, mhoOp_conj_of_conjTranspose_mul_self κ hW hσ B,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    (Aᴴ * (W * mhoOp κ σ (Wᴴ * B * W) * Wᴴ)).trace
        = ((Aᴴ * W * mhoOp κ σ (Wᴴ * B * W)) * Wᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Wᴴ * (Aᴴ * W * mhoOp κ σ (Wᴴ * B * W))).trace := Matrix.trace_mul_comm _ Wᴴ
    _ = (Wᴴ * Aᴴ * W * mhoOp κ σ (Wᴴ * B * W)).trace := by simp only [Matrix.mul_assoc]
    _ = (Wᴴ * (Aᴴ * W) * mhoOp κ σ (Wᴴ * B * W)).trace := by simp only [Matrix.mul_assoc]

private lemma trace_kronConj_mul_kron {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (U : Matrix n₁ m₁ ℂ) (V : Matrix n₂ m₂ ℂ)
    (ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (F : Matrix n₁ n₁ ℂ) (G : Matrix n₂ n₂ ℂ) :
    (((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) * (F ⊗ₖ Gᴴ)).trace =
      (ρ * ((Uᴴ * F * U) ⊗ₖ (Vᴴ * G * V)ᴴ)).trace := by
  calc
    (((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) * (F ⊗ₖ Gᴴ)).trace
        = ((U ⊗ₖ V) * (ρ * ((U ⊗ₖ V)ᴴ * (F ⊗ₖ Gᴴ)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((ρ * ((U ⊗ₖ V)ᴴ * (F ⊗ₖ Gᴴ))) * (U ⊗ₖ V)).trace := Matrix.trace_mul_comm _ _
    _ = (ρ * ((U ⊗ₖ V)ᴴ * (F ⊗ₖ Gᴴ) * (U ⊗ₖ V))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (ρ * ((Uᴴ * F * U) ⊗ₖ (Vᴴ * G * V)ᴴ)).trace := by
          simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Invariance of $\kappa$-quantum maximal correlation under local isometries**
(`arXiv:1904.06562`, Lemma `lem::max_corr_isometry`), stated for any positive semidefinite
bipartite matrix `ρ`. -/
theorem max_corr_isometry_of_posSemidef {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {U : Matrix n₁ m₁ ℂ} (hU : Uᴴ * U = 1) {V : Matrix n₂ m₂ ℂ} (hV : Vᴴ * V = 1)
    {ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hρ : ρ.PosSemidef) :
    kappaMaxCorr κ ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = kappaMaxCorr κ ρ := by
  rw [kappaMaxCorr_def, kappaMaxCorr_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  rw [partialTraceRight_kronConj U hV ρ, partialTraceLeft_kronConj hU V ρ]
  have hρ₁ : ρ.partialTraceRight.PosSemidef := hρ.partialTraceRight
  have hρ₂ : ρ.partialTraceLeft.PosSemidef := hρ.partialTraceLeft
  constructor
  · rintro ⟨Ftilde, Gtilde, hF1, hG1, hFF, hGG, rfl⟩
    refine ⟨Uᴴ * Ftilde * U, Vᴴ * Gtilde * V, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← opInner_one_mhoOp_conj hκ hU hρ₁ Ftilde]
    · rwa [← opInner_one_mhoOp_conj hκ hV hρ₂ Gtilde]
    · rwa [← opInner_mhoOp_conj κ hU hρ₁ Ftilde Ftilde]
    · rwa [← opInner_mhoOp_conj κ hV hρ₂ Gtilde Gtilde]
    · rw [trace_kronConj_mul_kron]
  · rintro ⟨F, G, hF1, hG1, hFF, hGG, rfl⟩
    let Ftilde : Matrix n₁ n₁ ℂ := U * F * Uᴴ
    let Gtilde : Matrix n₂ n₂ ℂ := V * G * Vᴴ
    have hF : Uᴴ * Ftilde * U = F := by
      simp only [Ftilde, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have hG : Vᴴ * Gtilde * V = G := by
      simp only [Gtilde, ← Matrix.mul_assoc, hV, Matrix.one_mul]
      rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    refine ⟨Ftilde, Gtilde, ?_, ?_, ?_, ?_, ?_⟩
    · rw [opInner_one_mhoOp_conj hκ hU hρ₁ Ftilde, hF]; exact hF1
    · rw [opInner_one_mhoOp_conj hκ hV hρ₂ Gtilde, hG]; exact hG1
    · rw [opInner_mhoOp_conj κ hU hρ₁ Ftilde Ftilde, hF]; exact hFF
    · rw [opInner_mhoOp_conj κ hV hρ₂ Gtilde Gtilde, hG]; exact hGG
    · rw [trace_kronConj_mul_kron, hF, hG]

/-- **Invariance of $\kappa$-quantum maximal correlation under local isometries**
(`arXiv:1904.06562`, Lemma `lem::max_corr_isometry`), for any bipartite density matrix `ρ`. -/
theorem max_corr_isometry {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {U : Matrix n₁ m₁ ℂ} (hU : Uᴴ * U = 1) {V : Matrix n₂ m₂ ℂ} (hV : Vᴴ * V = 1)
    {ρ : Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hρ : ρ.IsDensityMatrix) :
    kappaMaxCorr κ ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = kappaMaxCorr κ ρ :=
  max_corr_isometry_of_posSemidef hκ hU hV hρ.posSemidef

end LocalIsometryInvariance

/-! ### 2. Canonical Purification (`eqn::sigma_purification`) -/

section CanonicalPurification

/-- The canonical purification
$|\psi_c\rangle = \sum_{j} \sqrt{s_j} |s_j, s_j\rangle$ of a Hermitian (and in particular
positive semidefinite) matrix $\sigma = \sum_j s_j |s_j\rangle\langle s_j|$
(`arXiv:1904.06562`, Eq. `eqn::sigma_purification`), extended by `0` when `¬σ.IsHermitian`. -/
def canonicalPurification {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) :
    n × n → ℂ := by
  classical
  exact if hσ : σ.IsHermitian then
    fun p ↦ ∑ j : n, ((Real.sqrt (max (hσ.eigenvalues j) 0) : ℝ) : ℂ) *
      (hσ.eigenvectorBasis j).ofLp p.1 * (hσ.eigenvectorBasis j).ofLp p.2
  else 0

/-- Definitional expansion of `canonicalPurification`. -/
theorem canonicalPurification_def {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) :
    canonicalPurification σ =
      by
        classical
        exact if hσ : σ.IsHermitian then
          fun p ↦ ∑ j : n, ((Real.sqrt (max (hσ.eigenvalues j) 0) : ℝ) : ℂ) *
            (hσ.eigenvectorBasis j).ofLp p.1 * (hσ.eigenvectorBasis j).ofLp p.2
        else 0 := by
  rfl

/-- Explicit eigenbasis expansion of `canonicalPurification σ` for positive semidefinite `σ`. -/
theorem canonicalPurification_eq {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    canonicalPurification σ = fun p ↦
      ∑ j : n, ((Real.sqrt (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ) *
        (hσ.isHermitian.eigenvectorBasis j).ofLp p.1 *
        (hσ.isHermitian.eigenvectorBasis j).ofLp p.2 := by
  classical
  rw [canonicalPurification_def]
  split_ifs with h
  · ext p
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [max_eq_left (hσ.eigenvalues_nonneg j)]
  · exact absurd hσ.isHermitian h

/-- Entrywise evaluation of `canonicalPurification σ` for positive semidefinite `σ`. -/
@[simp, grind =]
theorem canonicalPurification_apply {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (p : n × n) :
    canonicalPurification σ p =
      ∑ j : n, ((Real.sqrt (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ) *
        (hσ.isHermitian.eigenvectorBasis j).ofLp p.1 *
        (hσ.isHermitian.eigenvectorBasis j).ofLp p.2 :=
  congrFun (canonicalPurification_eq hσ) p

/-- Outer-product expansion of `Matrix.pureVecDensity (canonicalPurification σ)` for positive
semidefinite `σ`. -/
theorem canonicalPurification_pureVecDensity_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    Matrix.pureVecDensity (canonicalPurification σ) =
      ∑ j : n, ∑ k : n,
        ((Real.sqrt (hσ.isHermitian.eigenvalues j) *
          Real.sqrt (hσ.isHermitian.eigenvalues k) : ℝ) : ℂ) •
          (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis k)) ⊗ₖ
            Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis k))) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.pureVecDensity_apply, canonicalPurification_apply hσ, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma sum_eigenvectorBasis_mul_star {n : Type*} [Fintype n] [DecidableEq n]
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j k : n) :
    ∑ a : n, (v j).ofLp a * star ((v k).ofLp a) = if j = k then 1 else 0 := by
  have hon := orthonormal_iff_ite.mp v.orthonormal k j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hon
  simpa [dotProduct, eq_comm] using hon.symm

private lemma toEuclideanLin_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (u w x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec (⇑u) (star ⇑w)) x = inner ℂ w x • u := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma isHermitian_eq_sum_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) :
    ∑ j : n, (hσ.eigenvalues j : ℂ) •
      Matrix.vecMulVec (⇑(hσ.eigenvectorBasis j)) (star ⇑(hσ.eigenvectorBasis j)) = σ := by
  apply Matrix.toEuclideanLin.injective
  apply hσ.eigenvectorBasis.toBasis.ext
  intro k
  have hon := orthonormal_iff_ite.mp hσ.eigenvectorBasis.orthonormal
  simp only [OrthonormalBasis.coe_toBasis, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, toEuclideanLin_vecMulVec, hon, hσ.toEuclideanLin_eigenvectorBasis]
  simp

private lemma partialTraceLeft_sum {m n ι : Type*} [Fintype m] (s : Finset ι)
    (f : ι → Matrix (m × n) (m × n) ℂ) :
    (∑ i ∈ s, f i).partialTraceLeft = ∑ i ∈ s, (f i).partialTraceLeft := by
  ext a b
  simp only [partialTraceLeft_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma partialTraceRight_sum {m n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix (m × n) (m × n) ℂ) :
    (∑ i ∈ s, f i).partialTraceRight = ∑ i ∈ s, (f i).partialTraceRight := by
  ext a b
  simp only [partialTraceRight_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Tracing out the first subsystem of `Matrix.pureVecDensity (canonicalPurification σ)` recovers
`σ`. -/
theorem partialTraceLeft_pureVecDensity_canonicalPurification {n : Type*} [Fintype n]
    [DecidableEq n] {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    (Matrix.pureVecDensity (canonicalPurification σ)).partialTraceLeft = σ := by
  rw [canonicalPurification_pureVecDensity_eq_sum hσ, partialTraceLeft_sum]
  simp_rw [partialTraceLeft_sum, partialTraceLeft_smul, partialTraceLeft_kronecker]
  have htr (j k : n) :
      (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
        (star ⇑(hσ.isHermitian.eigenvectorBasis k))).trace = if j = k then 1 else 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using
      sum_eigenvectorBasis_mul_star hσ.isHermitian.eigenvectorBasis j k
  simp_rw [htr]
  calc
    ∑ j : n, ∑ k : n,
        ((Real.sqrt (hσ.isHermitian.eigenvalues j) *
          Real.sqrt (hσ.isHermitian.eigenvalues k) : ℝ) : ℂ) •
          ((if j = k then (1 : ℂ) else 0) •
            Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis k)))
        = ∑ j : n, (hσ.isHermitian.eigenvalues j : ℂ) •
            Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [Real.mul_self_sqrt (hσ.eigenvalues_nonneg j)]
          · intro k _ hkj
            simp [hkj.symm]
          · simp
    _ = σ := isHermitian_eq_sum_vecMulVec hσ.isHermitian

/-- Tracing out the second subsystem of `Matrix.pureVecDensity (canonicalPurification σ)` recovers
`σ`. -/
theorem partialTraceRight_pureVecDensity_canonicalPurification {n : Type*} [Fintype n]
    [DecidableEq n] {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    (Matrix.pureVecDensity (canonicalPurification σ)).partialTraceRight = σ := by
  rw [canonicalPurification_pureVecDensity_eq_sum hσ, partialTraceRight_sum]
  simp_rw [partialTraceRight_sum, partialTraceRight_smul, partialTraceRight_kronecker]
  have htr (j k : n) :
      (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
        (star ⇑(hσ.isHermitian.eigenvectorBasis k))).trace = if j = k then 1 else 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply] using
      sum_eigenvectorBasis_mul_star hσ.isHermitian.eigenvectorBasis j k
  simp_rw [htr]
  calc
    ∑ j : n, ∑ k : n,
        ((Real.sqrt (hσ.isHermitian.eigenvalues j) *
          Real.sqrt (hσ.isHermitian.eigenvalues k) : ℝ) : ℂ) •
          ((if j = k then (1 : ℂ) else 0) •
            Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis k)))
        = ∑ j : n, (hσ.isHermitian.eigenvalues j : ℂ) •
            Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp [Real.mul_self_sqrt (hσ.eigenvalues_nonneg j)]
          · intro k _ hkj
            simp [hkj.symm]
          · simp
    _ = σ := isHermitian_eq_sum_vecMulVec hσ.isHermitian

/-- For any density matrix `σ`, `Matrix.pureVecDensity (canonicalPurification σ)` is a bipartite
density matrix. -/
theorem isDensityMatrix_pureVecDensity_canonicalPurification {n : Type*} [Fintype n]
    [DecidableEq n] {σ : Matrix n n ℂ} (hσ : σ.IsDensityMatrix) :
    (Matrix.pureVecDensity (canonicalPurification σ)).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.pureVecDensity_posSemidef _, by
      rw [← Matrix.trace_partialTraceLeft,
        partialTraceLeft_pureVecDensity_canonicalPurification hσ.posSemidef, hσ.trace]⟩

end CanonicalPurification

/-! ### 3. Unitary Equivalence of Purifications (Wilde 2013, Theorem 5.1.1) -/

section UnitaryEquivalence

private lemma sum_vecMulVec_eigenbasis_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    ∑ j : n, Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) = 1 := by
  apply Matrix.toEuclideanLin.injective
  apply v.toBasis.ext
  intro k
  have hon := orthonormal_iff_ite.mp v.orthonormal
  simp only [OrthonormalBasis.coe_toBasis, map_sum, LinearMap.sum_apply,
    toEuclideanLin_vecMulVec, hon]
  simp

/-- **Unitary equivalence of purifications (vector form)** (Wilde 2013, Theorem 5.1.1;
`arXiv:1904.06562`, §4 `main.tex:1264`): any purification `ψ : n × n → ℂ` of a positive definite
matrix `σ` (`Tr₁ |ψ⟩⟨ψ| = σ`) is related to `canonicalPurification σ` by a local unitary `U` on the
first subsystem. -/
theorem purification_unitary_equiv_vec {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) {ψ : n × n → ℂ}
    (hψ : (Matrix.pureVecDensity ψ).partialTraceLeft = σ) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ψ = fun p ↦ ∑ a : n, U p.1 a * canonicalPurification σ (a, p.2) := by
  let B_c : Matrix n n ℂ := Matrix.unflattenBipartite (canonicalPurification σ)
  let B_c_inv : Matrix n n ℂ := Matrix.of fun c d ↦
    ∑ k : n, (((Real.sqrt (hσ.isHermitian.eigenvalues k))⁻¹ : ℝ) : ℂ) *
      star ((hσ.isHermitian.eigenvectorBasis k).ofLp c) *
      star ((hσ.isHermitian.eigenvectorBasis k).ofLp d)
  have hBc_mul : B_c * B_c_inv = 1 := by
    ext i j
    simp only [B_c, B_c_inv, Matrix.mul_apply, Matrix.unflattenBipartite_apply,
      canonicalPurification_apply hσ.posSemidef, Matrix.of_apply]
    have hexp :
        (∑ x : n,
            (∑ k₁ : n, ((Real.sqrt (hσ.isHermitian.eigenvalues k₁) : ℝ) : ℂ) *
                (hσ.isHermitian.eigenvectorBasis k₁).ofLp i *
                (hσ.isHermitian.eigenvectorBasis k₁).ofLp x) *
              (∑ k₂ : n, (((Real.sqrt (hσ.isHermitian.eigenvalues k₂))⁻¹ : ℝ) : ℂ) *
                star ((hσ.isHermitian.eigenvectorBasis k₂).ofLp x) *
                star ((hσ.isHermitian.eigenvectorBasis k₂).ofLp j)))
            = ∑ k₁ : n, ∑ k₂ : n,
                ((Real.sqrt (hσ.isHermitian.eigenvalues k₁) *
                  (Real.sqrt (hσ.isHermitian.eigenvalues k₂))⁻¹ : ℝ) : ℂ) *
                  (hσ.isHermitian.eigenvectorBasis k₁).ofLp i *
                  star ((hσ.isHermitian.eigenvectorBasis k₂).ofLp j) *
                  (∑ x : n, (hσ.isHermitian.eigenvectorBasis k₁).ofLp x *
                    star ((hσ.isHermitian.eigenvectorBasis k₂).ofLp x)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.ofReal_mul]
      ring
    rw [hexp]
    simp_rw [sum_eigenvectorBasis_mul_star hσ.isHermitian.eigenvectorBasis]
    have hdiag :
        (∑ k₁ : n, ∑ k₂ : n,
            ((Real.sqrt (hσ.isHermitian.eigenvalues k₁) *
              (Real.sqrt (hσ.isHermitian.eigenvalues k₂))⁻¹ : ℝ) : ℂ) *
              (hσ.isHermitian.eigenvectorBasis k₁).ofLp i *
              star ((hσ.isHermitian.eigenvectorBasis k₂).ofLp j) *
              (if k₁ = k₂ then (1 : ℂ) else 0))
            = ∑ k : n, (hσ.isHermitian.eigenvectorBasis k).ofLp i *
                star ((hσ.isHermitian.eigenvectorBasis k).ofLp j) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single k₁]
      · have hsqrt : Real.sqrt (hσ.isHermitian.eigenvalues k₁) ≠ 0 :=
          (Real.sqrt_pos.mpr (hσ.eigenvalues_pos k₁)).ne'
        simp [mul_inv_cancel₀ hsqrt]
      · intro k₂ _ hk₂; simp [hk₂.symm]
      · simp
    rw [hdiag]
    have hres := congrFun (congrFun (sum_vecMulVec_eigenbasis_eq_one
      hσ.isHermitian.eigenvectorBasis) i) j
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using hres
  have hBc_inv_mul : B_c_inv * B_c = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq n n ℂ rfl).mp hBc_mul
  have hBc_gram : B_cᴴ * B_c = σᵀ := by
    have hpt := Matrix.partialTraceLeft_pureVecDensity (canonicalPurification σ)
    rw [partialTraceLeft_pureVecDensity_canonicalPurification hσ.posSemidef] at hpt
    have ht := congrArg Matrix.transpose hpt.symm
    simpa [B_c, Matrix.transpose_transpose] using ht
  let A : Matrix n n ℂ := Matrix.unflattenBipartite ψ
  have hA_gram : Aᴴ * A = σᵀ := by
    have hpt := Matrix.partialTraceLeft_pureVecDensity ψ
    rw [hψ] at hpt
    have ht := congrArg Matrix.transpose hpt.symm
    simpa [A, Matrix.transpose_transpose] using ht
  let U : Matrix n n ℂ := A * B_c_inv
  have hU_left : Uᴴ * U = 1 := by
    calc
      Uᴴ * U = B_c_invᴴ * (Aᴴ * A) * B_c_inv := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = B_c_invᴴ * (B_cᴴ * B_c) * B_c_inv := by rw [hA_gram, hBc_gram]
      _ = (B_c * B_c_inv)ᴴ * (B_c * B_c_inv) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBc_mul, Matrix.conjTranspose_one, Matrix.one_mul]
  have hU_right : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq n n ℂ rfl).mp hU_left
  have hUBc : U * B_c = A := by
    simp only [U, Matrix.mul_assoc, hBc_inv_mul, Matrix.mul_one]
  refine ⟨U, hU_left, hU_right, ?_⟩
  ext ⟨p₁, p₂⟩
  have h := congrFun (congrFun hUBc.symm p₁) p₂
  simpa [A, B_c, Matrix.mul_apply, Matrix.unflattenBipartite_apply] using h

/-- **Unitary equivalence of purifications (density-matrix form)** (Wilde 2013, Theorem 5.1.1;
`arXiv:1904.06562`, §4 `main.tex:1264–1265`): for any purification `ψ : n × n → ℂ` of a positive
definite matrix `σ`, there is a unitary `U` on `n` such that
`|ψ⟩⟨ψ| = (U ⊗ₖ 1) * |ψ_c⟩⟨ψ_c| * (U ⊗ₖ 1)ᴴ`. -/
theorem purification_unitary_equiv {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) {ψ : n × n → ℂ}
    (hψ : (Matrix.pureVecDensity ψ).partialTraceLeft = σ) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Matrix.pureVecDensity ψ =
        (U ⊗ₖ (1 : Matrix n n ℂ)) * Matrix.pureVecDensity (canonicalPurification σ) *
          (U ⊗ₖ (1 : Matrix n n ℂ))ᴴ := by
  obtain ⟨U, hU_left, hU_right, hvec⟩ := purification_unitary_equiv_vec hσ hψ
  refine ⟨U, hU_left, hU_right, ?_⟩
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.pureVecDensity_apply, hvec, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, conjTranspose_apply, Matrix.one_apply, star_mul', star_sum]
  have hrhs :
      (∑ b₁ : n, ∑ b₂ : n,
          (∑ a₁ : n, ∑ a₂ : n,
              U p₁ a₁ * (if p₂ = a₂ then (1 : ℂ) else 0) *
                (canonicalPurification σ (a₁, a₂) * star (canonicalPurification σ (b₁, b₂)))) *
            (star (U q₁ b₁) * star (if q₂ = b₂ then (1 : ℂ) else 0))) =
        (∑ a₁ : n, U p₁ a₁ * canonicalPurification σ (a₁, p₂)) *
          ∑ b₁ : n, star (U q₁ b₁) * star (canonicalPurification σ (b₁, q₂)) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single q₂]
    · simp only [↓reduceIte, star_one, mul_one]
      have hinner (b₁ : n) :
          (∑ a₁ : n, ∑ a₂ : n,
              U p₁ a₁ * (if p₂ = a₂ then (1 : ℂ) else 0) *
                (canonicalPurification σ (a₁, a₂) * star (canonicalPurification σ (b₁, q₂)))) =
            (∑ a₁ : n, U p₁ a₁ * canonicalPurification σ (a₁, p₂)) *
              star (canonicalPurification σ (b₁, q₂)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Finset.sum_eq_single p₂]
        · simp [mul_assoc]
        · intro a₂ _ ha₂; simp [ha₂.symm]
        · simp
      simp_rw [hinner]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      ring
    · intro b₂ _ hb₂
      exact Finset.sum_eq_zero fun b₁ _ ↦ by simp [hb₂.symm]
    · simp
  exact hrhs.symm

end UnitaryEquivalence

end Papers.arxiv_1904_06562

end

end
