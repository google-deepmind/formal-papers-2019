module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Guerrini, R. Lebreton, I. Zappatore,
   "Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of
   Interleaved Reed-Solomon Codes", arXiv:1907.04401 (v1), https://arxiv.org/abs/1907.04401,
   DOI: https://doi.org/10.1109/ISIT.2019.8849582. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_1907_04401.KeyEquations

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# GLZ Failure Probability Bound, Black-Box Pushforward, and Reconstruction Algorithm

Formalization of Section 3 (Theorem 4, Remark 4, Algorithm 1, and the rectangular generalization)
of E. Guerrini, R. Lebreton, and I. Zappatore, *Polynomial Linear System Solving with Errors by
Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes*
(`arXiv:1907.04401v1`), under standard Lean axioms.

## Main declarations

* `glzTruncEmb`, `glzTruncMatrix`, `finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc`:
  last-column deletion of `glzKeyEqMatrix` and equivalence between a `1`-dimensional right
  kernel of `M_y` and full column rank `ρ = n * (df + e + 1) + (dg + e)` of the truncated matrix.
* `glz_finset_card_bound`, `glz_unique_kernel_prob_bound`: Theorem 4 showing
  that for `L ≥ L_GLZ` and uniformly random error evaluations `(y_{li})_{l ∈ E}`, the probability
  that `dim ker M_y > 1` is at most `(dg + e) / q` and `dim ker M_y = 1` with probability at
  least `1 - (dg + e) / q`.
* `glz_blackbox_prob_bound`: Remark 4 measure-preserving pushforward from uniformly random
  invertible black-box pairs `(A_l, b_l)_{l ∈ E} ∈ (GL_n(F) × F^n)^E` via
  `extractedPointwiseSol` to uniform error evaluations `(y_l)_{l ∈ E}`.
* `glzAlgorithmRecover`, `glzAlgorithmRecover_eq_some_of_finrank_eq_one`,
  `glzAlgorithmRecover_prob_success`: Algorithm 1 reconstruction of `(f, g)` from the minimal
  solution of `M_y` and its probabilistic success bound `1 - (dg + e) / q`.
* `glzRectangularY`, `mem_errorSet_of_rank_augCoeffMat_eq_succ`,
  `glzRectangularY_eq_of_not_mem_errorSet`, `glzRectangularY_eq_glzSpliceY`,
  `glz_rectangular_unique_kernel_prob_bound`: rectangular `m ≥ n` extension combining
  `extractedPointwiseSol` when `rank C_l = n` and uniform random fallback `y_l ∈ F^n` when
  `rank C_l = n + 1` via measure-preserving pushforward on mixed-rank erroneous evaluations.

## Source correspondence

* `arXiv:1907.04401v1` (Section 3):
  * Proof of Theorem 4 (`main.tex:450-458`): `glzTruncEmb`, `glzTruncMatrix`,
    `finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc`.
  * Theorem 4 (`main.tex:406-409`) and Remark 4 (`main.tex:339-341`): `glz_finset_card_bound`,
    `glz_unique_kernel_prob_bound`, `glz_blackbox_prob_bound`.
  * Algorithm 1 (`main.tex:464-480`): `glzAlgorithmRecover`,
    `glzAlgorithmRecover_eq_some_of_finrank_eq_one`, `glzAlgorithmRecover_prob_success`.
  * Rectangular extension (`m ≥ n`, `main.tex:482-484`): `glzRectangularY`,
    `mem_errorSet_of_rank_augCoeffMat_eq_succ`, `glzRectangularY_eq_of_not_mem_errorSet`,
    `glzRectangularY_eq_glzSpliceY`, `glz_rectangular_unique_kernel_prob_bound`.
-/

public section

noncomputable section

open Polynomial PaperLib.InformationTheory.Coding
open scoped ENNReal Matrix

namespace Papers.arxiv_1907_04401

section TruncatedRank

variable {K : Type*} [Field K]

/-- Column embedding dropping the final column `Sum.inr (Fin.last (dg + e))` of
`glzKeyEqMatrix`. -/
def glzTruncEmb (n df dg e : ℕ) :
    ((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e)) ↪
      ((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e + 1)) where
  toFun := Sum.elim Sum.inl (fun d ↦ Sum.inr d.castSucc)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h.symm Sum.inl_ne_inr
    · exact congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr.inj h))

@[simp]
theorem glzTruncEmb_inl (n df dg e : ℕ) (p : Fin n × Fin (df + e + 1)) :
    glzTruncEmb n df dg e (Sum.inl p) = Sum.inl p :=
  (rfl)

@[simp]
theorem glzTruncEmb_inr (n df dg e : ℕ) (d : Fin (dg + e)) :
    glzTruncEmb n df dg e (Sum.inr d) = Sum.inr d.castSucc :=
  (rfl)

/-- Truncated GLZ key-equation matrix obtained from `glzKeyEqMatrix df dg e α y` by deleting the
single last column `Sum.inr (Fin.last (dg + e))`. -/
def glzTruncMatrix {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K) :
    Matrix (Fin n × Fin L) ((Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e)) K :=
  (glzKeyEqMatrix df dg e α y).submatrix id (glzTruncEmb n df dg e)

@[simp]
theorem glzTruncMatrix_apply {n L : ℕ} (df dg e : ℕ) (α : Fin L → K) (y : Fin L → Fin n → K)
    (r : Fin n × Fin L) (c : (Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e)) :
    glzTruncMatrix df dg e α y r c = glzKeyEqMatrix df dg e α y r (glzTruncEmb n df dg e c) :=
  (rfl)

/-- Because `(Λ f, Λ g)` has coordinate `1` in the deleted last column
`Sum.inr (Fin.last (dg + e))`, the right kernel of `glzKeyEqMatrix` has dimension `1` if and
only if the truncated matrix `glzTruncMatrix` has full column rank `n * (df + e + 1) + (dg + e)`. -/
theorem finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc {n L df dg e : ℕ}
    {α : Fin L → K} {E : Finset (Fin L)} {f : Fin n → K[X]} {g : K[X]}
    {y : Fin L → Fin n → K}
    (hE : E.card = e) (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hg_ne : ∀ l : Fin L, l ∉ E → g.eval (α l) ≠ 0)
    (hy : ∀ l : Fin L, l ∉ E → ∀ i : Fin n, y l i = (f i).eval (α l) / g.eval (α l)) :
    Module.finrank K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) = 1 ↔
      (glzTruncMatrix df dg e α y).rank = n * (df + e + 1) + (dg + e) := by
  let colFull := (Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e + 1)
  let colTrunc := (Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e)
  have hcard_trunc : Fintype.card colTrunc = n * (df + e + 1) + (dg + e) := by
    simp [colTrunc]
  have hcard_full : Fintype.card colFull = Fintype.card colTrunc + 1 := by
    simp [colFull, colTrunc]; omega
  constructor
  · intro hdim
    rw [← hcard_trunc, Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
      injective_iff_map_eq_zero]
    intro w hw
    let w' : colFull → K := fun c ↦
      match c with
      | Sum.inl p => w (Sum.inl p)
      | Sum.inr d => if hd : d.1 < dg + e then w (Sum.inr ⟨d.1, hd⟩) else 0
    have hw'_ker : w' ∈ LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext ⟨i, l⟩
      have hwi := congrFun hw (i, l)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        Pi.zero_apply] at hwi ⊢
      rw [← hwi]
      dsimp only [colFull, colTrunc, glzTruncMatrix]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, Matrix.submatrix_apply, id_eq,
        glzTruncEmb_inl, glzTruncEmb_inr]
      congr 1
      have hlast : w' (Sum.inr (Fin.last (dg + e))) = 0 := by simp [w']
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [w', d.isLt]
    let v₀ := glzErrorLocatorSolution df dg e α E f g
    have hv₀_ker : v₀ ∈ LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin :=
      glzErrorLocatorSolution_mem_ker hE.le hdf hdg.le hg_ne hy
    have hv₀_ne : (⟨v₀, hv₀_ker⟩ : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) ≠ 0 :=
      fun h0 ↦
        glzErrorLocatorSolution_ne_zero df dg e α E f hg_monic (by omega)
          (congrArg Subtype.val h0)
    have htop : (⊤ : Submodule K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)) =
        Submodule.span K {⟨v₀, hv₀_ker⟩} :=
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_ne, hdim])).symm
    have hw'_mem : (⟨w', hw'_ker⟩ : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) ∈
        Submodule.span K {⟨v₀, hv₀_ker⟩} := by
      rw [← htop]
      trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw'_mem
    have hdeg_eq : E.card + g.natDegree = dg + e := by omega
    have hv₀_last : v₀ (Sum.inr (Fin.last (dg + e))) = 1 := by
      have htop_coord :=
        glzErrorLocatorSolution_inr_top df dg e α E f hg_monic (le_of_eq hdeg_eq)
      have hfin : (⟨E.card + g.natDegree, Nat.lt_succ_of_le (le_of_eq hdeg_eq)⟩ :
          Fin (dg + e + 1)) = Fin.last (dg + e) := Fin.ext hdeg_eq
      rwa [hfin] at htop_coord
    have ha_last := congrArg (fun x ↦ x.1 (Sum.inr (Fin.last (dg + e)))) ha
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hv₀_last, mul_one,
      show w' (Sum.inr (Fin.last (dg + e))) = 0 from by simp [w']] at ha_last
    subst ha_last
    rw [zero_smul] at ha
    ext c
    rcases c with p | d
    · exact congrArg (fun x ↦ x.1 (Sum.inl p)) ha.symm
    · simpa [w', d.isLt] using congrArg (fun x ↦ x.1 (Sum.inr d.castSucc)) ha.symm
  · intro hrk
    have hcol_le : LinearMap.range (glzTruncMatrix df dg e α y).mulVecLin ≤
        LinearMap.range (glzKeyEqMatrix df dg e α y).mulVecLin := by
      rintro z ⟨w, rfl⟩
      refine ⟨fun c ↦ if h : ∃ c', glzTruncEmb n df dg e c' = c then w h.choose else 0, ?_⟩
      ext ⟨i, l⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        glzTruncMatrix]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (glzTruncEmb n df dg e))),
        Finset.sum_image (fun a _ b _ h ↦ (glzTruncEmb n df dg e).injective h)]
      · refine Finset.sum_congr rfl fun c' _ ↦ ?_
        have hex : ∃ a, glzTruncEmb n df dg e a = glzTruncEmb n df dg e c' := ⟨c', rfl⟩
        have hch : hex.choose = c' := (glzTruncEmb n df dg e).injective hex.choose_spec
        split_ifs
        rw [hch]; rfl
      · intro c _ hc
        have hnot : ¬ ∃ c', glzTruncEmb n df dg e c' = c := fun ⟨c', hc'⟩ ↦
          hc (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, hc'⟩)
        simp [hnot]
    have hge_rank : Fintype.card colTrunc ≤ (glzKeyEqMatrix df dg e α y).rank := by
      rw [hcard_trunc, ← hrk]
      exact Submodule.finrank_mono hcol_le
    have hnull := (glzKeyEqMatrix df dg e α y).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at hnull
    change (glzKeyEqMatrix df dg e α y).rank +
        Module.finrank K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) =
      Fintype.card colFull at hnull
    have hge_one := one_le_finrank_ker_glzKeyEqMatrix hE.le hdf hg_monic hdg.le hg_ne hy
    omega

end TruncatedRank

section MainTheorem

private lemma isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.uniformOfFinset, _root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, MeasureTheory.measure_univ, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_pos.ne')
    (ENNReal.natCast_ne_top _)

/-- Set-complement relation equating `{yE | 1 < finrank (ker M_y)}ᶜ` with
`{yE | finrank (ker M_y) = 1}` under the GLZ polynomial assumptions. -/
theorem compl_finrank_ker_glzKeyEqMatrix_eq_one {K : Type*} [Field K] {n L df dg e : ℕ}
    {α : Fin L → K} {E : Finset (Fin L)} {f : Fin n → K[X]} {g : K[X]}
    (hE : E.card ≤ e) (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    (hg_monic : g.Monic) (hdg : g.natDegree ≤ dg)
    (hg_ne : ∀ l : Fin L, l ∉ E → g.eval (α l) ≠ 0) :
    {yE : E → Fin n → K | 1 < Module.finrank K
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)}ᶜ =
      {yE : E → Fin n → K | Module.finrank K
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) = 1} := by
  ext yE
  have hge := one_le_finrank_ker_glzKeyEqMatrix hE hdf hg_monic hdg hg_ne
    (fun l hl i ↦ glzSpliceY_apply_notMem f g α yE hl i)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  omega

/-- Finite-field counting bound for Theorem 4: at most
`(dg + e) * |F|^(e * n - 1)` error matrices `yE : E → Fin n → F` produce a key-equation kernel
of dimension strictly greater than `1`. -/
theorem glz_finset_card_bound {F : Type*} [Field F] [Fintype F] {n L df dg e : ℕ}
    (hn : 1 ≤ n) {α : Fin L → F} (hα : Function.Injective α)
    {f : Fin n → F[X]} {g : F[X]}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    {E : Finset (Fin L)} (hE : E.card = e) (hL : lGLZ n df dg e ≤ L)
    (hg_ne : ∀ l : Fin L, g.eval (α l) ≠ 0) :
    (Finset.univ.filter fun yE : E → Fin n → F ↦
      1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)).card *
      Fintype.card F ≤
      (dg + e) * Fintype.card (E → Fin n → F) := by
  classical
  obtain ⟨yE₀, hyE₀⟩ :=
    exists_finrank_ker_glzKeyEqMatrix_eq_one hn hα hcop hg_monic hdg hdf hE hL hg_ne
  let nVar := e * n
  let colTrunc := (Fin n × Fin (df + e + 1)) ⊕ Fin (dg + e)
  have hcard_trunc : Fintype.card colTrunc = n * (df + e + 1) + (dg + e) := by
    simp [colTrunc]
  have hB_rank₀ : (glzTruncMatrix df dg e α (glzSpliceY f g α E yE₀)).rank =
      Fintype.card colTrunc := by
    rw [hcard_trunc]
    exact (finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc hE hdf hg_monic hdg
      (fun l _ ↦ hg_ne l) (fun l hl i ↦ glzSpliceY_apply_notMem f g α yE₀ hl i)).mp hyE₀
  obtain ⟨rowEmb, colEmb, hdet0⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq hB_rank₀.symm)
  let idxEquiv : (E × Fin n) ≃ Fin nVar :=
    (Equiv.prodCongrLeft fun _ ↦
      (Fintype.equivFin E).trans (finCongr (by rw [Fintype.card_coe, hE]))).trans finProdFinEquiv
  let varEquiv : (E → Fin n → F) ≃ (Fin nVar → F) :=
    (Equiv.curry E (Fin n) F).symm.trans (Equiv.piCongrLeft' (fun _ ↦ F) idxEquiv)
  let Pmat : Matrix (Fin n × Fin L) colTrunc (MvPolynomial (Fin nVar) F) :=
    Matrix.of fun (i, l) c ↦
      match c with
      | Sum.inl (i', d) => if i = i' then MvPolynomial.C ((α l) ^ (d : ℕ)) else 0
      | Sum.inr d =>
        if hl : l ∈ E then
          -(MvPolynomial.X (idxEquiv (⟨l, hl⟩, i)) * MvPolynomial.C ((α l) ^ (d : ℕ)))
        else
          -(MvPolynomial.C ((f i).eval (α l) / g.eval (α l) * (α l) ^ (d : ℕ)))
  let P : MvPolynomial (Fin nVar) F := (Pmat.submatrix rowEmb colEmb).det
  have hP_eval : ∀ yE : E → Fin n → F,
      MvPolynomial.eval (varEquiv yE) P =
        ((glzTruncMatrix df dg e α (glzSpliceY f g α E yE)).submatrix rowEmb colEmb).det := by
    intro yE
    change (MvPolynomial.eval (varEquiv yE)) (Pmat.submatrix rowEmb colEmb).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.map_apply, glzTruncMatrix, id_eq]
    rcases rowEmb a with ⟨i, l⟩
    rcases colEmb b with ⟨i', d⟩ | d
    · dsimp only [Pmat]
      simp only [Matrix.of_apply, glzTruncEmb_inl, glzKeyEqMatrix_apply_inl]
      split_ifs <;> simp
    · dsimp only [Pmat]
      simp only [Matrix.of_apply, glzTruncEmb_inr, glzKeyEqMatrix_apply_inr, Fin.val_castSucc]
      by_cases hl : l ∈ E
      · simp only [hl, ↓reduceDIte, map_neg, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
        rw [glzSpliceY_apply_mem f g α yE hl i]
        simp [varEquiv, Equiv.piCongrLeft'_apply]
      · simp only [hl, ↓reduceDIte, map_neg, MvPolynomial.eval_C]
        rw [glzSpliceY_apply_notMem f g α yE hl i]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have h := hP_eval yE₀
    rw [h0, map_zero] at h
    exact hdet0 h.symm
  have hP_deg : P.totalDegree ≤ dg + e := by
    rw [show P = (Pmat.submatrix rowEmb colEmb).det from rfl, Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans
        ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    have hterm : ∀ b : Fin (Fintype.card colTrunc),
        ((Pmat.submatrix rowEmb colEmb) (σ b) b).totalDegree ≤
          if (colEmb b).isRight then 1 else 0 := fun b ↦ by
      simp only [Matrix.submatrix_apply]
      rcases rowEmb (σ b) with ⟨i, l⟩
      rcases colEmb b with ⟨i', d⟩ | d
      · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Pmat, Matrix.of_apply]
        split_ifs
        · simp only [MvPolynomial.totalDegree_C, le_refl]
        · simp only [MvPolynomial.totalDegree_zero, le_refl]
      · simp only [Sum.isRight_inr, ↓reduceIte, Pmat, Matrix.of_apply]
        split_ifs
        · rw [MvPolynomial.totalDegree_neg]
          exact (MvPolynomial.totalDegree_mul _ _).trans
            (by simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C,
              add_zero, le_refl])
        · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
          exact Nat.zero_le 1
    calc ∑ b : Fin (Fintype.card colTrunc),
            ((Pmat.submatrix rowEmb colEmb) (σ b) b).totalDegree
        ≤ ∑ b : Fin (Fintype.card colTrunc), if (colEmb b).isRight then 1 else 0 :=
          Finset.sum_le_sum fun b _ ↦ hterm b
      _ = (Finset.univ.filter fun b : Fin (Fintype.card colTrunc) ↦ (colEmb b).isRight).card := by
          rw [Finset.card_filter]
      _ = ((Finset.univ.filter fun b : Fin (Fintype.card colTrunc) ↦
            (colEmb b).isRight).image colEmb).card :=
          (Finset.card_image_of_injective _ colEmb.injective).symm
      _ ≤ (Finset.univ.filter fun c : colTrunc ↦ c.isRight).card := by
          refine Finset.card_le_card fun c hc ↦ ?_
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
          simpa using hb
      _ = dg + e := by
          have hflt : (Finset.univ.filter fun c : colTrunc ↦ c.isRight) =
              (Finset.univ : Finset (Fin (dg + e))).image Sum.inr := by
            ext c; rcases c with p | d <;> simp
          rw [hflt, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]
  have hbad_sub : (Finset.univ.filter fun yE : E → Fin n → F ↦
      1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)).image
      varEquiv ⊆
      (Fintype.piFinset fun _ : Fin nVar ↦ (Finset.univ : Finset F)).filter
        fun x ↦ MvPolynomial.eval x P = 0 := by
    intro x hx
    obtain ⟨yE, hyE, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hyE ⊢
    refine ⟨fun _ ↦ trivial, ?_⟩
    rw [hP_eval]
    by_contra hdet_ne
    have hrank_B : Fintype.card colTrunc ≤
        (glzTruncMatrix df dg e α (glzSpliceY f g α E yE)).rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rowEmb, colEmb, hdet_ne⟩
    have hle_B : (glzTruncMatrix df dg e α (glzSpliceY f g α E yE)).rank ≤
        Fintype.card colTrunc :=
      (glzTruncMatrix df dg e α (glzSpliceY f g α E yE)).rank_le_card_width
    have hdim1 :=
      (finrank_ker_glzKeyEqMatrix_eq_one_iff_rank_trunc hE hdf hg_monic hdg
        (fun l _ ↦ hg_ne l) (fun l hl i ↦ glzSpliceY_apply_notMem f g α yE hl i)).mpr
        (by rw [← hcard_trunc]; exact le_antisymm hle_B hrank_B)
    omega
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP_ne0 (Finset.univ : Finset F)
  have hcard_bad : (Finset.univ.filter fun yE : E → Fin n → F ↦
      1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)).card ≤
      ((Fintype.piFinset fun _ : Fin nVar ↦ (Finset.univ : Finset F)).filter
        fun x ↦ MvPolynomial.eval x P = 0).card := by
    rw [← Finset.card_image_of_injective _ varEquiv.injective]
    exact Finset.card_le_card hbad_sub
  have hqpos : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by
    exact_mod_cast (Fintype.card_pos (α := F))
  have hqNpos : (0 : ℚ≥0) < ((Fintype.card F : ℚ≥0) ^ nVar) := pow_pos hqpos nVar
  have hsz' : (((Finset.univ.filter fun yE : E → Fin n → F ↦ 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)).card :
        ℕ) : ℚ≥0) * (Fintype.card F : ℚ≥0) ≤
      ((dg + e : ℕ) : ℚ≥0) * ((Fintype.card F : ℚ≥0) ^ nVar) := by
    have h1 : (((Finset.univ.filter fun yE : E → Fin n → F ↦ 1 < Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)).card :
          ℕ) : ℚ≥0) / ((Fintype.card F : ℚ≥0) ^ nVar) ≤
        ((dg + e : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
      calc (((Finset.univ.filter fun yE : E → Fin n → F ↦ 1 < Module.finrank F
              (LinearMap.ker (glzKeyEqMatrix df dg e α
                (glzSpliceY f g α E yE)).mulVecLin)).card : ℕ) : ℚ≥0) /
              ((Fintype.card F : ℚ≥0) ^ nVar)
          ≤ (((Fintype.piFinset fun _ : Fin nVar ↦ (Finset.univ : Finset F)).filter
              (fun x ↦ MvPolynomial.eval x P = 0)).card : ℚ≥0) /
              ((Fintype.card F : ℚ≥0) ^ nVar) := by gcongr
        _ ≤ (P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
            simpa [Finset.card_univ] using hsz
        _ ≤ ((dg + e : ℕ) : ℚ≥0) / (Fintype.card F : ℚ≥0) := by gcongr
    rwa [div_le_div_iff₀ hqNpos hqpos] at h1
  have hnat : (Finset.univ.filter fun yE : E → Fin n → F ↦ 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)).card *
        Fintype.card F ≤
      (dg + e) * (Fintype.card F) ^ nVar := by exact_mod_cast hsz'
  have hcard_dom : Fintype.card (E → Fin n → F) = (Fintype.card F) ^ nVar := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hE, ← pow_mul,
      mul_comm n e]
  rwa [hcard_dom]

/-- **Theorem 4** (`main.tex:406-409`): under the GLZ assumptions (`1 ≤ n`,
`α` injective, `GCD(f, g) = 1`, `g` monic of degree `dg`, `deg(f_i) ≤ df`, `E.card = e`,
`L ≥ L_GLZ`, and `g(α_l) ≠ 0` for all `l`), when `(y_l)_{l ∈ E}` is drawn uniformly at random
from `E → Fin n → F`, the failure probability that `dim ker M_y > 1` is at most `(dg + e) / q`,
and `dim ker M_y = 1` with probability at least `1 - (dg + e) / q`. -/
theorem glz_unique_kernel_prob_bound {F : Type*} [Field F] [Fintype F] {n L df dg e : ℕ}
    (hn : 1 ≤ n) {α : Fin L → F} (hα : Function.Injective α)
    {f : Fin n → F[X]} {g : F[X]}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    {E : Finset (Fin L)} (hE : E.card = e) (hL : lGLZ n df dg e ≤ L)
    (hg_ne : ∀ l : Fin L, g.eval (α l) ≠ 0) :
    let _mSpace : MeasurableSpace (E → Fin n → F) := ⊤
    let μ : MeasureTheory.Measure (E → Fin n → F) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (E → Fin n → F))
    (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)}).toReal ≤
        ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      1 - ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (μ {yE | Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) =
            1}).toReal := by
  classical
  let _mSpace : MeasurableSpace (E → Fin n → F) := ⊤
  have _ : MeasurableSingletonClass (E → Fin n → F) := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure (E → Fin n → F) :=
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (E → Fin n → F))
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
  have hdom_pos : (0 : ℝ) < (Fintype.card (E → Fin n → F) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := E → Fin n → F))
  have hbad_real :
      (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)}).toReal ≤
        ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Finset.card_univ, div_le_div_iff₀ hdom_pos hqpos]
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast
      glz_finset_card_bound hn hα hcop hg_monic hdg hdf hE hL hg_ne
  refine ⟨hbad_real, ?_⟩
  have _ : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_univ
  have hsum :
      μ {yE | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)} +
      μ {yE | Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) =
          1} = 1 := by
    rw [← compl_finrank_ker_glzKeyEqMatrix_eq_one hE.le hdf hg_monic hdg.le
      (fun l _ ↦ hg_ne l), MeasureTheory.measure_add_measure_compl (s := _)]
    · exact MeasureTheory.measure_univ
    · trivial
  have hsum_real :
      (μ {yE | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)}).toReal +
      (μ {yE | Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) =
          1}).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top μ _)
      (MeasureTheory.measure_ne_top μ _), ENNReal.toReal_one] at this
    exact this
  linarith

/-- For any invertible matrix `U : Matrix.GeneralLinearGroup (Fin n) F` and vector
`b : Fin n → F`, `extractedPointwiseSol U.val b = U.val⁻¹ *ᵥ b`. -/
theorem extractedPointwiseSol_gl_eq_mulVec {F : Type*} [Field F] {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) F) (b : Fin n → F) :
    extractedPointwiseSol U.val b = U.val⁻¹ *ᵥ b := by
  have hrank : U.val.rank = n := by
    have h1 := (Matrix.rank_eq_card_iff_mulVec_injective U.val).mpr fun v w h ↦ by
      have h2 := congrArg (U⁻¹.val *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec] using h2
    rwa [Fintype.card_fin] at h1
  have hdim := (rank_augCoeffMat_eq_of_square b hrank).2
  let v : Fin n ⊕ Unit → F := Sum.elim (U.val⁻¹ *ᵥ b) (fun _ ↦ 1)
  have hv_ker : v ∈ LinearMap.ker (augCoeffMat U.val b).mulVecLin := by
    rw [mem_ker_augCoeffMat_iff]
    simp [v, Matrix.mulVec_mulVec]
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inr ()))
  rw [extractedPointwiseSol_eq_of_finrank_eq_one hdim hv_ker hv_ne]
  ext i
  simp [v]

/-- **Remark 4** (`main.tex:339-341`, black-box pushforward bound): when the
erroneous evaluations `(A_l, b_l)_{l ∈ E}` are drawn uniformly at random from
`E → Matrix.GeneralLinearGroup (Fin n) F × (Fin n → F)`, the normalized kernel vectors
`y_l = extractedPointwiseSol A_l b_l` (`l ∈ E`) are uniformly distributed over `E → Fin n → F`,
so the `(dg + e) / q` failure bound and `1 - (dg + e) / q` success bound hold directly on the
black-box matrix-vector distribution. -/
theorem glz_blackbox_prob_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n L df dg e : ℕ}
    (hn : 1 ≤ n) {α : Fin L → F} (hα : Function.Injective α)
    {f : Fin n → F[X]} {g : F[X]}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    {E : Finset (Fin L)} (hE : E.card = e) (hL : lGLZ n df dg e ≤ L)
    (hg_ne : ∀ l : Fin L, g.eval (α l) ≠ 0) :
    let _mSpace : MeasurableSpace (E → Matrix.GeneralLinearGroup (Fin n) F × (Fin n → F)) := ⊤
    let μ : MeasureTheory.Measure (E → Matrix.GeneralLinearGroup (Fin n) F × (Fin n → F)) :=
      MeasureTheory.Measure.uniformOfFinset Finset.univ
    let extractE : (E → Matrix.GeneralLinearGroup (Fin n) F × (Fin n → F)) → (E → Fin n → F) :=
      fun Ab l ↦ extractedPointwiseSol (Ab l).1.val (Ab l).2
    (μ {Ab | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α
          (glzSpliceY f g α E (extractE Ab))).mulVecLin)}).toReal ≤
        ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      1 - ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (μ {Ab | Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α
            (glzSpliceY f g α E (extractE Ab))).mulVecLin) = 1}).toReal := by
  classical
  let G := Matrix.GeneralLinearGroup (Fin n) F
  let Dom := E → G × (Fin n → F)
  let _mSpace : MeasurableSpace Dom := ⊤
  have _ : MeasurableSingletonClass Dom := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure Dom := MeasureTheory.Measure.uniformOfFinset Finset.univ
  let extractE : Dom → (E → Fin n → F) :=
    fun Ab l ↦ extractedPointwiseSol (Ab l).1.val (Ab l).2
  let eqv : Dom ≃ (E → G) × (E → Fin n → F) :=
    { toFun := fun Ab ↦ (fun l ↦ (Ab l).1, fun l ↦ (Ab l).2)
      invFun := fun p l ↦ (p.1 l, p.2 l)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let shear : ((E → G) × (E → Fin n → F)) ≃ ((E → G) × (E → Fin n → F)) :=
    { toFun := fun p ↦ (p.1, fun l ↦ (p.1 l).val⁻¹ *ᵥ p.2 l)
      invFun := fun p ↦ (p.1, fun l ↦ (p.1 l).val *ᵥ p.2 l)
      left_inv := fun p ↦ Prod.ext rfl (funext fun l ↦ by
        simp [Matrix.mulVec_mulVec])
      right_inv := fun p ↦ Prod.ext rfl (funext fun l ↦ by
        simp [Matrix.mulVec_mulVec]) }
  have hshear_snd : ∀ Ab : Dom, (shear (eqv Ab)).2 = extractE Ab := by
    intro Ab
    ext l i
    exact congrFun (extractedPointwiseSol_gl_eq_mulVec (Ab l).1 (Ab l).2).symm i
  have hcard_meas : ∀ S : Set (E → Fin n → F),
      (μ {Ab : Dom | extractE Ab ∈ S}).toReal =
        let _mY : MeasurableSpace (E → Fin n → F) := ⊤
        (MeasureTheory.Measure.uniformOfFinset
          (Finset.univ : Finset (E → Fin n → F)) S).toReal := by
    intro S
    dsimp only
    let _mY : MeasurableSpace (E → Fin n → F) := ⊤
    have _ : MeasurableSingletonClass (E → Fin n → F) := ⟨fun _ ↦ trivial⟩
    rw [MeasureTheory.Measure.uniformOfFinset_apply, MeasureTheory.Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ, Finset.card_univ]
    have hbij :
        (Finset.univ.filter fun Ab : Dom ↦ extractE Ab ∈ S).card =
          Fintype.card (E → G) *
            (Finset.univ.filter fun yE : E → Fin n → F ↦ yE ∈ S).card := by
      have h1 :
          (Finset.univ.filter fun Ab : Dom ↦ extractE Ab ∈ S).card =
            ((Finset.univ : Finset (E → G)) ×ˢ
              (Finset.univ.filter fun yE : E → Fin n → F ↦ yE ∈ S)).card := by
        refine Finset.card_bij (fun Ab _ ↦ shear (eqv Ab)) ?_ ?_ ?_
        · intro Ab hAb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAb
          rw [Finset.mem_product, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, by rwa [hshear_snd]⟩
        · intro Ab₁ _ Ab₂ _ h
          exact eqv.injective (shear.injective h)
        · intro p hp
          rw [Finset.mem_product, Finset.mem_filter] at hp
          refine ⟨eqv.symm (shear.symm p), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hshear_snd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hp.2.2
      rw [h1, Finset.card_product, Finset.card_univ]
    have hdom_card : Fintype.card Dom = Fintype.card (E → G) * Fintype.card (E → Fin n → F) := by
      rw [Fintype.card_congr eqv, Fintype.card_prod]
    have hG_pos : (0 : ℝ) < (Fintype.card (E → G) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := E → G))
    simp only [Set.mem_ofPred_eq] at hbij ⊢
    rw [hbij, hdom_card, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hG_pos.ne']
  have hmain := glz_unique_kernel_prob_bound hn hα hcop hg_monic hdg hdf hE hL hg_ne
  change
    (μ {Ab : Dom | extractE Ab ∈ {yE | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)}}).toReal ≤
        ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      1 - ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (μ {Ab : Dom | extractE Ab ∈ {yE | Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) =
            1}}).toReal
  rw [hcard_meas {yE | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)},
      hcard_meas {yE | Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) = 1}]
  exact hmain

end MainTheorem

section AlgorithmAndRectangular

variable {K : Type*} [Field K]

/-- **Algorithm 1 (`main.tex:464-480`, Eq. (9) recovery)**: checks whether
`rank M_y = n*(df+e+1) + dg + e`; if so, extracts a nonzero kernel vector `(φ₀, ψ₀)`, normalizes
`ψ` to be monic, computes `Λ = GCD(φ, ψ)`, and returns `some (φ / Λ, ψ / Λ)`, otherwise returning
`none` (`fail`). -/
noncomputable def glzAlgorithmRecover {n L : ℕ} (df dg e : ℕ) (α : Fin L → K)
    (y : Fin L → Fin n → K) : Option ((Fin n → K[X]) × K[X]) :=
  let _ := Classical.decEq K
  let _ :=
    Classical.propDecidable (Nontrivial (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin))
  if (glzKeyEqMatrix df dg e α y).rank = n * (df + e + 1) + (dg + e) then
    if h : Nontrivial (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) then
      let _ := h
      let v := (exists_ne (0 : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)).choose
      let p := kerGlzKeyEqEquiv df dg e α y v
      let c := p.1.2.1.leadingCoeff⁻¹
      let φ : Fin n → K[X] := fun i ↦ (p.1.1 i).1 * Polynomial.C c
      let ψ : K[X] := monicNormalize p.1.2.1
      let lam : K[X] := monicGcd (tupleGcd φ) ψ
      some (fun i ↦ φ i / lam, ψ / lam)
    else
      none
  else
    none

/-- **Algorithm 1 (`main.tex:464-480`) Soundness**: whenever `dim ker M_y = 1` under the GLZ
polynomial assumptions, `glzAlgorithmRecover df dg e α y` succeeds and returns the exact reduced
solution `(f, g)`. -/
theorem glzAlgorithmRecover_eq_some_of_finrank_eq_one {n L df dg e : ℕ}
    {α : Fin L → K} {E : Finset (Fin L)} {f : Fin n → K[X]} {g : K[X]}
    {y : Fin L → Fin n → K}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    (hE : E.card = e)
    (hg_ne : ∀ l : Fin L, l ∉ E → g.eval (α l) ≠ 0)
    (hy : ∀ l : Fin L, l ∉ E → ∀ i : Fin n, y l i = (f i).eval (α l) / g.eval (α l))
    (hdim : Module.finrank K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) = 1) :
    glzAlgorithmRecover df dg e α y = some (f, g) := by
  classical
  have hnull := (glzKeyEqMatrix df dg e α y).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at hnull
  change (glzKeyEqMatrix df dg e α y).rank +
      Module.finrank K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) =
    n * (df + e + 1) + (dg + e + 1) at hnull
  have hrk : (glzKeyEqMatrix df dg e α y).rank = n * (df + e + 1) + (dg + e) := by omega
  have hnt : Nontrivial (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) :=
    Module.nontrivial_of_finrank_eq_succ hdim
  have heq_branch :
      glzAlgorithmRecover df dg e α y =
        let v := (exists_ne (0 : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)).choose
        let p := kerGlzKeyEqEquiv df dg e α y v
        let c := p.1.2.1.leadingCoeff⁻¹
        let φ : Fin n → K[X] := fun i ↦ (p.1.1 i).1 * Polynomial.C c
        let ψ : K[X] := monicNormalize p.1.2.1
        let lam : K[X] := monicGcd (tupleGcd φ) ψ
        some (fun i ↦ φ i / lam, ψ / lam) := by
    unfold glzAlgorithmRecover
    split_ifs
    rfl
  rw [heq_branch]
  set v := (exists_ne (0 : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)).choose
  have hv_ne : v ≠ 0 :=
    (exists_ne (0 : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)).choose_spec
  let v₀ := glzErrorLocatorSolution df dg e α E f g
  have hv₀_ker : v₀ ∈ LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin :=
    glzErrorLocatorSolution_mem_ker hE.le hdf hdg.le hg_ne hy
  have hv₀_ne : (⟨v₀, hv₀_ker⟩ : LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin) ≠ 0 :=
    fun h0 ↦
      glzErrorLocatorSolution_ne_zero df dg e α E f hg_monic (by omega)
        (congrArg Subtype.val h0)
  have htop : (⊤ : Submodule K (LinearMap.ker (glzKeyEqMatrix df dg e α y).mulVecLin)) =
      Submodule.span K {⟨v₀, hv₀_ker⟩} :=
    (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_ne, hdim])).symm
  have hv_mem : v ∈ Submodule.span K {⟨v₀, hv₀_ker⟩} := by
    rw [← htop]
    trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv_mem
  have ha_ne : a ≠ 0 := by
    intro ha0
    subst ha0
    rw [zero_smul] at ha
    exact hv_ne ha.symm
  set p := kerGlzKeyEqEquiv df dg e α y v
  let p₀ := kerGlzKeyEqEquiv df dg e α y ⟨v₀, hv₀_ker⟩
  have hp_eq : p = a • p₀ := by
    simp only [p, p₀, ← map_smul, ha]
  have hp₀_fst : ∀ i : Fin n, (p₀.1.1 i).1 = errorLocator α E * f i := by
    intro i
    have hmul_f : errorLocator α E * f i ∈ Polynomial.degreeLT K (df + e + 1) :=
      mem_degreeLT_succ_of_natDegree_le
        (Polynomial.natDegree_mul_le.trans
          (by have := natDegree_errorLocator α E; have := hdf i; omega))
    have hinv : (Polynomial.degreeLTEquiv K (df + e + 1)).symm
        (fun d ↦ glzErrorLocatorSolution df dg e α E f g (Sum.inl (i, d))) =
        ⟨errorLocator α E * f i, hmul_f⟩ :=
      (Polynomial.degreeLTEquiv K (df + e + 1)).injective
        (by
          rw [LinearEquiv.apply_symm_apply]
          ext d
          rw [glzErrorLocatorSolution_apply_inl]
          rfl)
    have hp₀_val : (p₀.1.1 i) = (Polynomial.degreeLTEquiv K (df + e + 1)).symm
        (fun d ↦ v₀ (Sum.inl (i, d))) :=
      kerGlzKeyEqEquiv_apply_fst df dg e α y ⟨v₀, hv₀_ker⟩ i
    rw [hp₀_val]
    exact congrArg Subtype.val hinv
  have hp₀_snd : p₀.1.2.1 = errorLocator α E * g := by
    have hmul_g : errorLocator α E * g ∈ Polynomial.degreeLT K (dg + e + 1) :=
      mem_degreeLT_succ_of_natDegree_le
        (Polynomial.natDegree_mul_le.trans (by have := natDegree_errorLocator α E; omega))
    have hinv : (Polynomial.degreeLTEquiv K (dg + e + 1)).symm
        (fun d ↦ glzErrorLocatorSolution df dg e α E f g (Sum.inr d)) =
        ⟨errorLocator α E * g, hmul_g⟩ :=
      (Polynomial.degreeLTEquiv K (dg + e + 1)).injective
        (by
          rw [LinearEquiv.apply_symm_apply]
          ext d
          rw [glzErrorLocatorSolution_apply_inr]
          rfl)
    have hp₀_val : p₀.1.2 = (Polynomial.degreeLTEquiv K (dg + e + 1)).symm
        (fun d ↦ v₀ (Sum.inr d)) :=
      kerGlzKeyEqEquiv_apply_snd df dg e α y ⟨v₀, hv₀_ker⟩
    rw [hp₀_val]
    exact congrArg Subtype.val hinv
  have hlamg_monic : (errorLocator α E * g).Monic := (errorLocator_monic α E).mul hg_monic
  have hp2_eq : p.1.2.1 = Polynomial.C a * (errorLocator α E * g) := by
    have h1 : p.1.2.1 = a • p₀.1.2.1 := congrArg (fun x ↦ x.1.2.1) hp_eq
    rwa [hp₀_snd, Polynomial.smul_eq_C_mul] at h1
  have hlc_p2 : p.1.2.1.leadingCoeff = a := by
    rw [hp2_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hlamg_monic.leadingCoeff, mul_one]
  have hψ_eq : monicNormalize p.1.2.1 = errorLocator α E * g := by
    rw [monicNormalize_def, hlc_p2, hp2_eq, mul_comm (Polynomial.C a), mul_assoc,
      ← Polynomial.C_mul, mul_inv_cancel₀ ha_ne, Polynomial.C_1, mul_one]
  have hφ_eq : ∀ i : Fin n, (p.1.1 i).1 * Polynomial.C p.1.2.1.leadingCoeff⁻¹ =
      errorLocator α E * f i := by
    intro i
    have h1 : (p.1.1 i).1 = a • (p₀.1.1 i).1 := congrArg (fun x ↦ (x.1.1 i).1) hp_eq
    rw [hp₀_fst i, Polynomial.smul_eq_C_mul] at h1
    rw [h1, hlc_p2, mul_comm (Polynomial.C a), mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ ha_ne, Polynomial.C_1, mul_one]
  let lam_poly := errorLocator α E
  have hlam_gcd :
      monicGcd (tupleGcd fun i ↦ (p.1.1 i).1 * Polynomial.C p.1.2.1.leadingCoeff⁻¹)
        (monicNormalize p.1.2.1) = lam_poly := by
    simp_rw [hφ_eq, hψ_eq]
    have hdvd_left : lam_poly ∣ tupleGcd fun i ↦ lam_poly * f i :=
      dvd_tupleGcd fun i ↦ dvd_mul_right lam_poly (f i)
    have hdvd_right : lam_poly ∣ lam_poly * g := dvd_mul_right lam_poly g
    have hdvd1 : lam_poly ∣ monicGcd (tupleGcd fun i ↦ lam_poly * f i) (lam_poly * g) :=
      dvd_monicGcd hdvd_left hdvd_right
    have hdvd2 : monicGcd (tupleGcd fun i ↦ lam_poly * f i) (lam_poly * g) ∣ lam_poly := by
      set d := monicGcd (tupleGcd fun i ↦ lam_poly * f i) (lam_poly * g)
      have hd_f : d ∣ lam_poly * tupleGcd f :=
        dvd_mul_tupleGcd fun i ↦
          (monicGcd_dvd_left _ _).trans (tupleGcd_dvd (fun j ↦ lam_poly * f j) i)
      have hd_g : d ∣ lam_poly * g := monicGcd_dvd_right _ _
      obtain ⟨u, v, huv⟩ := (isTupleCoprime_iff_isCoprime f g).mp hcop
      have hbez : lam_poly = u * (lam_poly * tupleGcd f) + v * (lam_poly * g) := by
        calc
          lam_poly = (u * tupleGcd f + v * g) * lam_poly := by rw [huv, one_mul]
          _ = u * (lam_poly * tupleGcd f) + v * (lam_poly * g) := by ring
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_right hd_f u) (dvd_mul_of_dvd_right hd_g v)
    have hmon_gcd : (monicGcd (tupleGcd fun i ↦ lam_poly * f i) (lam_poly * g)).Monic :=
      monic_monicGcd (Or.inr hlamg_monic.ne_zero)
    exact Polynomial.eq_of_monic_of_associated hmon_gcd (errorLocator_monic α E)
      (associated_of_dvd_dvd hdvd2 hdvd1)
  have hlam_ne : lam_poly ≠ 0 := errorLocator_ne_zero α E
  have hpair :
      (fun i ↦ (p.1.1 i).1 * Polynomial.C p.1.2.1.leadingCoeff⁻¹ /
          monicGcd (tupleGcd fun j ↦ (p.1.1 j).1 * Polynomial.C p.1.2.1.leadingCoeff⁻¹)
            (monicNormalize p.1.2.1),
        monicNormalize p.1.2.1 /
          monicGcd (tupleGcd fun j ↦ (p.1.1 j).1 * Polynomial.C p.1.2.1.leadingCoeff⁻¹)
            (monicNormalize p.1.2.1)) = (f, g) := by
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · dsimp only
      rw [hφ_eq i, hlam_gcd, mul_div_cancel_left₀ _ hlam_ne]
    · dsimp only
      rw [hlam_gcd, hψ_eq, mul_div_cancel_left₀ _ hlam_ne]
  exact congrArg Option.some hpair

/-- **Probabilistic Reconstruction Guarantee for Algorithm 1** (`main.tex:464-480`): under the
assumptions of Theorem 4 (`main.tex:406-409`),
`glzAlgorithmRecover df dg e α (glzSpliceY f g α E yE) = some (f, g)` with probability at least
`1 - (dg + e) / q`. -/
theorem glzAlgorithmRecover_prob_success {F : Type*} [Field F] [Fintype F] {n L df dg e : ℕ}
    (hn : 1 ≤ n) {α : Fin L → F} (hα : Function.Injective α)
    {f : Fin n → F[X]} {g : F[X]}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    {E : Finset (Fin L)} (hE : E.card = e) (hL : lGLZ n df dg e ≤ L)
    (hg_ne : ∀ l : Fin L, g.eval (α l) ≠ 0) :
    let _mSpace : MeasurableSpace (E → Fin n → F) := ⊤
    let μ : MeasureTheory.Measure (E → Fin n → F) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (E → Fin n → F))
    1 - ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (μ {yE | glzAlgorithmRecover df dg e α (glzSpliceY f g α E yE) = some (f, g)}).toReal := by
  classical
  let _mSpace : MeasurableSpace (E → Fin n → F) := ⊤
  have _ : MeasurableSingletonClass (E → Fin n → F) := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure (E → Fin n → F) :=
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (E → Fin n → F))
  have _ : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_uniformOfFinset_univ
  have hsub :
      {yE : E → Fin n → F | Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) = 1} ⊆
        {yE : E → Fin n → F |
          glzAlgorithmRecover df dg e α (glzSpliceY f g α E yE) = some (f, g)} := by
    intro yE hyE
    exact glzAlgorithmRecover_eq_some_of_finrank_eq_one hcop hg_monic hdg hdf hE
      (fun l _ ↦ hg_ne l) (fun l hl i ↦ glzSpliceY_apply_notMem f g α yE hl i) hyE
  have hmono :
      (μ {yE : E → Fin n → F | Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin) =
            1}).toReal ≤
        (μ {yE : E → Fin n → F |
          glzAlgorithmRecover df dg e α (glzSpliceY f g α E yE) = some (f, g)}).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_mono hsub)
  exact (glz_unique_kernel_prob_bound hn hα hcop hg_monic hdg hdf hE hL hg_ne).2.trans hmono

/-- Hybrid pointwise vector `glzRectangularY` for rectangular systems `m ≥ n` (Section 3):
uses `extractedPointwiseSol A_l b_l` whenever `rank [A_l | -b_l] = n`, and falls back to
`yFallback l` when `rank [A_l | -b_l] = n + 1`. -/
noncomputable def glzRectangularY {m n L : ℕ}
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K)
    (yFallback : Fin L → Fin n → K) (l : Fin L) : Fin n → K :=
  if (augCoeffMat (A_eval l) (b_eval l)).rank = n then
    extractedPointwiseSol (A_eval l) (b_eval l)
  else
    yFallback l

theorem glzRectangularY_def {m n L : ℕ}
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K)
    (yFallback : Fin L → Fin n → K) (l : Fin L) :
    glzRectangularY A_eval b_eval yFallback l =
      if (augCoeffMat (A_eval l) (b_eval l)).rank = n then
        extractedPointwiseSol (A_eval l) (b_eval l)
      else
        yFallback l :=
  (rfl)

/-- In the rectangular regime `m ≥ n` with `(A_eval l).rank = n`, any index `l` where
`rank [A_l | -b_l] = n + 1` necessarily lies in `errorSet f g α A_eval b_eval`. -/
theorem mem_errorSet_of_rank_augCoeffMat_eq_succ {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hcop : IsTupleCoprime f g) {l : Fin L}
    (hrank : (A_eval l).rank = n)
    (hrankC : (augCoeffMat (A_eval l) (b_eval l)).rank = n + 1) :
    l ∈ errorSet f g α A_eval b_eval := by
  by_contra hl
  have hg_ne : g.eval (α l) ≠ 0 := eval_g_ne_zero_of_not_mem_errorSet hcop hl hrank
  have hev : A_eval l *ᵥ (fun j ↦ (f j).eval (α l)) = g.eval (α l) • b_eval l := by
    simpa [mem_errorSet] using hl
  let v : Fin n ⊕ Unit → K := Sum.elim (fun j ↦ (f j).eval (α l)) (fun _ ↦ g.eval (α l))
  have hv_ker : v ∈ LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin := by
    rw [mem_ker_augCoeffMat_iff]
    simp [v, hev]
  have hv_ne : v ≠ 0 := fun h0 ↦ hg_ne (congrFun h0 (Sum.inr ()))
  rcases rank_augCoeffMat_cases (b_eval l) hrank with ⟨h1, _⟩ | ⟨_, hdim0⟩
  · omega
  · have hbot : LinearMap.ker (augCoeffMat (A_eval l) (b_eval l)).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hdim0
    rw [hbot] at hv_ker
    exact hv_ne ((Submodule.mem_bot K).mp hv_ker)

/-- At every error-free index `l ∉ errorSet f g α A_eval b_eval` with `(A_eval l).rank = n`,
`glzRectangularY` agrees with `fun i ↦ (f i).eval (α l) / g.eval (α l)`. -/
theorem glzRectangularY_eq_of_not_mem_errorSet {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (yFallback : Fin L → Fin n → K) (hcop : IsTupleCoprime f g) {l : Fin L}
    (hl : l ∉ errorSet f g α A_eval b_eval) (hrank : (A_eval l).rank = n) :
    glzRectangularY A_eval b_eval yFallback l = fun i ↦ (f i).eval (α l) / g.eval (α l) := by
  rcases rank_augCoeffMat_cases (b_eval l) hrank with ⟨hrankC, _⟩ | ⟨hrankC, _⟩
  · simp only [glzRectangularY, hrankC, ↓reduceIte]
    exact extractedPointwiseSol_eq_of_not_mem_errorSet hcop hl hrank hrankC
  · exact False.elim (hl (mem_errorSet_of_rank_augCoeffMat_eq_succ hcop hrank hrankC))

/-- **Rectangular Generalization (`m ≥ n`, Section 3, `main.tex:482-484`)**: when `A_l` has full
column rank `n`, any consistent right-hand side `A_l *ᵥ y` yields `rank [A_l | -(A_l *ᵥ y)] = n`
and `extractedPointwiseSol A_l (A_l *ᵥ y) = y`. -/
theorem rank_augCoeffMat_mulVec {m n : ℕ} {A_l : Matrix (Fin m) (Fin n) K}
    (hrank : A_l.rank = n) (y : Fin n → K) :
    (augCoeffMat A_l (A_l *ᵥ y)).rank = n ∧
      extractedPointwiseSol A_l (A_l *ᵥ y) = y := by
  let v : Fin n ⊕ Unit → K := Sum.elim y (fun _ ↦ 1)
  have hv_ker : v ∈ LinearMap.ker (augCoeffMat A_l (A_l *ᵥ y)).mulVecLin := by
    rw [mem_ker_augCoeffMat_iff]
    simp [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inr ()))
  rcases rank_augCoeffMat_cases (A_l *ᵥ y) hrank with ⟨hrk, hdim⟩ | ⟨_, hdim0⟩
  · refine ⟨hrk, ?_⟩
    rw [extractedPointwiseSol_eq_of_finrank_eq_one hdim hv_ker hv_ne]
    ext i
    simp [v]
  · have hbot : LinearMap.ker (augCoeffMat A_l (A_l *ᵥ y)).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hdim0
    rw [hbot] at hv_ker
    exact False.elim (hv_ne ((Submodule.mem_bot K).mp hv_ker))

/-- When `A_l.rank = n` and `(augCoeffMat A_l b_l).rank = n`, `extractedPointwiseSol A_l b_l`
solves `A_l *ᵥ y = b_l`. -/
theorem mulVec_extractedPointwiseSol {m n : ℕ} {A_l : Matrix (Fin m) (Fin n) K}
    {b_l : Fin m → K} (hrank : A_l.rank = n) (hrankC : (augCoeffMat A_l b_l).rank = n) :
    A_l *ᵥ extractedPointwiseSol A_l b_l = b_l := by
  rcases rank_augCoeffMat_cases b_l hrank with ⟨_, hdim⟩ | ⟨hrk', _⟩
  · have hnt : Nontrivial (LinearMap.ker (augCoeffMat A_l b_l).mulVecLin) :=
      Module.nontrivial_of_finrank_eq_succ hdim
    obtain ⟨v, hv_ne⟩ := exists_ne (0 : LinearMap.ker (augCoeffMat A_l b_l).mulVecLin)
    have hmul : A_l *ᵥ (fun i ↦ v.1 (Sum.inl i)) = v.1 (Sum.inr ()) • b_l :=
      sub_eq_zero.mp ((mem_ker_augCoeffMat_iff A_l b_l v.1).mp v.2)
    have hσ_ne : v.1 (Sum.inr ()) ≠ 0 := by
      intro hσ
      have hmul0 : A_l *ᵥ (fun i ↦ v.1 (Sum.inl i)) = 0 := by
        simpa [hσ] using hmul
      have hinj : Function.Injective A_l.mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective A_l).mp (by simpa [Fintype.card_fin] using hrank)
      have hleft0 : (fun i ↦ v.1 (Sum.inl i)) = 0 := hinj (by simpa using hmul0)
      apply hv_ne
      ext x
      rcases x with i | ⟨⟩
      · exact congrFun hleft0 i
      · exact hσ
    rw [extractedPointwiseSol_eq_of_finrank_eq_one hdim v.2 (Subtype.coe_ne_coe.mpr hv_ne)]
    have hdiv_smul :
        (fun i ↦ v.1 (Sum.inl i) / v.1 (Sum.inr ())) =
          (v.1 (Sum.inr ()))⁻¹ • (fun i ↦ v.1 (Sum.inl i)) := by
      ext i
      simp [div_eq_inv_mul]
    rw [hdiv_smul, Matrix.mulVec_smul, hmul, smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
  · omega

/-- **Mixed-Rank Hybrid Splice Identity (`main.tex:482-484`)**: for any rectangular evaluations
`(A_eval, b_eval)` that are full-column-rank and error-free outside `E`, `glzRectangularY` equals
`glzSpliceY` on the hybrid error vector `fun l ↦ glzRectangularY A_eval b_eval yFallback l.1`,
accommodating arbitrary mixed `rank C_l = n` and `rank C_l = n + 1` indices inside `E`. -/
theorem glzRectangularY_eq_glzSpliceY {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (yFallback : Fin L → Fin n → K) (hcop : IsTupleCoprime f g)
    {E : Finset (Fin L)} (hrank : ∀ l ∉ E, (A_eval l).rank = n)
    (hclean : ∀ l ∉ E, l ∉ errorSet f g α A_eval b_eval) :
    glzRectangularY A_eval b_eval yFallback =
      glzSpliceY f g α E (fun l ↦ glzRectangularY A_eval b_eval yFallback l.1) := by
  ext l i
  by_cases hl : l ∈ E
  · rw [glzSpliceY_apply_mem f g α _ hl]
  · rw [glzRectangularY_eq_of_not_mem_errorSet _ hcop (hclean l hl) (hrank l hl),
      glzSpliceY_apply_notMem f g α _ hl i]

/-- **Rectangular Generalization (`m ≥ n`, Section 3, `main.tex:482-484`)**: given error-free
full-column-rank rectangular evaluations `(A₀, b₀)` outside `E`, drawing random full-column-rank
matrices, vectors, and fallback values `(A_l, b_l, yFallback_l)_{l ∈ E}` uniformly over
`E → {A : Matrix (Fin m) (Fin n) F // A.rank = n} × (Fin m → F) × (Fin n → F)` induces the
uniform distribution on `E → Fin n → F` via the hybrid map `glzRectangularY` (handling mixed
`rank C_l = n` and `rank C_l = n + 1` error sites), so `dim ker M_{yRect} > 1` with probability
at most `(dg + e) / q` and Algorithm 1 (`glzAlgorithmRecover`) recovers `(f, g)` with probability
at least `1 - (dg + e) / q`. -/
theorem glz_rectangular_unique_kernel_prob_bound {F : Type*} [Field F] [Fintype F]
    {m n L df dg e : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) {α : Fin L → F}
    (hα : Function.Injective α) {f : Fin n → F[X]} {g : F[X]}
    (hcop : IsTupleCoprime f g) (hg_monic : g.Monic) (hdg : g.natDegree = dg)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df)
    {E : Finset (Fin L)} (hE : E.card = e) (hL : lGLZ n df dg e ≤ L)
    (hg_ne : ∀ l : Fin L, g.eval (α l) ≠ 0)
    {A₀ : Fin L → Matrix (Fin m) (Fin n) F} {b₀ : Fin L → Fin m → F}
    (hrank₀ : ∀ l ∉ E, (A₀ l).rank = n)
    (hclean₀ : ∀ l ∉ E, l ∉ errorSet f g α A₀ b₀) :
    let RectMat := {A : Matrix (Fin m) (Fin n) F // A.rank = n}
    let _decRect : DecidablePred (fun A : Matrix (Fin m) (Fin n) F ↦ A.rank = n) :=
      Classical.decPred _
    let _fRect : Fintype RectMat := Subtype.fintype _
    let _mSpace : MeasurableSpace (E → RectMat × (Fin m → F) × (Fin n → F)) := ⊤
    let μ : MeasureTheory.Measure (E → RectMat × (Fin m → F) × (Fin n → F)) :=
      MeasureTheory.Measure.uniformOfFinset Finset.univ
    let yRect : (E → RectMat × (Fin m → F) × (Fin n → F)) → Fin L → Fin n → F :=
      fun ω ↦
        glzRectangularY
          (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).1.1 else A₀ l)
          (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.1 else b₀ l)
          (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.2 else 0)
    (μ {ω | 1 < Module.finrank F
        (LinearMap.ker (glzKeyEqMatrix df dg e α (yRect ω)).mulVecLin)}).toReal ≤
        ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ∧
      1 - ((dg + e : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        (μ {ω | glzAlgorithmRecover df dg e α (yRect ω) = some (f, g)}).toReal := by
  dsimp only
  let RectMat := {A : Matrix (Fin m) (Fin n) F // A.rank = n}
  let _decRect : DecidablePred (fun A : Matrix (Fin m) (Fin n) F ↦ A.rank = n) :=
    Classical.decPred _
  let _fRect : Fintype RectMat := Subtype.fintype _
  let RectDom := E → RectMat × (Fin m → F) × (Fin n → F)
  let _mSpace : MeasurableSpace RectDom := ⊤
  have _ : MeasurableSingletonClass RectDom := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure RectDom := MeasureTheory.Measure.uniformOfFinset Finset.univ
  have hrect_ne : Nonempty RectMat := by
    let I_mn : Matrix (Fin m) (Fin n) F :=
      Matrix.of fun r c ↦ if r.1 = c.1 then (1 : F) else 0
    have hinj : Function.Injective I_mn.mulVec := by
      intro v w hvw
      ext c
      have hc := congrFun hvw ⟨c.1, lt_of_lt_of_le c.2 hm⟩
      have hrow : ∀ x : Fin n → F, (I_mn *ᵥ x) ⟨c.1, lt_of_lt_of_le c.2 hm⟩ = x c := by
        intro x
        simp only [Matrix.mulVec, dotProduct, I_mn, Matrix.of_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'
          have hne : c'.1 ≠ c.1 := fun h ↦ hc' (Fin.ext h)
          simp [hne.symm]
        · intro hc_mem
          exact False.elim (hc_mem (Finset.mem_univ c))
      simpa [hrow v, hrow w] using hc
    have hrk : I_mn.rank = n := by
      have h1 := (Matrix.rank_eq_card_iff_mulVec_injective I_mn).mpr hinj
      rwa [Fintype.card_fin] at h1
    exact ⟨⟨I_mn, hrk⟩⟩
  let _ : Nonempty RectMat := hrect_ne
  let siteInv : RectMat → ((Fin m → F) × (Fin n → F)) → ((Fin m → F) × (Fin n → F)) :=
    fun A p ↦
      if (augCoeffMat A.1 p.1).rank = n then
        (A.1 *ᵥ p.2, extractedPointwiseSol A.1 p.1)
      else
        p
  have hsiteInv_invol : ∀ A p, siteInv A (siteInv A p) = p := by
    intro A p
    dsimp only [siteInv]
    by_cases hC : (augCoeffMat A.1 p.1).rank = n
    · simp only [hC, ↓reduceIte]
      have h1 := rank_augCoeffMat_mulVec A.2 p.2
      simp only [h1.1, ↓reduceIte, h1.2, mulVec_extractedPointwiseSol A.2 hC]
    · simp only [hC, ↓reduceIte]
  let extractE : RectDom → (E → Fin n → F) :=
    fun ω l ↦ (siteInv (ω l).1 (ω l).2).2
  have hyRect_eq_splice : ∀ ω : RectDom,
      glzRectangularY
        (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).1.1 else A₀ l)
        (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.1 else b₀ l)
        (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.2 else 0) =
        glzSpliceY f g α E (extractE ω) := by
    intro ω
    have hclean_ω :
        ∀ l ∉ E, l ∉ errorSet f g α
          (fun l' ↦ if hl : l' ∈ E then (ω ⟨l', hl⟩).1.1 else A₀ l')
          (fun l' ↦ if hl : l' ∈ E then (ω ⟨l', hl⟩).2.1 else b₀ l') := by
      intro l hl hmem
      apply hclean₀ l hl
      rw [mem_errorSet] at hmem ⊢
      simpa [hl] using hmem
    have hrank_ω :
        ∀ l ∉ E, (if hl : l ∈ E then (ω ⟨l, hl⟩).1.1 else A₀ l).rank = n := by
      intro l hl
      simpa [hl] using hrank₀ l hl
    rw [glzRectangularY_eq_glzSpliceY _ hcop hrank_ω hclean_ω]
    congr 1
    ext l i
    by_cases hC : (augCoeffMat (ω l).1.1 (ω l).2.1).rank = n <;>
      simp [glzRectangularY, extractE, siteInv, l.2, hC]
  let eqv : RectDom ≃ ((E → RectMat) × (E → (Fin m → F))) × (E → Fin n → F) :=
    { toFun := fun ω ↦
        ((fun l ↦ (ω l).1, fun l ↦ (siteInv (ω l).1 (ω l).2).1), extractE ω)
      invFun := fun p l ↦
        (p.1.1 l, siteInv (p.1.1 l) (p.1.2 l, p.2 l))
      left_inv := fun ω ↦ by
        funext l
        exact Prod.ext rfl (hsiteInv_invol (ω l).1 (ω l).2)
      right_inv := fun p ↦ by
        refine Prod.ext (Prod.ext rfl (funext fun l ↦ ?_)) (funext fun l ↦ ?_)
        · exact congrArg Prod.fst (hsiteInv_invol (p.1.1 l) (p.1.2 l, p.2 l))
        · exact congrArg Prod.snd (hsiteInv_invol (p.1.1 l) (p.1.2 l, p.2 l)) }
  have hcard_meas : ∀ S : Set (E → Fin n → F),
      (μ {ω : RectDom | extractE ω ∈ S}).toReal =
        let _mY : MeasurableSpace (E → Fin n → F) := ⊤
        (MeasureTheory.Measure.uniformOfFinset
          (Finset.univ : Finset (E → Fin n → F)) S).toReal := by
    intro S
    classical
    dsimp only
    let _mY : MeasurableSpace (E → Fin n → F) := ⊤
    have _ : MeasurableSingletonClass (E → Fin n → F) := ⟨fun _ ↦ trivial⟩
    rw [MeasureTheory.Measure.uniformOfFinset_apply, MeasureTheory.Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ, Finset.card_univ]
    have hbij :
        (Finset.univ.filter fun ω : RectDom ↦ extractE ω ∈ S).card =
          Fintype.card ((E → RectMat) × (E → (Fin m → F))) *
            (Finset.univ.filter fun yE : E → Fin n → F ↦ yE ∈ S).card := by
      have h1 :
          (Finset.univ.filter fun ω : RectDom ↦ extractE ω ∈ S).card =
            ((Finset.univ : Finset ((E → RectMat) × (E → (Fin m → F)))) ×ˢ
              (Finset.univ.filter fun yE : E → Fin n → F ↦ yE ∈ S)).card := by
        refine Finset.card_bij (fun ω _ ↦ eqv ω) ?_ ?_ ?_
        · intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
          rw [Finset.mem_product, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, hω⟩
        · intro ω₁ _ ω₂ _ h
          exact eqv.injective h
        · intro p hp
          rw [Finset.mem_product, Finset.mem_filter] at hp
          refine ⟨eqv.symm p, ?_, eqv.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp2 : extractE (eqv.symm p) = p.2 := congrArg Prod.snd (eqv.apply_symm_apply p)
          rw [hp2]
          exact hp.2.2
      rw [h1, Finset.card_product, Finset.card_univ]
    have hdom_card :
        Fintype.card RectDom =
          Fintype.card ((E → RectMat) × (E → (Fin m → F))) * Fintype.card (E → Fin n → F) := by
      rw [Fintype.card_congr eqv]
      exact Fintype.card_prod _ _
    have hfib_pos : (0 : ℝ) < (Fintype.card ((E → RectMat) × (E → (Fin m → F))) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := (E → RectMat) × (E → (Fin m → F))))
    simp only [Set.mem_ofPred_eq] at hbij ⊢
    rw [hbij, hdom_card, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hfib_pos.ne']
  have h1 := (glz_unique_kernel_prob_bound hn hα hcop hg_monic hdg hdf hE hL hg_ne).1
  have h2 := glzAlgorithmRecover_prob_success hn hα hcop hg_monic hdg hdf hE hL hg_ne
  dsimp only at h1 h2
  have hev1 :
      {ω : RectDom | 1 < Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α
            (glzRectangularY
              (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).1.1 else A₀ l)
              (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.1 else b₀ l)
              (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.2 else 0))).mulVecLin)} =
        {ω : RectDom | extractE ω ∈ {yE : E → Fin n → F | 1 < Module.finrank F
          (LinearMap.ker (glzKeyEqMatrix df dg e α (glzSpliceY f g α E yE)).mulVecLin)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hyRect_eq_splice ω]
  have hev2 :
      {ω : RectDom | glzAlgorithmRecover df dg e α
          (glzRectangularY
            (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).1.1 else A₀ l)
            (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.1 else b₀ l)
            (fun l ↦ if hl : l ∈ E then (ω ⟨l, hl⟩).2.2 else 0)) = some (f, g)} =
        {ω : RectDom | extractE ω ∈ {yE : E → Fin n → F |
          glzAlgorithmRecover df dg e α (glzSpliceY f g α E yE) = some (f, g)}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hyRect_eq_splice ω]
  rw [hev1, hev2, hcard_meas, hcard_meas]
  exact ⟨h1, h2⟩

end AlgorithmAndRectangular

end Papers.arxiv_1907_04401
