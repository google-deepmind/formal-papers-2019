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

public import Papers.arxiv_1904_06562.Comparison
public import Papers.arxiv_1904_06562.KappaBounds

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Qubit Channel Examples for Quantum Chi-Square SDPI (`arXiv:1904.06562`)

Explicit SDPI constants and sensitivity examples on single-qubit QC channels and the depolarizing
channel (`arXiv:1904.06562v2`, §5, lines 1270–1396).

## Main declarations

- Qubit state & Pauli form: `qubitState`, `qubitState_isDensityMatrix`, `qubitState_posDef`,
  `qubitTransverseWeight`, `qubitTransverseWeight_eq_left`, `qubitTransverseWeight_eq_right`,
  `qubitTransverseWeight_pos`, `qubitTracelessMat`,
  `eq_qubitTracelessMat_of_isHermitian_trace_zero`, `existsUnique_qubitTracelessMat`,
  `hsInner_qubitTracelessMat_omegaOp`.
- Binary QC & BSC: `sdpiConst_qubitQC`, `bscPOVM`, `bscPOVM_isPOVM`, `sdpiConst_bsc`,
  `sdpiConst_bsc_le`, `sdpiConst_bsc_zero`.
- Pauli-$X$ QC: `pauliXPOVM`, `pauliXPOVM_isPOVM`, `sdpiConst_qc_pauliX`, `sdpiConst_qc_pauliX_le`,
  `sdpiConst_qc_pauliX_kappaMin`, `sdpiConst_qc_pauliX_ge`, `sdpiConst_qc_pauliX_kappaMax`.
- Depolarizing (§5.2): `depolarizingChannel_isQuantumChannel`, `depolarizingChannel_qubitState`,
  `depolarizingChannel_qubitTracelessMat`, `sdpiRatio_depolarizing`,
  `sdpiRatio_depolarizing_eq_of_ne_zero`, `sdpiConst_depolarizing_eq_max`,
  `sdpiConst_depolarizing_of_ge`, `sdpiConst_depolarizing`, `sdpiConst_depolarizing_of_le`.

## Source correspondence

`main.tex` (`arXiv:1904.06562v2`): ,
,  (1270–1303);
 (1304–1315);  (1320–1331);
 (1334–1351); §5.2 Depolarizing channel (1380–1396).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_1904_06562

/-! ### 1. Qubit Reference State $\sigma(s)$, Weight $c_s$, and Traceless Pauli Form -/

section QubitBasics

/-- Single-qubit reference state $\sigma(s) = \frac{1}{2}(\mathbb{I}_2 + s\sigma_Z)$ (§5). -/
def qubitState (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (pauliI + (s : ℂ) • pauliZ)

/-- Definitional expansion of `qubitState`. -/
theorem qubitState_def (s : ℝ) :
    qubitState s = (2⁻¹ : ℂ) • (pauliI + (s : ℂ) • pauliZ) := by rfl

/-- Diagonal matrix representation of `qubitState s`. -/
theorem qubitState_eq_diagonal (s : ℝ) :
    qubitState s = Matrix.diagonal ![(((1 + s) / 2 : ℝ) : ℂ), (((1 - s) / 2 : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qubitState_def, pauliI_def, pauliZ_eq] <;> ring

/-- `qubitState s` is a density matrix whenever `s ∈ [-1, 1]`. -/
theorem qubitState_isDensityMatrix {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (qubitState s).IsDensityMatrix := by
  rw [qubitState_eq_diagonal, Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun i ↦ ?_, ?_⟩
  · fin_cases i <;> exact Complex.zero_le_real.mpr (by linarith [hs.1, hs.2])
  · simp only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_add, show (1 + s) / 2 + (1 - s) / 2 = 1 by ring, Complex.ofReal_one]

/-- `qubitState s` is positive definite whenever `s ∈ (-1, 1)`. -/
theorem qubitState_posDef {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : (qubitState s).PosDef := by
  rw [qubitState_eq_diagonal]; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i <;>
    exact Complex.zero_lt_real.mpr (by linarith [hs.1, hs.2])

/-- Transverse metric coefficient $c_s$ (Eq. `eqn::qc_channel_c_s`). -/
def qubitTransverseWeight (κ : ℝ → ℝ) (s : ℝ) : ℝ :=
  κ ((1 + s) / (1 - s)) * (2 / (1 - s)) + κ ((1 - s) / (1 + s)) * (2 / (1 + s))

/-- Definitional expansion of `qubitTransverseWeight`. -/
theorem qubitTransverseWeight_def (κ : ℝ → ℝ) (s : ℝ) : qubitTransverseWeight κ s =
    κ ((1 + s) / (1 - s)) * (2 / (1 - s)) + κ ((1 - s) / (1 + s)) * (2 / (1 + s)) := by rfl

/-- Evaluation of `qubitTransverseWeight`. -/
@[simp, grind =] theorem qubitTransverseWeight_apply (κ : ℝ → ℝ) (s : ℝ) :
    qubitTransverseWeight κ s =
      κ ((1 + s) / (1 - s)) * (2 / (1 - s)) + κ ((1 - s) / (1 + s)) * (2 / (1 + s)) := by rfl

/-- Left form $c_s = \frac{4}{1 - s}\kappa\bigl(\frac{1 + s}{1 - s}\bigr)$
(`eqn::qc_channel_c_s`). -/
theorem qubitTransverseWeight_eq_left {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    qubitTransverseWeight κ s = 4 / (1 - s) * κ ((1 + s) / (1 - s)) := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have hsym := (isOperatorKappa_iff.mp hκ).2.2.2 _ (div_pos h1s h1ms)
  rw [inv_div] at hsym; rw [qubitTransverseWeight_apply, ← hsym]
  field_simp [h1s.ne', h1ms.ne']; ring

/-- Right form $c_s = \frac{4}{1 + s}\kappa\bigl(\frac{1 - s}{1 + s}\bigr)$
(`eqn::qc_channel_c_s`). -/
theorem qubitTransverseWeight_eq_right {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    qubitTransverseWeight κ s = 4 / (1 + s) * κ ((1 - s) / (1 + s)) := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have hsym := (isOperatorKappa_iff.mp hκ).2.2.2 _ (div_pos h1ms h1s)
  rw [inv_div] at hsym; rw [qubitTransverseWeight_apply, ← hsym]
  field_simp [h1s.ne', h1ms.ne']; ring

/-- Strict positivity $c_s > 0$ for $\kappa \in \mathcal{K}$ and $s \in (-1, 1)$. -/
theorem qubitTransverseWeight_pos {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : 0 < qubitTransverseWeight κ s := by
  rw [qubitTransverseWeight_eq_left hκ hs]
  exact mul_pos (div_pos (by norm_num) (by linarith [hs.2]))
    ((isOperatorKappa_iff.mp hκ).1 _ (div_pos (by linarith [hs.1]) (by linarith [hs.2])))

/-- Real-coordinate Pauli parameterization $A = a_x\sigma_X + a_y\sigma_Y + a_z\sigma_Z$. -/
def qubitTracelessMat (ax ay az : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ax : ℂ) • pauliX + (ay : ℂ) • pauliY + (az : ℂ) • pauliZ

/-- Definitional expansion of `qubitTracelessMat`. -/
theorem qubitTracelessMat_def (ax ay az : ℝ) : qubitTracelessMat ax ay az =
    (ax : ℂ) • pauliX + (ay : ℂ) • pauliY + (az : ℂ) • pauliZ := by rfl

/-- Explicit $2 \times 2$ entries of `qubitTracelessMat`. -/
theorem qubitTracelessMat_eq (ax ay az : ℝ) : qubitTracelessMat ax ay az =
    !![(az : ℂ), (ax : ℂ) - I * (ay : ℂ); (ax : ℂ) + I * (ay : ℂ), -(az : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qubitTracelessMat_def, pauliX_eq, pauliY_eq, pauliZ_eq] <;> ring

/-- Identification of `qubitTracelessMat` with `TauCeti.pauli`. -/
theorem qubitTracelessMat_eq_pauli (ax ay az : ℝ) :
    qubitTracelessMat ax ay az = TauCeti.pauli ![ax, ay, az] := by
  rw [qubitTracelessMat_eq, TauCeti.pauli_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Every `qubitTracelessMat ax ay az` is Hermitian. -/
theorem qubitTracelessMat_isHermitian (ax ay az : ℝ) :
    (qubitTracelessMat ax ay az).IsHermitian := by
  rw [qubitTracelessMat_eq_pauli]; exact TauCeti.isHermitian_pauli _

/-- Every `qubitTracelessMat ax ay az` has trace `0`. -/
@[simp]
theorem qubitTracelessMat_trace (ax ay az : ℝ) : (qubitTracelessMat ax ay az).trace = 0 := by
  rw [qubitTracelessMat_eq_pauli]; exact TauCeti.trace_pauli _

/-- Every traceless Hermitian $2 \times 2$ matrix equals `qubitTracelessMat` at
`((A 0 1).re, -(A 0 1).im, (A 0 0).re)`. -/
theorem eq_qubitTracelessMat_of_isHermitian_trace_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (htr : A.trace = 0) :
    A = qubitTracelessMat (A 0 1).re (-(A 0 1).im) (A 0 0).re := by
  have h10 : A 1 0 = star (A 0 1) := by simpa using (hA.apply 1 0).symm
  have hcoord : TauCeti.pauliCoord A = ![(A 0 1).re, -(A 0 1).im, (A 0 0).re] := by
    rw [TauCeti.pauliCoord_apply, h10]; ext i; fin_cases i <;> simp
  rw [qubitTracelessMat_eq_pauli, ← hcoord]; exact (TauCeti.pauli_pauliCoord hA htr).symm

/-- Injectivity of `(ax, ay, az) ↦ qubitTracelessMat ax ay az`. -/
theorem qubitTracelessMat_inj {ax₁ ay₁ az₁ ax₂ ay₂ az₂ : ℝ}
    (h : qubitTracelessMat ax₁ ay₁ az₁ = qubitTracelessMat ax₂ ay₂ az₂) :
    ax₁ = ax₂ ∧ ay₁ = ay₂ ∧ az₁ = az₂ := by
  rw [qubitTracelessMat_eq_pauli, qubitTracelessMat_eq_pauli] at h
  have hinj := TauCeti.pauli_injective h; exact ⟨congrFun hinj 0, congrFun hinj 1, congrFun hinj 2⟩

/-- `qubitTracelessMat ax ay az = 0` iff `ax = 0 ∧ ay = 0 ∧ az = 0`. -/
@[simp] theorem qubitTracelessMat_eq_zero_iff (ax ay az : ℝ) :
    qubitTracelessMat ax ay az = 0 ↔ ax = 0 ∧ ay = 0 ∧ az = 0 := by
  refine ⟨fun h ↦ qubitTracelessMat_inj (by simpa [qubitTracelessMat_def] using h), ?_⟩
  rintro ⟨rfl, rfl, rfl⟩; simp [qubitTracelessMat_def]

/-- Unique Pauli representation of every traceless Hermitian $2 \times 2$ matrix. -/
theorem existsUnique_qubitTracelessMat {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (htr : A.trace = 0) :
    ∃! v : ℝ × ℝ × ℝ, qubitTracelessMat v.1 v.2.1 v.2.2 = A := by
  refine ⟨((A 0 1).re, -(A 0 1).im, (A 0 0).re),
    (eq_qubitTracelessMat_of_isHermitian_trace_zero hA htr).symm, ?_⟩
  rintro ⟨ax, ay, az⟩ hv
  obtain ⟨h1, h2, h3⟩ := qubitTracelessMat_inj
    (hv.trans (eq_qubitTracelessMat_of_isHermitian_trace_zero hA htr))
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma omegaOp_diagonal_entry {m : Type*} [Fintype m] [DecidableEq m] (κ : ℝ → ℝ)
    {lam : m → ℝ} (hlam : ∀ j, 0 < lam j) (X : Matrix m m ℂ) (j k : m) :
    omegaOp κ (Matrix.diagonal fun i ↦ (lam i : ℂ)) X j k =
      ((κ (lam j / lam k) / lam k : ℝ) : ℂ) * X j k := by
  let σ : Matrix m m ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hσ : σ.PosDef := Matrix.PosDef.diagonal fun i ↦ Complex.zero_lt_real.mpr (hlam i)
  let v := EuclideanSpace.basisFun m ℂ
  have hv : ∀ i, σ *ᵥ ⇑(v i) = (lam i : ℂ) • ⇑(v i) := fun i ↦ by
    ext q; simp only [σ, v, Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.smul_apply, smul_eq_mul]; by_cases hqi : q = i <;> simp [hqi]
  rw [omegaOp_eq_sum_eigenbasis κ hσ v lam hv]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hbasis (a b : m) : (Matrix.vecMulVec (⇑(v a)) (star ⇑(v a)) * X *
      Matrix.vecMulVec (⇑(v b)) (star ⇑(v b))) j k = if a = j ∧ b = k then X j k else 0 := by
    simp only [v, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single b (fun r _ hr ↦ by simp [hr]) (by simp),
      Finset.sum_eq_single a (fun r _ hr ↦ by simp [hr]) (by simp)]
    by_cases haj : a = j <;> by_cases hbk : b = k <;> simp [haj, hbk]
  simp_rw [hbasis]
  rw [Finset.sum_eq_single j (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha]) (by simp),
    Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (by simp)]; simp

/-- Exact quadratic form $\langle A, \Omega_{\sigma(s)}^{\kappa}(A)\rangle_{\mathrm{HS}}$
(`main.tex:1297`). -/
theorem hsInner_qubitTracelessMat_omegaOp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (ax ay az : ℝ) :
    RCLike.re (hsInner (qubitTracelessMat ax ay az)
        (omegaOp κ (qubitState s) (qubitTracelessMat ax ay az))) =
      qubitTransverseWeight κ s * (ax ^ 2 + ay ^ 2) + 4 / (1 - s ^ 2) * az ^ 2 := by
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  let lam : Fin 2 → ℝ := ![(1 + s) / 2, (1 - s) / 2]
  have hlam : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> positivity
  have hdiag : qubitState s = Matrix.diagonal fun i ↦ (lam i : ℂ) := by
    rw [qubitState_eq_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [lam]
  have hk1 := (isOperatorKappa_iff.mp hκ).2.2.1
  have h00 : κ (lam 0 / lam 0) / lam 0 = 2 / (1 + s) := by
    rw [div_self (hlam 0).ne', hk1]; dsimp [lam]; field_simp [h1s.ne']
  have h11 : κ (lam 1 / lam 1) / lam 1 = 2 / (1 - s) := by
    rw [div_self (hlam 1).ne', hk1]; dsimp [lam]; field_simp [h1ms.ne']
  have h01 : κ (lam 0 / lam 1) / lam 1 = κ ((1 + s) / (1 - s)) * (2 / (1 - s)) := by
    dsimp [lam]; rw [div_div_div_cancel_right₀ two_ne_zero]; field_simp [h1ms.ne']
  have h10 : κ (lam 1 / lam 0) / lam 0 = κ ((1 - s) / (1 + s)) * (2 / (1 + s)) := by
    dsimp [lam]; rw [div_div_div_cancel_right₀ two_ne_zero]; field_simp [h1s.ne']
  have hc1 (c : ℝ) : ((ax : ℂ) - I * (ay : ℂ)) * ((c : ℂ) * ((ax : ℂ) + I * (ay : ℂ))) =
      ((c * (ax ^ 2 + ay ^ 2) : ℝ) : ℂ) := by push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hc2 (c : ℝ) : ((ax : ℂ) + I * (ay : ℂ)) * ((c : ℂ) * ((ax : ℂ) - I * (ay : ℂ))) =
      ((c * (ax ^ 2 + ay ^ 2) : ℝ) : ℂ) := by push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hd (c : ℝ) : (az : ℂ) * ((c : ℂ) * (az : ℂ)) = ((c * az ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hdn (c : ℝ) : (-(az : ℂ)) * ((c : ℂ) * (-(az : ℂ))) = ((c * az ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsInner_apply, (qubitTracelessMat_isHermitian ax ay az).eq, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hdiag,
    omegaOp_diagonal_entry κ hlam _ 0 0, omegaOp_diagonal_entry κ hlam _ 0 1,
    omegaOp_diagonal_entry κ hlam _ 1 0, omegaOp_diagonal_entry κ hlam _ 1 1,
    h00, h11, h01, h10, qubitTracelessMat_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hc1, hc2, hd, hdn, ← Complex.ofReal_add, RCLike.re_to_complex,
    Complex.ofReal_re]
  rw [qubitTransverseWeight_apply]; field_simp [h1s.ne', h1ms.ne', h1s2]; ring

end QubitBasics

/-! ### 2. Binary Qubit QC Channels (`subsec::qc_channel`, `eqn::sdpi_const_qc`) -/

section QubitQC

private lemma posSemidef_re_trace_mul_qubitState_pos {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hAne : A ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < RCLike.re (A * qubitState s).trace := by
  have h00_nn : 0 ≤ (A 0 0).re := by
    simpa [dotProduct, Matrix.mulVec] using hA.re_dotProduct_nonneg (Pi.single 0 1)
  have h11_nn : 0 ≤ (A 1 1).re := by
    simpa [dotProduct, Matrix.mulVec] using hA.re_dotProduct_nonneg (Pi.single 1 1)
  have htr : RCLike.re (A * qubitState s).trace =
      (1 + s) / 2 * (A 0 0).re + (1 - s) / 2 * (A 1 1).re := by
    rw [qubitState_eq_diagonal, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [RCLike.re_to_complex]; ring
  rw [htr]
  refine (add_nonneg (mul_nonneg (by linarith [hs.1]) h00_nn)
    (mul_nonneg (by linarith [hs.2]) h11_nn)).lt_of_ne' fun hz ↦ hAne <| hA.trace_eq_zero_iff.mp ?_
  have h00 : (A 0 0).re = 0 := by nlinarith [hs.1, hs.2]
  have h11 : (A 1 1).re = 0 := by nlinarith [hs.1, hs.2]
  have him (i : Fin 2) : (A i i).im = 0 := by
    have := congrArg Complex.im (hA.isHermitian.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  rw [Matrix.trace_fin_two]; exact Complex.ext (by simp [h00, h11]) (by simp [him 0, him 1])

private lemma qubitTracelessMat_quad_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {ax ay az : ℝ} (hAne : qubitTracelessMat ax ay az ≠ 0) :
    0 < c * (ax ^ 2 + ay ^ 2) + d * az ^ 2 := by
  have hxyz : 0 < ax ^ 2 + ay ^ 2 + az ^ 2 := lt_of_le_of_ne (by positivity) fun h0 ↦ hAne <|
    (qubitTracelessMat_eq_zero_iff ax ay az).mpr ⟨by nlinarith [sq_nonneg ay, sq_nonneg az],
      by nlinarith [sq_nonneg ax, sq_nonneg az], by nlinarith [sq_nonneg ax, sq_nonneg ay]⟩
  exact (mul_pos (lt_min hc hd) hxyz).trans_le (by
    nlinarith [min_le_left c d, min_le_right c d, sq_nonneg ax, sq_nonneg ay, sq_nonneg az])

private lemma cauchy_schwarz_three_weight {c d fx fy fz ax ay az : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (fx * ax + fy * ay + fz * az) ^ 2 ≤
      (fx ^ 2 / c + fy ^ 2 / c + fz ^ 2 / d) * (c * (ax ^ 2 + ay ^ 2) + d * az ^ 2) := by
  rw [← sub_nonneg, show (fx ^ 2 / c + fy ^ 2 / c + fz ^ 2 / d) *
      (c * (ax ^ 2 + ay ^ 2) + d * az ^ 2) - (fx * ax + fy * ay + fz * az) ^ 2 =
      (fx * ay - fy * ax) ^ 2 + ((d * fx * az - c * fz * ax) ^ 2 +
        (d * fy * az - c * fz * ay) ^ 2) / (c * d) by field_simp [hc.ne', hd.ne']; ring]
  positivity

/-- Eq. `eqn::sdpi_const_qc`: closed-form $\chi^2_{\kappa}$ SDPI constant of a binary qubit QC
channel `qcChannel F ψ` at `qubitState s` (`arXiv:1904.06562`, §5.1). -/
theorem sdpiConst_qubitQC {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hF : Matrix.IsPOVM F)
    {f0 fx fy fz : ℝ}
    (hF0 : F 0 = (f0 : ℂ) • pauliI + (fx : ℂ) • pauliX + (fy : ℂ) • pauliY + (fz : ℂ) • pauliZ)
    (hF0ne : F 0 ≠ 0) (hF1ne : F 1 ≠ 0)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    sdpiConst κ (qcChannel F ψ) (qubitState s) =
      (4 / ((f0 + s * fz) * (1 - f0 - s * fz))) *
        (fx ^ 2 / qubitTransverseWeight κ s + fy ^ 2 / qubitTransverseWeight κ s +
          fz ^ 2 / (4 / (1 - s ^ 2))) := by
  have hFne : ∀ j : Fin 2, F j ≠ 0 := fun j ↦ by fin_cases j <;> assumption
  have hσ_dm := qubitState_isDensityMatrix ⟨hs.1.le, hs.2.le⟩
  have hσ_pd := qubitState_posDef hs
  have hE := qcChannel_isQuantumChannel hF ψ
  have hEσ := (qcChannel_posDef_iff hF ψ hσ_pd).mpr hFne
  have hF1 : F 1 = 1 - F 0 := by
    have hsum := hF.2; rw [Fin.sum_univ_two] at hsum; exact eq_sub_of_add_eq' hsum
  have htr0_σ : (F 0 * qubitState s).trace = ((f0 + s * fz : ℝ) : ℂ) := by
    rw [hF0, qubitState_eq_diagonal, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [pauliI_def, pauliX_eq, pauliY_eq, pauliZ_eq]; ring
  have htr1_σ : (F 1 * qubitState s).trace = ((1 - f0 - s * fz : ℝ) : ℂ) := by
    rw [hF1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ_dm.trace, htr0_σ]; push_cast; ring
  have hp0 : 0 < f0 + s * fz := by
    simpa [htr0_σ] using posSemidef_re_trace_mul_qubitState_pos (hF.1 0) hF0ne hs
  have hp1 : 0 < 1 - f0 - s * fz := by
    simpa [htr1_σ] using posSemidef_re_trace_mul_qubitState_pos (hF.1 1) hF1ne hs
  have hcs := qubitTransverseWeight_pos hκ hs
  have hds : 0 < 4 / (1 - s ^ 2) := div_pos (by norm_num) (by nlinarith [hs.1, hs.2])
  let cs := qubitTransverseWeight κ s; let ds := 4 / (1 - s ^ 2)
  let rhs := (4 / ((f0 + s * fz) * (1 - f0 - s * fz))) *
    (fx ^ 2 / cs + fy ^ 2 / cs + fz ^ 2 / ds)
  have hratio (ax ay az : ℝ) :
      sdpiRatio κ (qcChannel F ψ) (qubitState s) (qubitTracelessMat ax ay az) =
        (4 / ((f0 + s * fz) * (1 - f0 - s * fz)) * (fx * ax + fy * ay + fz * az) ^ 2) /
          (cs * (ax ^ 2 + ay ^ 2) + ds * az ^ 2) := by
    have hnum : RCLike.re (hsInner (qcChannel F ψ (qubitTracelessMat ax ay az))
          (omegaOp κ (qcChannel F ψ (qubitState s))
            (qcChannel F ψ (qubitTracelessMat ax ay az)))) =
        4 / ((f0 + s * fz) * (1 - f0 - s * fz)) * (fx * ax + fy * ay + fz * az) ^ 2 := by
      rw [hsInner_qcChannel_omegaOp hκ hF hFne ψ hσ_pd, map_sum, Fin.sum_univ_two]
      have hA0 : (F 0 * qubitTracelessMat ax ay az).trace =
          ((2 * (fx * ax + fy * ay + fz * az) : ℝ) : ℂ) := by
        rw [hF0, qubitTracelessMat_eq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [pauliI_def, pauliX_eq, pauliY_eq, pauliZ_eq]; ring_nf; simp only [Complex.I_sq]; ring
      have hA1 : (F 1 * qubitTracelessMat ax ay az).trace =
          ((-2 * (fx * ax + fy * ay + fz * az) : ℝ) : ℂ) := by
        rw [hF1, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, qubitTracelessMat_trace,
          zero_sub, hA0]; push_cast; ring
      rw [htr0_σ, htr1_σ, hA0, hA1]
      simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      rw [div_add_div _ _ hp0.ne' hp1.ne']; ring
    rw [sdpiRatio_def, hnum, hsInner_qubitTracelessMat_omegaOp hκ hs]
  have hupper : sdpiConst κ (qcChannel F ψ) (qubitState s) ≤ rhs := by
    rw [sdpiConst_eq_sSup_sdpiRatio hκ (qcChannel F ψ) hσ_dm hσ_pd hEσ]
    refine Real.sSup_le ?_ (by positivity)
    rintro r ⟨A, hAh, hAtr, hAne, rfl⟩
    obtain ⟨⟨ax, ay, az⟩, hAeq, -⟩ := existsUnique_qubitTracelessMat hAh hAtr
    rw [← hAeq, hratio, div_le_iff₀ (qubitTracelessMat_quad_pos hcs hds (by rwa [hAeq]))]
    have hpref := div_pos (by norm_num : (0 : ℝ) < 4) (mul_pos hp0 hp1)
    exact (mul_le_mul_of_nonneg_left (cauchy_schwarz_three_weight hcs hds) hpref.le).trans_eq
      (by dsimp [rhs]; ring)
  have hlower : rhs ≤ sdpiConst κ (qcChannel F ψ) (qubitState s) := by
    by_cases hf0 : fx = 0 ∧ fy = 0 ∧ fz = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hf0
      simpa [rhs] using sdpiConst_nonneg hκ (qcChannel F ψ) hσ_dm hσ_pd hEσ
    · let A := qubitTracelessMat (fx / cs) (fy / cs) (fz / ds)
      have hAne : A ≠ 0 := fun h0 ↦ by
        rw [qubitTracelessMat_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff, div_eq_zero_iff] at h0
        exact hf0 ⟨h0.1.resolve_right hcs.ne', h0.2.1.resolve_right hcs.ne',
          h0.2.2.resolve_right hds.ne'⟩
      refine le_trans (le_of_eq ?_) (sdpiRatio_le_sdpiConst hκ hE hσ_dm hσ_pd hEσ
        (qubitTracelessMat_isHermitian _ _ _) (qubitTracelessMat_trace _ _ _) hAne)
      rw [hratio]; have hden_pos := qubitTracelessMat_quad_pos hcs hds hAne
      dsimp only [rhs]; field_simp [hcs.ne', hds.ne', hden_pos.ne', hp0.ne', hp1.ne']
  exact le_antisymm hupper hlower

end QubitQC

/-! ### 3. Example 1: Quantum Implementation of $\mathrm{BSC}(\varepsilon)$
    (`eqn::sdpi_constant_bsc_eps`) -/

section BSCExample

/-- Binary symmetric channel POVM $\{F_0, F_1\}$ with crossover probability `ε ∈ [0, 1]`. -/
def bscPOVM (ε : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.diagonal ![((1 - ε : ℝ) : ℂ), (ε : ℂ)],
    Matrix.diagonal ![(ε : ℂ), ((1 - ε : ℝ) : ℂ)]]

/-- Definitional expansion of `bscPOVM`. -/
theorem bscPOVM_def (ε : ℝ) : bscPOVM ε =
    ![Matrix.diagonal ![((1 - ε : ℝ) : ℂ), (ε : ℂ)],
      Matrix.diagonal ![(ε : ℂ), ((1 - ε : ℝ) : ℂ)]] := by rfl

/-- Evaluation of `bscPOVM ε` at outcome `0`. -/
@[simp] theorem bscPOVM_zero (ε : ℝ) :
    bscPOVM ε 0 = Matrix.diagonal ![((1 - ε : ℝ) : ℂ), (ε : ℂ)] := by rfl

/-- Evaluation of `bscPOVM ε` at outcome `1`. -/
@[simp] theorem bscPOVM_one (ε : ℝ) :
    bscPOVM ε 1 = Matrix.diagonal ![(ε : ℂ), ((1 - ε : ℝ) : ℂ)] := by rfl

/-- Pauli expansion of `bscPOVM ε 0`. -/
theorem bscPOVM_zero_eq_pauli (ε : ℝ) :
    bscPOVM ε 0 = ((2⁻¹ : ℝ) : ℂ) • pauliI + (0 : ℂ) • pauliX + (0 : ℂ) • pauliY +
      (((1 - 2 * ε) / 2 : ℝ) : ℂ) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI_def, pauliZ_eq] <;> ring

/-- `bscPOVM ε` is a valid POVM for every `ε ∈ [0, 1]` (including `ε = 0, 1/2, 1`). -/
theorem bscPOVM_isPOVM {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : Matrix.IsPOVM (bscPOVM ε) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> refine Matrix.PosSemidef.diagonal fun i ↦ ?_ <;> fin_cases i <;>
      exact Complex.zero_le_real.mpr (by linarith [hε.1, hε.2])
  · rw [Fin.sum_univ_two, bscPOVM_zero, bscPOVM_one]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every element of `bscPOVM ε` is nonzero for every `ε : ℝ`. -/
theorem bscPOVM_ne_zero (ε : ℝ) (j : Fin 2) : bscPOVM ε j ≠ 0 := by
  fin_cases j <;> intro h <;> have h00 := congrArg Complex.re (congrFun₂ h 0 0) <;>
    have h11 := congrArg Complex.re (congrFun₂ h 1 1) <;> simp at h00 h11 <;> linarith

/-- Outcome `0` of `bscPOVM ε` is nonzero for every `ε : ℝ`. -/
theorem bscPOVM_zero_ne_zero (ε : ℝ) : bscPOVM ε 0 ≠ 0 := bscPOVM_ne_zero ε 0

/-- Outcome `1` of `bscPOVM ε` is nonzero for every `ε : ℝ`. -/
theorem bscPOVM_one_ne_zero (ε : ℝ) : bscPOVM ε 1 ≠ 0 := bscPOVM_ne_zero ε 1

/-- Eq. `eqn::sdpi_constant_bsc_eps`: $\kappa$-independent SDPI constant for `BSC(ε)` at
`qubitState s` (`s ∈ [0, 1)`, `ε ∈ [0, 1]`). -/
theorem sdpiConst_bsc {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst κ (qcChannel (bscPOVM ε) ψ) (qubitState s) =
      (1 - 2 * ε) ^ 2 * (1 - s ^ 2) / (1 - (1 - 2 * ε) ^ 2 * s ^ 2) := by
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  rw [sdpiConst_qubitQC hκ (bscPOVM_isPOVM hε) (bscPOVM_zero_eq_pauli ε)
    (bscPOVM_zero_ne_zero ε) (bscPOVM_one_ne_zero ε) ψ hs']
  have heps_sq : (1 - 2 * ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
  have hs_sq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  field_simp [(by nlinarith [hs.1, hs.2] : 1 - s ^ 2 ≠ 0),
    (by nlinarith [sq_nonneg (1 - 2 * ε), sq_nonneg s] : 1 - (1 - 2 * ε) ^ 2 * s ^ 2 ≠ 0),
    (by nlinarith [hε.1, hε.2, hs.1, hs.2] : (2⁻¹ : ℝ) + s * ((1 - 2 * ε) / 2) ≠ 0),
    (by nlinarith [hε.1, hε.2, hs.1, hs.2] : 1 - (2⁻¹ : ℝ) - s * ((1 - 2 * ε) / 2) ≠ 0)]
  ring

/-- Upper bound $\eta_{\chi^2_{\kappa}}(\mathcal{E}_{\mathrm{BSC}(\varepsilon)}, \sigma(s)) \le
(1 - 2\varepsilon)^2$ (`eqn::sdpi_constant_bsc_eps`). -/
theorem sdpiConst_bsc_le {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst κ (qcChannel (bscPOVM ε) ψ) (qubitState s) ≤ (1 - 2 * ε) ^ 2 := by
  rw [sdpiConst_bsc hκ hε ψ hs]
  have heps_sq : (1 - 2 * ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
  have hs_sq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (1 - 2 * ε), sq_nonneg s] :
    0 < 1 - (1 - 2 * ε) ^ 2 * s ^ 2)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (1 - 2 * ε)) (sub_nonneg.mpr heps_sq)) (sq_nonneg s)]

/-- Attainment at `s = 0`:
$\eta_{\chi^2_{\kappa}}(\mathcal{E}_{\mathrm{BSC}(\varepsilon)}, \mathbb{I}_2 / 2) =
(1 - 2\varepsilon)^2$ (§5.1). -/
theorem sdpiConst_bsc_zero {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) :
    sdpiConst κ (qcChannel (bscPOVM ε) ψ) (qubitState 0) = (1 - 2 * ε) ^ 2 := by
  rw [sdpiConst_bsc hκ hε ψ ⟨le_rfl, zero_lt_one⟩]; simp

end BSCExample

/-! ### 4. Example 2: High Dependence on $\kappa$ (`eqn::sdpi_constant_qc_example_two_1`) -/

section PauliXExample

/-- Pauli-$X$ binary POVM $\{F_0, F_1\}$ with $F_{0,1} = \frac{1}{2}(\mathbb{I}_2 \pm
\xi\sigma_X)$ for $\xi \in [-1, 1]$. -/
def pauliXPOVM (ξ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(2⁻¹ : ℂ) • (pauliI + (ξ : ℂ) • pauliX), (2⁻¹ : ℂ) • (pauliI - (ξ : ℂ) • pauliX)]

/-- Definitional expansion of `pauliXPOVM`. -/
theorem pauliXPOVM_def (ξ : ℝ) : pauliXPOVM ξ =
    ![(2⁻¹ : ℂ) • (pauliI + (ξ : ℂ) • pauliX), (2⁻¹ : ℂ) • (pauliI - (ξ : ℂ) • pauliX)] := by rfl

/-- Evaluation of `pauliXPOVM ξ` at outcome `0`. -/
@[simp] theorem pauliXPOVM_zero (ξ : ℝ) :
    pauliXPOVM ξ 0 = (2⁻¹ : ℂ) • (pauliI + (ξ : ℂ) • pauliX) := by rfl

/-- Evaluation of `pauliXPOVM ξ` at outcome `1`. -/
@[simp] theorem pauliXPOVM_one (ξ : ℝ) :
    pauliXPOVM ξ 1 = (2⁻¹ : ℂ) • (pauliI - (ξ : ℂ) • pauliX) := by rfl

/-- Pauli expansion of `pauliXPOVM ξ 0`. -/
theorem pauliXPOVM_zero_eq_pauli (ξ : ℝ) :
    pauliXPOVM ξ 0 = ((2⁻¹ : ℝ) : ℂ) • pauliI + ((ξ / 2 : ℝ) : ℂ) • pauliX +
      (0 : ℂ) • pauliY + (0 : ℂ) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI_def, pauliX_eq] <;> ring

private lemma pauliX_effect_posSemidef {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ((2⁻¹ : ℂ) • (pauliI + (c : ℂ) • pauliX)).PosSemidef := by
  let vp : Fin 2 → ℂ := fun _ ↦ 1; let vm : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else -1
  rw [show (2⁻¹ : ℂ) • (pauliI + (c : ℂ) • pauliX) = ((1 + c) / 4 : ℝ) •
      Matrix.vecMulVec vp (star vp) + ((1 - c) / 4 : ℝ) • Matrix.vecMulVec vm (star vm) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI_def, pauliX_eq, vp, vm,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul] <;> ring]
  exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (by linarith [hc.1])).add
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (by linarith [hc.2]))

/-- `pauliXPOVM ξ` is a valid POVM for every `ξ ∈ [-1, 1]` (including `ξ = 0, ±1`). -/
theorem pauliXPOVM_isPOVM {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    Matrix.IsPOVM (pauliXPOVM ξ) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact pauliX_effect_posSemidef hξ
    · change (pauliXPOVM ξ 1).PosSemidef
      rw [pauliXPOVM_one, show (2⁻¹ : ℂ) • (pauliI - (ξ : ℂ) • pauliX) =
          (2⁻¹ : ℂ) • (pauliI + ((-ξ : ℝ) : ℂ) • pauliX) by simp [sub_eq_add_neg, neg_smul]]
      exact pauliX_effect_posSemidef ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  · rw [Fin.sum_univ_two, pauliXPOVM_zero, pauliXPOVM_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI_def, pauliX_eq] <;> ring

/-- Every element of `pauliXPOVM ξ` is nonzero for every `ξ : ℝ`. -/
theorem pauliXPOVM_ne_zero (ξ : ℝ) (j : Fin 2) : pauliXPOVM ξ j ≠ 0 := by
  fin_cases j <;> intro h <;> have h00 := congrFun₂ h 0 0 <;> simp [pauliI_def, pauliX_eq] at h00

/-- Outcome `0` of `pauliXPOVM ξ` is nonzero for every `ξ : ℝ`. -/
theorem pauliXPOVM_zero_ne_zero (ξ : ℝ) : pauliXPOVM ξ 0 ≠ 0 := pauliXPOVM_ne_zero ξ 0

/-- Outcome `1` of `pauliXPOVM ξ` is nonzero for every `ξ : ℝ`. -/
theorem pauliXPOVM_one_ne_zero (ξ : ℝ) : pauliXPOVM ξ 1 ≠ 0 := pauliXPOVM_ne_zero ξ 1

/-- Eq. `eqn::sdpi_constant_qc_example_two_1` (formula):
$\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma(s)) = \frac{(1+s)\xi^2}{\kappa((1-s)/(1+s))}$. -/
theorem sdpiConst_qc_pauliX {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst κ (qcChannel (pauliXPOVM ξ) ψ) (qubitState s) =
      (1 + s) * ξ ^ 2 / κ ((1 - s) / (1 + s)) := by
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have hk_pos : 0 < κ ((1 - s) / (1 + s)) :=
    (isOperatorKappa_iff.mp hκ).1 _ (div_pos (by linarith [hs.2]) h1s)
  rw [sdpiConst_qubitQC hκ (pauliXPOVM_isPOVM hξ) (pauliXPOVM_zero_eq_pauli ξ)
    (pauliXPOVM_zero_ne_zero ξ) (pauliXPOVM_one_ne_zero ξ) ψ hs',
    qubitTransverseWeight_eq_right hκ hs']
  field_simp [h1s.ne', hk_pos.ne']; ring

/-- Eq. `eqn::sdpi_constant_qc_example_two_1` (upper bound):
$\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma(s)) \le \xi^2$. -/
theorem sdpiConst_qc_pauliX_le {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst κ (qcChannel (pauliXPOVM ξ) ψ) (qubitState s) ≤ ξ ^ 2 := by
  rw [sdpiConst_qc_pauliX hκ hξ ψ hs]
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have hx : 0 < (1 - s) / (1 + s) := div_pos (by linarith [hs.2]) h1s
  have hmin : 1 + s ≤ κ ((1 - s) / (1 + s)) := by
    have hle := kappaMin_le_of_isOperatorKappa hκ hx
    rwa [kappaMin_apply, show 2 / (1 + (1 - s) / (1 + s)) = 1 + s by
      field_simp [h1s.ne']; ring] at hle
  rw [div_le_iff₀ ((isOperatorKappa_iff.mp hκ).1 _ hx)]; nlinarith [sq_nonneg ξ]

/-- Attainment of $\xi^2$ in `eqn::sdpi_constant_qc_example_two_1` at $\kappa = \kappa_{\min}$. -/
theorem sdpiConst_qc_pauliX_kappaMin {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst kappaMin (qcChannel (pauliXPOVM ξ) ψ) (qubitState s) = ξ ^ 2 := by
  rw [sdpiConst_qc_pauliX isOperatorKappa_kappaMin hξ ψ hs, kappaMin_apply]
  field_simp [(by linarith [hs.1] : 1 + s ≠ 0)]; ring

/-- Eq. `eqn::sdpi_constant_qc_example_two_1` (lower bound):
$(1 - s^2)\xi^2 \le \eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma(s))$. -/
theorem sdpiConst_qc_pauliX_ge {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    (1 - s ^ 2) * ξ ^ 2 ≤ sdpiConst κ (qcChannel (pauliXPOVM ξ) ψ) (qubitState s) := by
  rw [sdpiConst_qc_pauliX hκ hξ ψ hs]
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have hx : 0 < (1 - s) / (1 + s) := div_pos h1ms h1s
  have hmax : κ ((1 - s) / (1 + s)) ≤ (1 - s)⁻¹ := by
    have hle := le_kappaMax_of_isOperatorKappa hκ hx
    rwa [kappaMax_apply, show (1 + (1 - s) / (1 + s)) / (2 * ((1 - s) / (1 + s))) =
      (1 - s)⁻¹ by field_simp [h1s.ne', h1ms.ne']; ring] at hle
  rw [le_div_iff₀ ((isOperatorKappa_iff.mp hκ).1 _ hx)]
  refine (mul_le_mul_of_nonneg_left hmax
    (mul_nonneg (by nlinarith [hs.1, hs.2] : 0 ≤ 1 - s ^ 2) (sq_nonneg ξ))).trans_eq ?_
  field_simp [h1ms.ne']; ring

/-- Attainment of $(1 - s^2)\xi^2$ in `eqn::sdpi_constant_qc_example_two_1` at
$\kappa = \kappa_{\max}$. -/
theorem sdpiConst_qc_pauliX_kappaMax {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (ψ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst kappaMax (qcChannel (pauliXPOVM ξ) ψ) (qubitState s) = (1 - s ^ 2) * ξ ^ 2 := by
  rw [sdpiConst_qc_pauliX isOperatorKappa_kappaMax hξ ψ hs, kappaMax_apply]
  field_simp [(by linarith [hs.1] : 1 + s ≠ 0), (by linarith [hs.2] : 1 - s ≠ 0)]; ring

end PauliXExample

/-! ### 5. Depolarizing Channel (§5.2) -/

section DepolarizingExample

private lemma pauli_twirl (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ =
      (2 : ℂ) • (ρ.trace • pauliI) - ρ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, pauliI_def, Matrix.one_apply,
      pauliX_eq, pauliY_eq, pauliZ_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue];
      norm_num; ring_nf; rw [Complex.I_sq]; ring)

/-- The single-qubit depolarizing channel `depolarizingChannel ε` is a quantum channel for every
`ε ∈ [0, 1]` (§5.2), via its 4-operator Pauli Kraus representation. -/
theorem depolarizingChannel_isQuantumChannel {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.IsQuantumChannel (depolarizingChannel ε) := by
  let a : ℝ := Real.sqrt ((1 + 3 * ε) / 4); let b : ℝ := Real.sqrt ((1 - ε) / 4)
  have ha2 : a ^ 2 = (1 + 3 * ε) / 4 := Real.sq_sqrt (by linarith [hε.1])
  have hb2 : b ^ 2 = (1 - ε) / 4 := Real.sq_sqrt (by linarith [hε.2])
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦ match r with
    | 0 => (a : ℂ) • pauliI | 1 => (b : ℂ) • pauliX
    | 2 => (b : ℂ) • pauliY | 3 => (b : ℂ) • pauliZ
  have hI : pauliIᴴ = pauliI := by simp [pauliI_def]
  have hX : pauliXᴴ = pauliX := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX_eq]
  have hY : pauliYᴴ = pauliY := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_eq]
  have hZ : pauliZᴴ = pauliZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ_eq]
  have hconj (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᴴ = M) (c : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
      ((c : ℂ) • M) * ρ * ((c : ℂ) • M)ᴴ = ((c ^ 2 : ℝ) : ℂ) • (M * ρ * M) := by
    simp only [Matrix.conjTranspose_smul, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
  have hsq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᴴ = M) (hMM : M * M = 1) (c : ℝ) :
      ((c : ℂ) • M)ᴴ * ((c : ℂ) • M) = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.conjTranspose_smul, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMM,
      Complex.star_def, Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
  have hK : ∑ r : Fin 4, (K r)ᴴ * K r = 1 := by
    rw [Fin.sum_univ_four]; dsimp only [K]
    rw [hsq pauliI hI (by simp [pauliI_def]) a,
      hsq pauliX hX (by rw [pauliX_def, TauCeti.pauli_mul_self]; simp) b,
      hsq pauliY hY (by rw [pauliY_def, TauCeti.pauli_mul_self]; simp) b,
      hsq pauliZ hZ (by rw [pauliZ_def, TauCeti.pauli_mul_self]; simp) b,
      ← add_smul, ← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← Complex.ofReal_add, ha2, hb2,
      show (1 + 3 * ε) / 4 + (1 - ε) / 4 + (1 - ε) / 4 + (1 - ε) / 4 = 1 by ring,
      Complex.ofReal_one, one_smul]
  have hEq : depolarizingChannel ε = Matrix.krausChannel K := by
    ext1 ρ; rw [Matrix.krausChannel_apply, Fin.sum_univ_four]; dsimp only [K]
    rw [hconj pauliI hI a ρ, hconj pauliX hX b ρ, hconj pauliY hY b ρ, hconj pauliZ hZ b ρ,
      show pauliI * ρ * pauliI = ρ by simp [pauliI_def], add_assoc, add_assoc, ← smul_add,
      ← smul_add, ← add_assoc, pauli_twirl, depolarizingChannel_apply, ha2, hb2]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hEq]; exact Matrix.isQuantumChannel_krausChannel hK

/-- Action of `depolarizingChannel ε` on `qubitState s`: $\mathcal{E}(\sigma(s)) =
\sigma(s\varepsilon)$ (§5.2). -/
theorem depolarizingChannel_qubitState (ε s : ℝ) :
    depolarizingChannel ε (qubitState s) = qubitState (s * ε) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [depolarizingChannel_apply, qubitState_eq_diagonal, pauliI_def] <;> ring

/-- Action of `depolarizingChannel ε` on `qubitTracelessMat ax ay az`: $\mathcal{E}(A) =
\varepsilon A$ (§5.2). -/
theorem depolarizingChannel_qubitTracelessMat (ε ax ay az : ℝ) :
    depolarizingChannel ε (qubitTracelessMat ax ay az) = (ε : ℂ) • qubitTracelessMat ax ay az := by
  rw [depolarizingChannel_apply, qubitTracelessMat_trace, zero_smul, smul_zero, add_zero]

private lemma mul_mem_Ioo_of_mem_Icc {s ε : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) : s * ε ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo, ← abs_lt] at hs ⊢
  rw [abs_mul, abs_of_nonneg hε.1]; nlinarith [abs_nonneg s, hs, hε.2]

/-- Exact SDPI ratio of `depolarizingChannel ε` at `qubitState s` (`main.tex:1387`). -/
theorem sdpiRatio_depolarizing {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (ax ay az : ℝ) :
    sdpiRatio κ (depolarizingChannel ε) (qubitState s) (qubitTracelessMat ax ay az) =
      ε ^ 2 * ((qubitTransverseWeight κ (s * ε) * (ax ^ 2 + ay ^ 2) +
            4 / (1 - (s * ε) ^ 2) * az ^ 2) /
          (qubitTransverseWeight κ s * (ax ^ 2 + ay ^ 2) + 4 / (1 - s ^ 2) * az ^ 2)) := by
  have hsε := mul_mem_Ioo_of_mem_Icc hs hε
  rw [sdpiRatio_def, depolarizingChannel_qubitState, depolarizingChannel_qubitTracelessMat]
  have hsmul : RCLike.re (hsInner ((ε : ℂ) • qubitTracelessMat ax ay az)
        (omegaOp κ (qubitState (s * ε)) ((ε : ℂ) • qubitTracelessMat ax ay az))) =
      ε ^ 2 * RCLike.re (hsInner (qubitTracelessMat ax ay az)
        (omegaOp κ (qubitState (s * ε)) (qubitTracelessMat ax ay az))) := by
    rw [map_smul, hsInner_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.re_ofReal_mul, ← hsInner_apply]; rfl
  rw [hsmul, hsInner_qubitTracelessMat_omegaOp hκ hsε, hsInner_qubitTracelessMat_omegaOp hκ hs,
    mul_div_assoc']

private lemma depolarizing_ratio_alg {a b c d u v : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (hden1 : a * u + 4 / c * v ≠ 0) : (b * u + 4 / d * v) / (a * u + 4 / c * v) =
      c / d + (b - c / d * a) / (4 / c * (v / u) + a) := by
  rw [show 4 / c * (v / u) + a = (a * u + 4 / c * v) / u by field_simp [hc, hu]; ring,
    div_div_eq_mul_div, div_add_div _ _ hd hden1,
    show c * (a * u + 4 / c * v) + d * ((b - c / d * a) * u) = (b * u + 4 / d * v) * d by
      field_simp [hc, hd]; ring]
  field_simp [hd, hden1, mul_ne_zero hd hden1]

/-- Transverse-ratio form of the depolarizing SDPI ratio (`main.tex:1388`) when
`ax ^ 2 + ay ^ 2 ≠ 0`. -/
theorem sdpiRatio_depolarizing_eq_of_ne_zero {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    {ax ay : ℝ} (hxy : ax ^ 2 + ay ^ 2 ≠ 0) (az : ℝ) :
    sdpiRatio κ (depolarizingChannel ε) (qubitState s) (qubitTracelessMat ax ay az) =
      ε ^ 2 * ((1 - s ^ 2) / (1 - (s * ε) ^ 2) +
          (qubitTransverseWeight κ (s * ε) -
              (1 - s ^ 2) / (1 - (s * ε) ^ 2) * qubitTransverseWeight κ s) /
            (4 / (1 - s ^ 2) * (az ^ 2 / (ax ^ 2 + ay ^ 2)) + qubitTransverseWeight κ s)) := by
  rw [sdpiRatio_depolarizing hκ hε hs]
  have hsε := mul_mem_Ioo_of_mem_Icc hs hε
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1se2 : 0 < 1 - (s * ε) ^ 2 := by nlinarith [hsε.1, hsε.2]
  have hcs_pos := qubitTransverseWeight_pos hκ hs
  have hxy_pos : 0 < ax ^ 2 + ay ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg ax) (sq_nonneg ay)) hxy.symm
  exact congrArg (ε ^ 2 * ·) (depolarizing_ratio_alg h1s2.ne' h1se2.ne' hxy (by positivity))

/-- Unified `max` formula for the $\chi^2_{\kappa}$ SDPI constant of `depolarizingChannel ε` at
`qubitState s` (`ε ∈ [0, 1]`, `s ∈ [0, 1)`). -/
theorem sdpiConst_depolarizing_eq_max {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    sdpiConst κ (depolarizingChannel ε) (qubitState s) =
      ε ^ 2 * max (qubitTransverseWeight κ (s * ε) / qubitTransverseWeight κ s)
        ((1 - s ^ 2) / (1 - (s * ε) ^ 2)) := by
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hsε := mul_mem_Ioo_of_mem_Icc hs' hε
  have hσ_dm := qubitState_isDensityMatrix ⟨hs'.1.le, hs'.2.le⟩
  have hσ_pd := qubitState_posDef hs'
  have hE := depolarizingChannel_isQuantumChannel hε
  have hEσ : (depolarizingChannel ε (qubitState s)).PosDef := by
    rw [depolarizingChannel_qubitState]; exact qubitState_posDef hsε
  have hcs_pos := qubitTransverseWeight_pos hκ hs'
  have hcse_pos := qubitTransverseWeight_pos hκ hsε
  have h1s2_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1se2_pos : 0 < 1 - (s * ε) ^ 2 := by nlinarith [hsε.1, hsε.2]
  let cs := qubitTransverseWeight κ s; let cse := qubitTransverseWeight κ (s * ε)
  let ds := 4 / (1 - s ^ 2); let dse := 4 / (1 - (s * ε) ^ 2)
  have hds_pos : 0 < ds := div_pos (by norm_num) h1s2_pos
  have hdse_div : dse / ds = (1 - s ^ 2) / (1 - (s * ε) ^ 2) := by
    dsimp only [ds, dse]; field_simp [h1s2_pos.ne', h1se2_pos.ne']
  let M := max (cse / cs) ((1 - s ^ 2) / (1 - (s * ε) ^ 2))
  have hupper : sdpiConst κ (depolarizingChannel ε) (qubitState s) ≤ ε ^ 2 * M := by
    rw [sdpiConst_eq_sSup_sdpiRatio hκ (depolarizingChannel ε) hσ_dm hσ_pd hEσ]
    refine Real.sSup_le ?_ (mul_nonneg (sq_nonneg ε) (le_trans (div_pos hcse_pos hcs_pos).le
      (le_max_left _ _)))
    rintro r ⟨A, hAh, hAtr, hAne, rfl⟩
    obtain ⟨⟨ax, ay, az⟩, hAeq, -⟩ := existsUnique_qubitTracelessMat hAh hAtr
    rw [← hAeq, sdpiRatio_depolarizing hκ hε hs']
    have hden := qubitTracelessMat_quad_pos hcs_pos hds_pos (by rwa [hAeq])
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hden).mpr ?_) (sq_nonneg ε)
    have h1 : cse ≤ M * cs := (div_le_iff₀ hcs_pos).mp (le_max_left _ _)
    have h2 : dse ≤ M * ds := (div_le_iff₀ hds_pos).mp (hdse_div ▸ le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg ax) (sq_nonneg ay)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg az)]
  have hlower : ε ^ 2 * M ≤ sdpiConst κ (depolarizingChannel ε) (qubitState s) := by
    have hX : qubitTracelessMat 1 0 0 ≠ 0 := by simp
    have hZ : qubitTracelessMat 0 0 1 ≠ 0 := by simp
    have hrX : sdpiRatio κ (depolarizingChannel ε) (qubitState s) (qubitTracelessMat 1 0 0) =
        ε ^ 2 * (cse / cs) := by
      rw [sdpiRatio_depolarizing hκ hε hs']
      simp only [one_pow, zero_pow two_ne_zero, add_zero, mul_one, mul_zero]; rfl
    have hrZ : sdpiRatio κ (depolarizingChannel ε) (qubitState s) (qubitTracelessMat 0 0 1) =
        ε ^ 2 * ((1 - s ^ 2) / (1 - (s * ε) ^ 2)) := by
      rw [sdpiRatio_depolarizing hκ hε hs']
      simp only [zero_pow two_ne_zero, add_zero, mul_zero, one_pow, mul_one, zero_add]
      exact congrArg (ε ^ 2 * ·) hdse_div
    have hleX := hrX ▸ sdpiRatio_le_sdpiConst hκ hE hσ_dm hσ_pd hEσ
      (qubitTracelessMat_isHermitian 1 0 0) (qubitTracelessMat_trace 1 0 0) hX
    have hleZ := hrZ ▸ sdpiRatio_le_sdpiConst hκ hE hσ_dm hσ_pd hEσ
      (qubitTracelessMat_isHermitian 0 0 1) (qubitTracelessMat_trace 0 0 1) hZ
    rcases max_cases (cse / cs) ((1 - s ^ 2) / (1 - (s * ε) ^ 2)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · simpa [M, hmax] using hleX
    · simpa [M, hmax] using hleZ
  exact le_antisymm hupper hlower

/-- Transverse-dominated branch of the depolarizing SDPI constant (`main.tex:1391–1394`). -/
theorem sdpiConst_depolarizing_of_ge {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hbranch : (1 - s ^ 2) / (1 - (s * ε) ^ 2) * qubitTransverseWeight κ s ≤
      qubitTransverseWeight κ (s * ε)) :
    sdpiConst κ (depolarizingChannel ε) (qubitState s) =
      ε ^ 2 * (qubitTransverseWeight κ (s * ε) / qubitTransverseWeight κ s) := by
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  rw [sdpiConst_depolarizing_eq_max hκ hε hs,
    max_eq_left ((le_div_iff₀ (qubitTransverseWeight_pos hκ hs')).mpr hbranch)]

/-- Closed-form $\kappa$-ratio formula for the depolarizing SDPI constant (`main.tex:1393`). -/
theorem sdpiConst_depolarizing {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hbranch : (1 - s ^ 2) / (1 - (s * ε) ^ 2) * qubitTransverseWeight κ s ≤
      qubitTransverseWeight κ (s * ε)) :
    sdpiConst κ (depolarizingChannel ε) (qubitState s) =
      ε ^ 2 * ((κ ((1 + s * ε) / (1 - s * ε)) / (1 - s * ε)) /
        (κ ((1 + s) / (1 - s)) / (1 - s))) := by
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hsε := mul_mem_Ioo_of_mem_Icc hs' hε
  rw [sdpiConst_depolarizing_of_ge hκ hε hs hbranch,
    qubitTransverseWeight_eq_left hκ hsε, qubitTransverseWeight_eq_left hκ hs']
  have hk_ne : κ ((1 + s) / (1 - s)) ≠ 0 :=
    ((isOperatorKappa_iff.mp hκ).1 _ (div_pos (by linarith [hs.1]) (by linarith [hs.2]))).ne'
  congr 1; field_simp [(by linarith [hs.2] : 1 - s ≠ 0), (by linarith [hsε.2] : 1 - s * ε ≠ 0),
    hk_ne]

/-- Complementary longitudinal-dominated branch for the depolarizing SDPI constant. -/
theorem sdpiConst_depolarizing_of_le {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hbranch : qubitTransverseWeight κ (s * ε) ≤
      (1 - s ^ 2) / (1 - (s * ε) ^ 2) * qubitTransverseWeight κ s) :
    sdpiConst κ (depolarizingChannel ε) (qubitState s) =
      ε ^ 2 * ((1 - s ^ 2) / (1 - (s * ε) ^ 2)) := by
  have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  rw [sdpiConst_depolarizing_eq_max hκ hε hs,
    max_eq_right ((div_le_iff₀ (qubitTransverseWeight_pos hκ hs')).mpr hbranch)]

end DepolarizingExample

end Papers.arxiv_1904_06562
