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

/-!
# Algebraic Identities for Representation `6` Integrability

Rank-one operator identities, real-to-complex compatibility lemmas, the quadratic charge identity
`(q_i^2)^{MN} = -ℒ X_i^M X_i^N`, current-charge commutator identities, and the algebraic Lax
bracket expansion for Gromov and Sever's holographic fishchain (`arXiv:1903.10508v3`). All results
use standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-1903.10508».rankOneOp`, `Papers.«arxiv-1903.10508».rankOneOpC`: rank-one
  Minkowski operators `W ↦ (A · W) • B` on `Vec15` and `Vec15C`.
* `Papers.«arxiv-1903.10508».chargeOp_sq_eq`, `Papers.«arxiv-1903.10508».chargeOpC_sq_eq`,
  `Papers.«arxiv-1903.10508».chargeMat_mul_eta6_mul_chargeMat`,
  `Papers.«arxiv-1903.10508».chargeMatC_mul_eta6C_mul_chargeMatC`: rank-one identities
  `(q_i^2)^{MN} = -ℒ X_i^M X_i^N` (`main.tex:294`).
* `Papers.«arxiv-1903.10508».currentOp_mul_chargeOp_sq_sub`,
  `Papers.«arxiv-1903.10508».currentOpC_mul_chargeOpC_sq_sub`: vanishing identity
  `j_{i+1} q_i^2 - q_i^2 j_i = 0` (`main.tex:295`).
* `Papers.«arxiv-1903.10508».commutator_currentOp_chargeOp`,
  `Papers.«arxiv-1903.10508».commutator_currentOpC_chargeOpC`: commutator identity
  `ℒ (j_{i+1} q_i - q_i j_i) = ∂_t (q_i^2)` under the second Virasoro constraint (`main.tex:295`).
* `Papers.«arxiv-1903.10508».laxV6Op_mul_laxL6Op_sub`,
  `Papers.«arxiv-1903.10508».laxV6OpC_mul_laxL6OpC_sub`: algebraic Lax bracket expansion
  `𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i` (`main.tex:288,292-295`).

## Source correspondence

* `main.tex:288,292-295` (`\label{zerocurvature}`, `\label{LV6}`): rank-one `q_i^2` identity,
  `j_{i+1} q_i^2 - q_i^2 j_i = 0`, `ℒ (j_{i+1} q_i - q_i j_i)`, and `𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i`.
-/

public section

namespace Papers.arxiv_1903_10508

open Real Matrix

/-! ### Rank-one operators, bivector linearity, and real-to-complex compatibility -/

/-- Rank-one operator `W ↦ (A · W) • B` on `Vec15`. -/
noncomputable def rankOneOp (A B : Vec15) : Vec15 →ₗ[ℝ] Vec15 :=
  (TauCeti.lorentzForm A).toLinearMap.smulRight B

lemma rankOneOp_def (A B : Vec15) :
    rankOneOp A B = (TauCeti.lorentzForm A).toLinearMap.smulRight B := by rw [rankOneOp]

@[simp]
lemma rankOneOp_apply (A B W : Vec15) :
    rankOneOp A B W = TauCeti.lorentzForm A W • B := by rw [rankOneOp_def]; rfl

@[simp]
lemma trace_rankOneOp (A B : Vec15) :
    LinearMap.trace ℝ Vec15 (rankOneOp A B) = TauCeti.lorentzForm A B := by
  rw [rankOneOp_def, LinearMap.trace_smulRight]; rfl

lemma rankOneOp_mul_rankOneOp (A B C D : Vec15) :
    rankOneOp A B * rankOneOp C D = TauCeti.lorentzForm A D • rankOneOp C B := by
  refine LinearMap.ext fun W ↦ ?_
  simp [mul_apply_eq_comp, smul_smul, mul_comm]

/-- Complexified rank-one operator `W ↦ (A · W) • B` on `Vec15C`. -/
def rankOneOpC (A B : Vec15C) : Vec15C →ₗ[ℂ] Vec15C :=
  (lorentzFormC A).smulRight B

lemma rankOneOpC_def (A B : Vec15C) :
    rankOneOpC A B = (lorentzFormC A).smulRight B := by rw [rankOneOpC]

@[simp]
lemma rankOneOpC_apply (A B W : Vec15C) :
    rankOneOpC A B W = lorentzFormC A W • B := by rw [rankOneOpC_def]; rfl

@[simp]
lemma trace_rankOneOpC (A B : Vec15C) :
    LinearMap.trace ℂ Vec15C (rankOneOpC A B) = lorentzFormC A B := by
  rw [rankOneOpC_def, LinearMap.trace_smulRight]

lemma rankOneOpC_mul_rankOneOpC (A B C D : Vec15C) :
    rankOneOpC A B * rankOneOpC C D = lorentzFormC A D • rankOneOpC C B := by
  refine LinearMap.ext fun W ↦ ?_
  simp [mul_apply_eq_comp, smul_smul, mul_comm]

@[simp]
lemma bivectorOp_self (A : Vec15) : bivectorOp A A = 0 := by
  refine LinearMap.ext fun W ↦ ?_; simp [bivectorOp_apply]

@[simp]
lemma bivectorOpC_self (A : Vec15C) : bivectorOpC A A = 0 := by
  refine LinearMap.ext fun W ↦ ?_; simp [bivectorOpC_apply]

lemma bivectorOp_skew (A B : Vec15) : bivectorOp A B = -bivectorOp B A := by
  refine LinearMap.ext fun W ↦ ?_
  simp only [bivectorOp_apply, LinearMap.neg_apply]; abel

lemma bivectorOpC_skew (A B : Vec15C) : bivectorOpC A B = -bivectorOpC B A := by
  refine LinearMap.ext fun W ↦ ?_
  simp only [bivectorOpC_apply, LinearMap.neg_apply]; abel

lemma bivectorOp_add_left (A₁ A₂ B : Vec15) :
    bivectorOp (A₁ + A₂) B = bivectorOp A₁ B + bivectorOp A₂ B := by
  refine LinearMap.ext fun W ↦ ?_
  simp only [bivectorOp_apply, LinearMap.add_apply, map_add, add_apply, add_smul, smul_add]
  abel

lemma bivectorOp_smul_left (c : ℝ) (A B : Vec15) :
    bivectorOp (c • A) B = c • bivectorOp A B := by
  refine LinearMap.ext fun W ↦ ?_
  simp only [bivectorOp_apply, LinearMap.smul_apply, map_smul, smul_apply,
    smul_eq_mul, smul_sub, smul_smul, mul_comm]

lemma bivectorOpC_add_left (A₁ A₂ B : Vec15C) :
    bivectorOpC (A₁ + A₂) B = bivectorOpC A₁ B + bivectorOpC A₂ B := by
  refine LinearMap.ext fun W ↦ ?_
  simp only [bivectorOpC_apply, LinearMap.add_apply, map_add, add_smul, smul_add]
  abel

lemma bivectorOpC_smul_left (c : ℂ) (A B : Vec15C) :
    bivectorOpC (c • A) B = c • bivectorOpC A B := by
  refine LinearMap.ext fun W ↦ ?_
  simp only [bivectorOpC_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_sub, smul_smul,
    mul_comm]

lemma realToVec15C_injective : Function.Injective realToVec15C := by
  intro X Y h
  ext i
  · have h1 := congrArg Prod.fst h
    simp only [realToVec15C_fst] at h1
    exact Complex.ofReal_injective h1
  · have h2 := congrArg (fun p : Vec15C ↦ p.2 i) h
    simp only [realToVec15C_snd] at h2
    exact Complex.ofReal_injective h2

lemma vec15CEquivFin6_realToVec15C (X : Vec15) (M : Fin 6) :
    vec15CEquivFin6 (realToVec15C X) M = (vec15EquivFin6 X M : ℂ) := by
  cases M using Fin.cases <;> simp

lemma realToVec15C_rankOneOp (A B W : Vec15) :
    realToVec15C (rankOneOp A B W) =
      rankOneOpC (realToVec15C A) (realToVec15C B) (realToVec15C W) := by
  rw [rankOneOp_apply, rankOneOpC_apply, lorentzFormC_realToVec15C, map_smul, Complex.coe_smul]

lemma realToVec15C_bivectorOp (A B W : Vec15) :
    realToVec15C (bivectorOp A B W) =
      bivectorOpC (realToVec15C A) (realToVec15C B) (realToVec15C W) := by
  rw [bivectorOp_apply, bivectorOpC_apply, map_sub, map_smul, map_smul,
    lorentzFormC_realToVec15C, lorentzFormC_realToVec15C]
  simp only [Complex.coe_smul]

lemma realToVec15C_chargeOp (X V W : Vec15) :
    realToVec15C (chargeOp X V W) =
      chargeOpC (realToVec15C X) (realToVec15C V) (realToVec15C W) := by
  rw [chargeOp_def, chargeOpC_def, realToVec15C_bivectorOp]

lemma realToVec15C_currentOp (Xprev X W : Vec15) :
    realToVec15C (currentOp Xprev X W) =
      currentOpC (realToVec15C Xprev) (realToVec15C X) (realToVec15C W) := by
  rw [currentOp_def, currentOpC_def, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, realToVec15C_bivectorOp, lorentzFormC_realToVec15C, ← Complex.coe_smul,
    Complex.ofReal_inv]

lemma realToVec15C_laxL6Op (X V : Vec15) (u : ℝ) (W : Vec15) :
    realToVec15C (laxL6Op X V u W) =
      laxL6OpC (realToVec15C X) (realToVec15C V) (u : ℂ) (realToVec15C W) := by
  rw [laxL6Op_def, laxL6OpC_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    mul_apply_eq_comp, map_add, map_smul, realToVec15C_chargeOp]
  simp only [← Complex.coe_smul]
  push_cast
  rfl

lemma realToVec15C_laxV6Op (Lval u : ℝ) (Xprev X W : Vec15) :
    realToVec15C (laxV6Op Lval u Xprev X W) =
      laxV6OpC (Lval : ℂ) (u : ℂ) (realToVec15C Xprev) (realToVec15C X) (realToVec15C W) := by
  rw [laxV6Op_def, laxV6OpC_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    realToVec15C_currentOp, ← Complex.coe_smul]
  push_cast
  rfl

private lemma trace_realToVec15C (T : Vec15 →ₗ[ℝ] Vec15) (TC : Vec15C →ₗ[ℂ] Vec15C)
    (hT : ∀ W, realToVec15C (T W) = TC (realToVec15C W)) :
    LinearMap.trace ℂ Vec15C TC = (LinearMap.trace ℝ Vec15 T : ℂ) := by
  let b : Module.Basis (Fin 6) ℝ Vec15 := (Pi.basisFun ℝ (Fin 6)).map vec15EquivFin6.symm
  let bC : Module.Basis (Fin 6) ℂ Vec15C := (Pi.basisFun ℂ (Fin 6)).map vec15CEquivFin6.symm
  have hbC : ∀ i : Fin 6, bC i = realToVec15C (b i) := by
    intro i
    apply vec15CEquivFin6.injective
    ext j
    rw [vec15CEquivFin6_realToVec15C]
    simp only [b, bC, Module.Basis.map_apply, Pi.basisFun_apply,
      LinearEquiv.apply_symm_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [LinearMap.trace_eq_matrix_trace ℂ bC, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbC i, ← hT (b i)]
  have hrepr : ∀ X : Vec15, (b.repr X) i = vec15EquivFin6 X i := fun X ↦ by
    simp [b, Module.Basis.map_repr]
  have hreprC : ∀ X : Vec15C, (bC.repr X) i = vec15CEquivFin6 X i := fun X ↦ by
    simp [bC, Module.Basis.map_repr]
  rw [hrepr, hreprC, vec15CEquivFin6_realToVec15C]

lemma transfer6C_realToVec15C {J : ℕ} (X V : Fin J → Vec15) (u : ℝ) :
    transfer6C (realToVec15C ∘ X) (realToVec15C ∘ V) (u : ℂ) = (transfer6 X V u : ℂ) := by
  rw [transfer6_def, transfer6C_def]
  refine trace_realToVec15C _ _ fun W ↦ ?_
  rw [monodromy6Op_def, monodromy6OpC_def]
  suffices ∀ (l : List (Fin J)) (acc : Vec15 →ₗ[ℝ] Vec15) (accC : Vec15C →ₗ[ℂ] Vec15C),
      (∀ w, realToVec15C (acc w) = accC (realToVec15C w)) → ∀ w,
      realToVec15C ((l.foldl (fun a i ↦ laxL6Op (X i) (V i) u * a) acc) w) =
        (l.foldl (fun a i ↦ laxL6OpC (realToVec15C (X i)) (realToVec15C (V i)) (u : ℂ) * a)
          accC) (realToVec15C w) by
    exact this (List.finRange J) LinearMap.id LinearMap.id (fun _ ↦ rfl) W
  intro l
  induction l with
  | nil => intro acc accC hacc w; exact hacc w
  | cons a l ih =>
    intro acc accC hacc w
    refine ih _ _ (fun x ↦ ?_) w
    simp only [mul_apply_eq_comp, hacc, realToVec15C_laxL6Op]

private lemma sum_eta6C_diag (A B : Vec15C) :
    (∑ N : Fin 6, vec15CEquivFin6 A N * eta6C N N * vec15CEquivFin6 B N) = lorentzFormC A B := by
  rw [lorentzFormC_eq_eta6C, eta6C_def]
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-! ### Quadratic charge identity `(q_i^2)^{MN} = -ℒ X_i^M X_i^N` (`main.tex:294`) -/

/-- Complexified identity `q_i^2 W = -ℒ (X_i · W) X_i` (`main.tex:294`). -/
theorem chargeOpC_sq_eq {X V : Vec15C} {Lval : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hV2 : lorentzFormC V V = Lval) (W : Vec15C) :
    (chargeOpC X V * chargeOpC X V) W = (-Lval * lorentzFormC X W) • X := by
  have hVX : lorentzFormC V X = 0 := by rw [lorentzFormC_comm, hXV]
  simp only [mul_apply_eq_comp, chargeOpC_apply, map_sub, map_smul,
    hX2, hXV, hVX, hV2, smul_zero, sub_zero, zero_smul, zero_sub,
    smul_neg, smul_smul, neg_smul, neg_mul, mul_comm]

theorem chargeOpC_sq_eq_rankOneOpC {X V : Vec15C} {Lval : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hV2 : lorentzFormC V V = Lval) :
    chargeOpC X V * chargeOpC X V = (-Lval) • rankOneOpC X X := by
  refine LinearMap.ext fun W ↦ ?_
  rw [chargeOpC_sq_eq hX2 hXV hV2 W, LinearMap.smul_apply, rankOneOpC_apply, smul_smul]

/-- Operator identity `q_i^2 W = -ℒ (X_i · W) X_i` on the lightcone (`main.tex:294`). -/
theorem chargeOp_sq_eq {X V : Vec15} {Lval : ℝ}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hV2 : TauCeti.lorentzForm V V = Lval) (W : Vec15) :
    (chargeOp X V * chargeOp X V) W = (-Lval * TauCeti.lorentzForm X W) • X := by
  apply realToVec15C_injective
  simp only [mul_apply_eq_comp, realToVec15C_chargeOp, map_smul]
  rw [← mul_apply_eq_comp,
    chargeOpC_sq_eq (Lval := (Lval : ℂ))
      (by rw [lorentzFormC_realToVec15C, hX2]; rfl)
      (by rw [lorentzFormC_realToVec15C, hXV]; rfl)
      (by rw [lorentzFormC_realToVec15C, hV2]) (realToVec15C W),
    lorentzFormC_realToVec15C, ← Complex.coe_smul]
  push_cast
  rfl

theorem chargeOp_sq_eq_rankOneOp {X V : Vec15} {Lval : ℝ}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hV2 : TauCeti.lorentzForm V V = Lval) :
    chargeOp X V * chargeOp X V = (-Lval) • rankOneOp X X := by
  refine LinearMap.ext fun W ↦ ?_
  rw [chargeOp_sq_eq hX2 hXV hV2 W, LinearMap.smul_apply, rankOneOp_apply, smul_smul]

/-- Complexified matrix identity `(q_i^2)^{MN} = -ℒ X_i^M X_i^N` (`main.tex:294`). -/
theorem chargeMatC_mul_eta6C_mul_chargeMatC {X V : Vec15C} {Lval : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hV2 : lorentzFormC V V = Lval) :
    chargeMatC X V * eta6C * chargeMatC X V =
      Matrix.of fun M N ↦ -Lval * vec15CEquivFin6 X M * vec15CEquivFin6 X N := by
  ext M P
  have hVX : lorentzFormC V X = 0 := by rw [lorentzFormC_comm, hXV]
  have h1 : (∑ N : Fin 6, vec15CEquivFin6 X N * eta6C N N * vec15CEquivFin6 V N) = 0 := by
    rw [sum_eta6C_diag, hXV]
  have h2 : (∑ N : Fin 6, vec15CEquivFin6 X N * eta6C N N * vec15CEquivFin6 X N) = 0 := by
    rw [sum_eta6C_diag, hX2]
  have h3 : (∑ N : Fin 6, vec15CEquivFin6 V N * eta6C N N * vec15CEquivFin6 V N) = Lval := by
    rw [sum_eta6C_diag, hV2]
  have h4 : (∑ N : Fin 6, vec15CEquivFin6 V N * eta6C N N * vec15CEquivFin6 X N) = 0 := by
    rw [sum_eta6C_diag, hVX]
  simp only [Matrix.mul_apply, eta6C_def, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, chargeMatC_apply, Matrix.of_apply]
  have heq :
      (∑ x : Fin 6,
        (vec15CEquivFin6 V M * vec15CEquivFin6 X x - vec15CEquivFin6 V x * vec15CEquivFin6 X M) *
          ![(-1 : ℂ), 1, 1, 1, 1, 1] x *
          (vec15CEquivFin6 V x * vec15CEquivFin6 X P -
            vec15CEquivFin6 V P * vec15CEquivFin6 X x)) =
      (vec15CEquivFin6 V M * vec15CEquivFin6 X P) *
        (∑ N : Fin 6, vec15CEquivFin6 X N * eta6C N N * vec15CEquivFin6 V N) -
      (vec15CEquivFin6 V M * vec15CEquivFin6 V P) *
        (∑ N : Fin 6, vec15CEquivFin6 X N * eta6C N N * vec15CEquivFin6 X N) -
      (vec15CEquivFin6 X M * vec15CEquivFin6 X P) *
        (∑ N : Fin 6, vec15CEquivFin6 V N * eta6C N N * vec15CEquivFin6 V N) +
      (vec15CEquivFin6 X M * vec15CEquivFin6 V P) *
        (∑ N : Fin 6, vec15CEquivFin6 V N * eta6C N N * vec15CEquivFin6 X N) := by
    simp only [eta6C_def, Matrix.diagonal_apply_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    ring
  rw [heq, h1, h2, h3, h4]; ring

/-- Matrix identity `(q_i^2)^{MN} = (q_i η q_i)^{MN} = -ℒ X_i^M X_i^N` (`main.tex:294`). -/
theorem chargeMat_mul_eta6_mul_chargeMat {X V : Vec15} {Lval : ℝ}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hV2 : TauCeti.lorentzForm V V = Lval) :
    chargeMat X V * eta6 * chargeMat X V =
      Matrix.of fun M N ↦ -Lval * vec15EquivFin6 X M * vec15EquivFin6 X N := by
  ext M P
  apply Complex.ofReal_injective
  have hC := congrFun (congrFun
    (chargeMatC_mul_eta6C_mul_chargeMatC (Lval := (Lval : ℂ))
      (by rw [lorentzFormC_realToVec15C, hX2]; rfl)
      (by rw [lorentzFormC_realToVec15C, hXV]; rfl)
      (by rw [lorentzFormC_realToVec15C, hV2])) M) P
  simp only [Matrix.mul_apply, eta6C_def, eta6_def, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, chargeMatC_apply, chargeMat_apply,
    Matrix.of_apply, vec15CEquivFin6_realToVec15C, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_sub] at hC ⊢
  rw [← hC]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  fin_cases x <;> simp

/-! ### Current-charge commutator identities and algebraic Lax bracket (`main.tex:295`) -/

private lemma currentOpC_right_self {X Xp : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXXp : lorentzFormC X Xp ≠ 0) :
    currentOpC X Xp X = X := by
  rw [currentOpC_apply, lorentzFormC_comm Xp X, hX2, zero_smul, sub_zero, smul_smul,
    inv_mul_cancel₀ hXXp, one_smul]

private lemma currentOpC_left_self {Xm X : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    currentOpC Xm X X = -X := by
  rw [currentOpC_apply, hX2, zero_smul, zero_sub, smul_neg, smul_smul, inv_mul_cancel₀ hXmX,
    one_smul]

theorem currentOpC_mul_chargeOpC_sq {X Xp V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) (hXXp : lorentzFormC X Xp ≠ 0) :
    currentOpC X Xp * (chargeOpC X V * chargeOpC X V) = chargeOpC X V * chargeOpC X V := by
  refine LinearMap.ext fun W ↦ ?_
  rw [mul_apply_eq_comp, chargeOpC_sq_eq hX2 hXV rfl W, map_smul,
    currentOpC_right_self hX2 hXXp]

theorem chargeOpC_sq_mul_currentOpC {Xm X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    (chargeOpC X V * chargeOpC X V) * currentOpC Xm X = chargeOpC X V * chargeOpC X V := by
  refine LinearMap.ext fun W ↦ ?_
  rw [mul_apply_eq_comp, chargeOpC_sq_eq hX2 hXV rfl, chargeOpC_sq_eq hX2 hXV rfl W]
  have hdot : lorentzFormC X (currentOpC Xm X W) = lorentzFormC X W := by
    rw [currentOpC_apply, map_smul, map_sub, map_smul, map_smul, hX2, smul_zero, sub_zero,
      smul_eq_mul, smul_eq_mul, lorentzFormC_comm X Xm, mul_comm (lorentzFormC X W), ← mul_assoc,
      inv_mul_cancel₀ hXmX, one_mul]
  rw [hdot]

/-- Complexified identity `j_{i+1} q_i^2 - q_i^2 j_i = 0` (`main.tex:295`). -/
theorem currentOpC_mul_chargeOpC_sq_sub {Xm X Xp V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    currentOpC X Xp * (chargeOpC X V * chargeOpC X V) -
      (chargeOpC X V * chargeOpC X V) * currentOpC Xm X = 0 := by
  rw [currentOpC_mul_chargeOpC_sq hX2 hXV hXXp, chargeOpC_sq_mul_currentOpC hX2 hXV hXmX,
    sub_self]

theorem currentOp_mul_chargeOp_sq {X Xp V : Vec15}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) :
    currentOp X Xp * (chargeOp X V * chargeOp X V) = chargeOp X V * chargeOp X V := by
  refine LinearMap.ext fun W ↦ realToVec15C_injective ?_
  have hC := congrArg (fun f ↦ f (realToVec15C W))
    (currentOpC_mul_chargeOpC_sq (X := realToVec15C X) (Xp := realToVec15C Xp)
      (V := realToVec15C V) (by rw [lorentzFormC_realToVec15C, hX2]; rfl)
      (by rw [lorentzFormC_realToVec15C, hXV]; rfl)
      (by rw [lorentzFormC_realToVec15C]; exact Complex.ofReal_ne_zero.mpr hXXp))
  simpa only [mul_apply_eq_comp, realToVec15C_chargeOp, realToVec15C_currentOp] using hC

theorem chargeOp_sq_mul_currentOp {Xm X V : Vec15}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXmX : TauCeti.lorentzForm Xm X ≠ 0) :
    (chargeOp X V * chargeOp X V) * currentOp Xm X = chargeOp X V * chargeOp X V := by
  refine LinearMap.ext fun W ↦ realToVec15C_injective ?_
  have hC := congrArg (fun f ↦ f (realToVec15C W))
    (chargeOpC_sq_mul_currentOpC (Xm := realToVec15C Xm) (X := realToVec15C X)
      (V := realToVec15C V) (by rw [lorentzFormC_realToVec15C, hX2]; rfl)
      (by rw [lorentzFormC_realToVec15C, hXV]; rfl)
      (by rw [lorentzFormC_realToVec15C]; exact Complex.ofReal_ne_zero.mpr hXmX))
  simpa only [mul_apply_eq_comp, realToVec15C_chargeOp, realToVec15C_currentOp] using hC

/-- Identity `j_{i+1} q_i^2 - q_i^2 j_i = 0` (`main.tex:295`). -/
theorem currentOp_mul_chargeOp_sq_sub {Xm X Xp V : Vec15}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) (hXmX : TauCeti.lorentzForm Xm X ≠ 0) :
    currentOp X Xp * (chargeOp X V * chargeOp X V) -
      (chargeOp X V * chargeOp X V) * currentOp Xm X = 0 := by
  rw [currentOp_mul_chargeOp_sq hX2 hXV hXXp, chargeOp_sq_mul_currentOp hX2 hXV hXmX, sub_self]

theorem currentOpC_mul_chargeOpC_sub_chargeOpC_mul_currentOpC {Xm X Xp V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    currentOpC X Xp * chargeOpC X V - chargeOpC X V * currentOpC Xm X =
      (lorentzFormC V Xp / lorentzFormC X Xp +
          lorentzFormC V Xm / lorentzFormC X Xm) • rankOneOpC X X -
        (rankOneOpC V X + rankOneOpC X V) := by
  have hVX : lorentzFormC V X = 0 := by rw [lorentzFormC_comm, hXV]
  have hXXm : lorentzFormC X Xm = lorentzFormC Xm X := lorentzFormC_comm X Xm
  refine LinearMap.ext fun W ↦ ?_
  have hjV : currentOpC X Xp V = (lorentzFormC V Xp / lorentzFormC X Xp) • X := by
    rw [currentOpC_apply, hXV, zero_smul, sub_zero, lorentzFormC_comm Xp V, smul_smul,
      inv_mul_eq_div]
  have hqX : chargeOpC X V X = 0 := by simp [chargeOpC_apply, hX2, hVX]
  have h1 : (currentOpC X Xp * chargeOpC X V) W =
      (lorentzFormC V Xp / lorentzFormC X Xp * lorentzFormC X W - lorentzFormC V W) • X := by
    rw [mul_apply_eq_comp, chargeOpC_apply, map_sub, map_smul, map_smul,
      hjV, currentOpC_right_self hX2 hXXp, smul_smul, ← sub_smul]
    congr 1; ring
  have h2 : (chargeOpC X V * currentOpC Xm X) W =
      lorentzFormC X W • V -
        (lorentzFormC V Xm / lorentzFormC X Xm * lorentzFormC X W) • X := by
    rw [mul_apply_eq_comp, currentOpC_apply, map_smul, map_sub, map_smul,
      map_smul, hqX, smul_zero, sub_zero, chargeOpC_apply, smul_sub, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_smul, ← hXXm]
    congr 1
    · congr 1
      rw [mul_comm (lorentzFormC X W), ← mul_assoc, inv_mul_cancel₀ (hXXm ▸ hXmX), one_mul]
    · congr 1
      rw [mul_comm (lorentzFormC X W), ← mul_assoc, inv_mul_eq_div]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, rankOneOpC_apply,
    h1, h2, add_smul, sub_smul, smul_smul]
  abel

theorem currentOp_mul_chargeOp_sub_chargeOp_mul_currentOp {Xm X Xp V : Vec15}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) (hXmX : TauCeti.lorentzForm Xm X ≠ 0) :
    currentOp X Xp * chargeOp X V - chargeOp X V * currentOp Xm X =
      (TauCeti.lorentzForm V Xp / TauCeti.lorentzForm X Xp +
          TauCeti.lorentzForm V Xm / TauCeti.lorentzForm X Xm) • rankOneOp X X -
        (rankOneOp V X + rankOneOp X V) := by
  refine LinearMap.ext fun W ↦ realToVec15C_injective ?_
  have hC := congrArg (fun f ↦ f (realToVec15C W))
    (currentOpC_mul_chargeOpC_sub_chargeOpC_mul_currentOpC (Xm := realToVec15C Xm)
      (X := realToVec15C X) (Xp := realToVec15C Xp) (V := realToVec15C V)
      (by rw [lorentzFormC_realToVec15C, hX2]; rfl)
      (by rw [lorentzFormC_realToVec15C, hXV]; rfl)
      (by rw [lorentzFormC_realToVec15C]; exact Complex.ofReal_ne_zero.mpr hXXp)
      (by rw [lorentzFormC_realToVec15C]; exact Complex.ofReal_ne_zero.mpr hXmX))
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    mul_apply_eq_comp, lorentzFormC_realToVec15C, map_sub, map_smul, map_add,
    realToVec15C_chargeOp, realToVec15C_currentOp, realToVec15C_rankOneOp] at hC ⊢
  rw [← Complex.coe_smul]
  push_cast
  exact hC

/-- Complexified commutator identity `ℒ (j_{i+1} q_i - q_i j_i) = ∂_t (q_i^2)`
(`main.tex:294-295`). -/
theorem commutator_currentOpC_chargeOpC {Xm X Xp V : Vec15C} {Lval dL : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) (hLval : Lval ≠ 0)
    (hVir2 : lorentzFormC V Xp / lorentzFormC X Xp +
      lorentzFormC V Xm / lorentzFormC X Xm = -dL / Lval) :
    Lval • (currentOpC X Xp * chargeOpC X V - chargeOpC X V * currentOpC Xm X) =
      (-dL) • rankOneOpC X X - Lval • (rankOneOpC V X + rankOneOpC X V) := by
  rw [currentOpC_mul_chargeOpC_sub_chargeOpC_mul_currentOpC hX2 hXV hXXp hXmX, hVir2, smul_sub,
    smul_smul, mul_div_cancel₀ _ hLval]

/-- Commutator identity `ℒ (j_{i+1} q_i - q_i j_i) = ∂_t (q_i^2)` under the second Virasoro
constraint (`main.tex:294-295`). -/
theorem commutator_currentOp_chargeOp {Xm X Xp V : Vec15} {Lval dL : ℝ}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) (hXmX : TauCeti.lorentzForm Xm X ≠ 0)
    (hLval : Lval ≠ 0)
    (hVir2 : TauCeti.lorentzForm V Xp / TauCeti.lorentzForm X Xp +
      TauCeti.lorentzForm V Xm / TauCeti.lorentzForm X Xm = -dL / Lval) :
    Lval • (currentOp X Xp * chargeOp X V - chargeOp X V * currentOp Xm X) =
      (-dL) • rankOneOp X X - Lval • (rankOneOp V X + rankOneOp X V) := by
  rw [currentOp_mul_chargeOp_sub_chargeOp_mul_currentOp hX2 hXV hXXp hXmX, hVir2, smul_sub,
    smul_smul, mul_div_cancel₀ _ hLval]

/-- Symmetry of the discrete current-charge commutator:
`q_i j_{i+1} - j_i q_i = j_{i+1} q_i - q_i j_i` in `ℂ^{1,5}`. -/
theorem chargeOpC_mul_currentOpC_sub_currentOpC_mul_chargeOpC {Xm X Xp V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    chargeOpC X V * currentOpC X Xp - currentOpC Xm X * chargeOpC X V =
      currentOpC X Xp * chargeOpC X V - chargeOpC X V * currentOpC Xm X := by
  have hVX : lorentzFormC V X = 0 := by rw [lorentzFormC_comm, hXV]
  have hXXm : lorentzFormC X Xm = lorentzFormC Xm X := lorentzFormC_comm X Xm
  rw [currentOpC_mul_chargeOpC_sub_chargeOpC_mul_currentOpC hX2 hXV hXXp hXmX]
  refine LinearMap.ext fun W ↦ ?_
  have hqX : chargeOpC X V X = 0 := by simp [chargeOpC_apply, hX2, hVX]
  have hjV : currentOpC Xm X V = -(lorentzFormC V Xm / lorentzFormC X Xm) • X := by
    rw [currentOpC_apply, hXV, zero_smul, zero_sub, lorentzFormC_comm Xm V, smul_neg,
      smul_smul, ← hXXm, inv_mul_eq_div, ← neg_smul]
  have h1 : (chargeOpC X V * currentOpC X Xp) W =
      -(lorentzFormC X W • V) +
        (lorentzFormC V Xp / lorentzFormC X Xp * lorentzFormC X W) • X := by
    rw [mul_apply_eq_comp, currentOpC_apply, map_smul, map_sub, map_smul,
      map_smul, hqX, smul_zero, zero_sub, chargeOpC_apply, smul_neg, smul_sub, smul_smul,
      smul_smul, smul_sub, smul_smul, smul_smul, neg_sub, sub_eq_neg_add]
    congr 1
    · congr 2
      rw [mul_comm (lorentzFormC X W), ← mul_assoc, inv_mul_cancel₀ hXXp, one_mul]
    · congr 1
      rw [mul_comm (lorentzFormC X W), ← mul_assoc, inv_mul_eq_div]
  have h2 : (currentOpC Xm X * chargeOpC X V) W =
      -(lorentzFormC V Xm / lorentzFormC X Xm * lorentzFormC X W) • X +
        lorentzFormC V W • X := by
    rw [mul_apply_eq_comp, chargeOpC_apply, map_sub, map_smul, map_smul,
      hjV, currentOpC_left_self hX2 hXmX, smul_neg, sub_neg_eq_add, smul_smul, mul_neg,
      mul_comm (lorentzFormC X W)]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, rankOneOpC_apply,
    h1, h2, add_smul, neg_smul, smul_smul]
  abel

/-- Symmetry of the discrete current-charge commutator:
`q_i j_{i+1} - j_i q_i = j_{i+1} q_i - q_i j_i` in `ℝ^{1,5}`. -/
theorem chargeOp_mul_currentOp_sub_currentOp_mul_chargeOp {Xm X Xp V : Vec15}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) (hXmX : TauCeti.lorentzForm Xm X ≠ 0) :
    chargeOp X V * currentOp X Xp - currentOp Xm X * chargeOp X V =
      currentOp X Xp * chargeOp X V - chargeOp X V * currentOp Xm X := by
  refine LinearMap.ext fun W ↦ realToVec15C_injective ?_
  have hC := congrArg (fun f ↦ f (realToVec15C W))
    (chargeOpC_mul_currentOpC_sub_currentOpC_mul_chargeOpC (Xm := realToVec15C Xm)
      (X := realToVec15C X) (Xp := realToVec15C Xp) (V := realToVec15C V)
      (by rw [lorentzFormC_realToVec15C, hX2]; rfl)
      (by rw [lorentzFormC_realToVec15C, hXV]; rfl)
      (by rw [lorentzFormC_realToVec15C]; exact Complex.ofReal_ne_zero.mpr hXXp)
      (by rw [lorentzFormC_realToVec15C]; exact Complex.ofReal_ne_zero.mpr hXmX))
  simpa only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    realToVec15C_chargeOp, realToVec15C_currentOp] using hC

/-- Complexified expansion of `𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i` (`main.tex:288,292-295`). -/
theorem laxV6OpC_mul_laxL6OpC_sub {Xm X Xp V : Vec15C} {Lval u : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) (hu : u ≠ 0) :
    laxV6OpC Lval u X Xp * laxL6OpC X V u - laxL6OpC X V u * laxV6OpC Lval u Xm X =
      (u * Lval / 2) • (currentOpC X Xp - currentOpC Xm X) +
        (Lval / 2) • (currentOpC X Xp * chargeOpC X V - chargeOpC X V * currentOpC Xm X) := by
  simp only [laxV6OpC_def, laxL6OpC_def, add_mul, mul_add, smul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  have hidR : currentOpC X Xp * (LinearMap.id : Vec15C →ₗ[ℂ] Vec15C) = currentOpC X Xp :=
    LinearMap.comp_id _
  have hidL : (LinearMap.id : Vec15C →ₗ[ℂ] Vec15C) * currentOpC Xm X = currentOpC Xm X :=
    LinearMap.id_comp _
  have h1 : u ^ 2 * (Lval / (2 * u)) = u * Lval / 2 := by field_simp
  have h1' : Lval / (2 * u) * u ^ 2 = u * Lval / 2 := by field_simp
  have h2 : u * (Lval / (2 * u)) = Lval / 2 := by field_simp
  have h2' : Lval / (2 * u) * u = Lval / 2 := by field_simp
  have h3 : (1 / 2 : ℂ) * (Lval / (2 * u)) = Lval / (4 * u) := by ring
  have h3' : Lval / (2 * u) * (1 / 2 : ℂ) = Lval / (4 * u) := by ring
  rw [hidR, hidL, h1, h1', h2, h2', h3, h3', currentOpC_mul_chargeOpC_sq hX2 hXV hXXp,
    chargeOpC_sq_mul_currentOpC hX2 hXV hXmX, smul_sub, smul_sub]
  abel

/-- Expansion of `𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i` (`main.tex:288,292-295`). -/
theorem laxV6Op_mul_laxL6Op_sub {Xm X Xp V : Vec15} {Lval u : ℝ}
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) (hXmX : TauCeti.lorentzForm Xm X ≠ 0) (hu : u ≠ 0) :
    laxV6Op Lval u X Xp * laxL6Op X V u - laxL6Op X V u * laxV6Op Lval u Xm X =
      (u * Lval / 2) • (currentOp X Xp - currentOp Xm X) +
        (Lval / 2) • (currentOp X Xp * chargeOp X V - chargeOp X V * currentOp Xm X) := by
  simp only [laxV6Op_def, laxL6Op_def, add_mul, mul_add, smul_add, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  have hidR : currentOp X Xp * (LinearMap.id : Vec15 →ₗ[ℝ] Vec15) = currentOp X Xp :=
    LinearMap.comp_id _
  have hidL : (LinearMap.id : Vec15 →ₗ[ℝ] Vec15) * currentOp Xm X = currentOp Xm X :=
    LinearMap.id_comp _
  have h1 : u ^ 2 * (Lval / (2 * u)) = u * Lval / 2 := by field_simp
  have h1' : Lval / (2 * u) * u ^ 2 = u * Lval / 2 := by field_simp
  have h2 : u * (Lval / (2 * u)) = Lval / 2 := by field_simp
  have h2' : Lval / (2 * u) * u = Lval / 2 := by field_simp
  have h3 : (1 / 2 : ℝ) * (Lval / (2 * u)) = Lval / (4 * u) := by ring
  have h3' : Lval / (2 * u) * (1 / 2 : ℝ) = Lval / (4 * u) := by ring
  rw [hidR, hidL, h1, h1', h2, h2', h3, h3', currentOp_mul_chargeOp_sq hX2 hXV hXXp,
    chargeOp_sq_mul_currentOp hX2 hXV hXmX, smul_sub, smul_sub]
  abel

end Papers.arxiv_1903_10508
