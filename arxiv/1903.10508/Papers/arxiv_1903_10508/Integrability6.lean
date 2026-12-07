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
public import Papers.arxiv_1903_10508.Integrability6Algebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classical Integrability of the Fishchain in Representation `6`

Discrete zero-curvature condition Eq. (15), conservation of the representation `6`
transfer matrix `𝕋^6(u)` (Eq. (16)), and the sign discrepancy resolution on `𝕋^6(0)`
(`main.tex:286-295`) for Gromov and Sever's holographic fishchain (`arXiv:1903.10508v3`). The
underlying algebraic rank-one, `q_i^2`, and current-charge commutator identities are proved in
`Papers.arxiv_1903_10508.Integrability6Algebra` and re-exported here. All results use standard
Lean axioms only.

## Main declarations

* `Papers.arxiv_1903_10508.hasDerivAt_chargeOp_of_eom`,
  `Papers.arxiv_1903_10508.secondVirasoro_of_eom`,
  `Papers.arxiv_1903_10508.hasDerivAt_chargeOp_sq_of_virasoro`: time derivatives of `q_i` and
  `q_i^2` and the second Virasoro relation (Eq. (14), Eq. (13)).
* `Papers.arxiv_1903_10508.hasDerivAt_laxL6Op`,
  `Papers.arxiv_1903_10508.hasDerivAt_monodromy6Op`,
  `Papers.arxiv_1903_10508.hasDerivAt_transfer6_zero`,
  `Papers.arxiv_1903_10508.transfer6_const_on_convex`: discrete zero-curvature condition
  `∂_t 𝕃_i = 𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i`, monodromy commutator `∂_t Ω = [𝕍_0, Ω]`, and
  conservation of `𝕋^6(u)` (real, complexified, and EOM versions).
* `Papers.arxiv_1903_10508.transfer6_zero_eq_one`,
  `Papers.arxiv_1903_10508.transfer6C_zero_of_branch`,
  `Papers.arxiv_1903_10508.transfer6_zero_paper_claim_false`: exact formula
  `𝕋^6(0) = (ℒ/2)^J ∏ (-X_i · X_{i+1})`, showing `𝕋^6(0) = 1` on the positive branch
  Eq. (11), `(-1)^J` on the negative branch, and an explicit `J = 3` refutation of
  `𝕋^6(0) = (-1)^J` on the principal branch (`main.tex:295`).

## Source correspondence

* `main.tex:276-278` (Eq. (14)): charge/current operator derivatives from Eq. (12)
* `main.tex:286-295` (Eq. (15), Eq. (16)): zero curvature, `q_i^2` derivative,
  `𝕋^6(u)` conservation, and `𝕋^6(0)` branch evaluation

## Formalization notes

* `main.tex:295` claims `\mathbb{T}^{\bf 6}(0) = (-1)^J` from the Virasoro constraint
  Eq. (11). On the principal positive branch `fishchainPotential`, `𝕋^6(0) = 1`,
  proved for all `J` and refuted at `J = 3` in `transfer6_zero_paper_claim_false`. The
  value `(-1)^J` occurs on the negative branch `-fishchainPotential`.
-/

public section

namespace Papers.arxiv_1903_10508

open Real

/-! ### Continuous bilinear lifts and derivative plumbing -/

private noncomputable def clmBilin {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (f : E →ₗ[𝕜] E →ₗ[𝕜] G) :
    E →L[𝕜] E →L[𝕜] G :=
  ((LinearMap.toContinuousLinearMap :
    (E →ₗ[𝕜] G) ≃ₗ[𝕜] (E →L[𝕜] G)).toLinearMap.comp f).toContinuousLinearMap

@[simp]
private lemma clmBilin_apply {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (f : E →ₗ[𝕜] E →ₗ[𝕜] G) (A B : E) :
    clmBilin f A B = f A B := rfl

private noncomputable def bivectorLMBilin : Vec15 →ₗ[ℝ] Vec15 →ₗ[ℝ] (Vec15 →L[ℝ] Vec15) where
  toFun A :=
    { toFun := fun B ↦ (bivectorOp A B).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', bivectorOp_apply, map_add,
          add_smul, smul_add]
        abel
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [bivectorOp_apply, smul_sub, smul_smul, mul_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [bivectorOp_add_left]
  map_smul' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [bivectorOp_smul_left]

private noncomputable def bivectorLMBilinC :
    Vec15C →ₗ[ℂ] Vec15C →ₗ[ℂ] (Vec15C →L[ℂ] Vec15C) where
  toFun A :=
    { toFun := fun B ↦ (bivectorOpC A B).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', bivectorOpC_apply, map_add,
          LinearMap.add_apply, add_smul, smul_add]
        abel
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [bivectorOpC_apply, smul_sub, smul_smul, mul_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [bivectorOpC_add_left]
  map_smul' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
    simp [bivectorOpC_smul_left]

private noncomputable def rankOneLMBilin : Vec15 →ₗ[ℝ] Vec15 →ₗ[ℝ] (Vec15 →L[ℝ] Vec15) where
  toFun A :=
    { toFun := fun B ↦ (rankOneOp A B).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul, mul_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul]

private noncomputable def rankOneLMBilinC :
    Vec15C →ₗ[ℂ] Vec15C →ₗ[ℂ] (Vec15C →L[ℂ] Vec15C) where
  toFun A :=
    { toFun := fun B ↦ (rankOneOpC A B).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul, mul_comm] }
  map_add' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [add_smul]
  map_smul' _ _ := LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul]

private noncomputable def traceCLM : (Vec15 →L[ℝ] Vec15) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ Vec15).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

private noncomputable def traceCLMC : (Vec15C →L[ℂ] Vec15C) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ Vec15C).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

lemma hasDerivAt_lorentzForm {X Y : ℝ → Vec15} {X' Y' : Vec15} {t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ TauCeti.lorentzForm (X s) (Y s))
      (TauCeti.lorentzForm (X t) Y' + TauCeti.lorentzForm X' (Y t)) t :=
  (TauCeti.lorentzForm : Vec15 →L[ℝ] Vec15 →L[ℝ] ℝ).hasDerivAt_of_bilinear
    (fun _ ↦ hX) (fun _ ↦ hY)

lemma hasDerivAt_lorentzFormC {X Y : ℂ → Vec15C} {X' Y' : Vec15C} {t : ℂ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ lorentzFormC (X s) (Y s))
      (lorentzFormC (X t) Y' + lorentzFormC X' (Y t)) t := by
  simpa only [clmBilin_apply] using
    (clmBilin lorentzFormC).hasDerivAt_of_bilinear (fun _ ↦ hX) (fun _ ↦ hY)

lemma lorentzForm_deriv_eq_zero {X : ℝ → Vec15} {V : Vec15} {t : ℝ}
    (hX2 : ∀ s, TauCeti.lorentzForm (X s) (X s) = 0) (hX : HasDerivAt X V t) :
    TauCeti.lorentzForm (X t) V = 0 := by
  have hd := hasDerivAt_lorentzForm hX hX
  have hd0 : HasDerivAt (fun s ↦ TauCeti.lorentzForm (X s) (X s)) 0 t := by
    simpa only [hX2] using hasDerivAt_const t (0 : ℝ)
  have heq := hd.unique hd0
  rw [TauCeti.lorentzForm_comm V (X t)] at heq
  linarith

lemma lorentzFormC_deriv_eq_zero {X : ℂ → Vec15C} {V : Vec15C} {t : ℂ}
    (hX2 : ∀ s, lorentzFormC (X s) (X s) = 0) (hX : HasDerivAt X V t) :
    lorentzFormC (X t) V = 0 := by
  have hd := hasDerivAt_lorentzFormC hX hX
  have hd0 : HasDerivAt (fun s ↦ lorentzFormC (X s) (X s)) 0 t := by
    simpa only [hX2] using hasDerivAt_const t (0 : ℂ)
  have heq := hd.unique hd0
  rw [lorentzFormC_comm V (X t), ← two_mul] at heq
  exact (mul_eq_zero.mp heq).resolve_left two_ne_zero

/-- Time derivative of the site charge `q_i` from `\label{eomX}` (`\label{qcons}`). -/
theorem hasDerivAt_chargeOp_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {Lval : ℝ → ℝ} {i : Fin J} {t : ℝ}
    (hX : HasDerivAt (X i) (V i t) t) (hV : HasDerivAt (V i) (A i t) t)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)) :
    HasDerivAt (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOp (X i t) (X (i + 1) t) -
        currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap) t := by
  have hd := (clmBilin bivectorLMBilin).hasDerivAt_of_bilinear (fun _ ↦ hV) (fun _ ↦ hX)
  have hfun : (fun s ↦ clmBilin bivectorLMBilin (V i s) (X i s)) =
      (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap) := by
    funext s; simp [bivectorLMBilin, chargeOp_def]
  rw [hfun] at hd
  refine hd.congr_deriv (ContinuousLinearMap.ext fun W ↦ ?_)
  have hop : bivectorOp (V i t) (V i t) + bivectorOp (A i t) (X i t) =
      (Lval t / 2) • (currentOp (X i t) (X (i + 1) t) - currentOp (X (i - 1) t) (X i t)) := by
    rw [bivectorOp_self, zero_add, heom, sub_eq_add_neg, bivectorOp_add_left,
      bivectorOp_smul_left, bivectorOp_self, smul_zero, zero_add, ← neg_smul,
      bivectorOp_smul_left, bivectorOp_add_left, bivectorOp_smul_left, bivectorOp_smul_left,
      bivectorOp_skew (X (i + 1) t) (X i t), TauCeti.lorentzForm_comm (X (i + 1) t) (X i t),
      TauCeti.lorentzForm_comm (X i t) (X (i - 1) t), smul_neg, ← currentOp_def, ← currentOp_def]
    simp only [smul_add, smul_neg, neg_smul, smul_sub]; abel
  simpa [bivectorLMBilin] using congrArg (fun f ↦ f W) hop

/-- Complexified derivative of `q_i` from the fishchain equation of motion. -/
theorem hasDerivAt_chargeOpC_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℂ → Vec15C}
    {eta : Fin J → ℂ → ℂ} {Lval : ℂ → ℂ} {i : Fin J} {t : ℂ}
    (hX : HasDerivAt (X i) (V i t) t) (hV : HasDerivAt (V i) (A i t) t)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((lorentzFormC (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (lorentzFormC (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)) :
    HasDerivAt (fun s ↦ (chargeOpC (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOpC (X i t) (X (i + 1) t) -
        currentOpC (X (i - 1) t) (X i t))).toContinuousLinearMap) t := by
  have hd := (clmBilin bivectorLMBilinC).hasDerivAt_of_bilinear (fun _ ↦ hV) (fun _ ↦ hX)
  have hfun : (fun s ↦ clmBilin bivectorLMBilinC (V i s) (X i s)) =
      (fun s ↦ (chargeOpC (X i s) (V i s)).toContinuousLinearMap) := by
    funext s; simp [bivectorLMBilinC, chargeOpC_def]
  rw [hfun] at hd
  refine hd.congr_deriv (ContinuousLinearMap.ext fun W ↦ ?_)
  have hop : bivectorOpC (V i t) (V i t) + bivectorOpC (A i t) (X i t) =
      (Lval t / 2) • (currentOpC (X i t) (X (i + 1) t) - currentOpC (X (i - 1) t) (X i t)) := by
    rw [bivectorOpC_self, zero_add, heom, sub_eq_add_neg, bivectorOpC_add_left,
      bivectorOpC_smul_left, bivectorOpC_self, smul_zero, zero_add, ← neg_smul,
      bivectorOpC_smul_left, bivectorOpC_add_left, bivectorOpC_smul_left, bivectorOpC_smul_left,
      bivectorOpC_skew (X (i + 1) t) (X i t), lorentzFormC_comm (X (i + 1) t) (X i t),
      lorentzFormC_comm (X i t) (X (i - 1) t), smul_neg, ← currentOpC_def, ← currentOpC_def]
    simp only [smul_add, smul_neg, neg_smul, smul_sub]; abel
  simpa [bivectorLMBilinC] using congrArg (fun f ↦ f W) hop

/-- Second Virasoro relation `\label{Vir2}` derived from `\label{eomX}` and `V_i^2 = Lval`. -/
theorem secondVirasoro_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {Lval : ℝ → ℝ} {dL : ℝ} {i : Fin J} {t : ℝ}
    (hV : HasDerivAt (V i) (A i t) t)
    (hV2 : ∀ s, TauCeti.lorentzForm (V i s) (V i s) = Lval s)
    (hL : HasDerivAt Lval dL t) (hL0 : Lval t ≠ 0)
    (hXV : TauCeti.lorentzForm (X i t) (V i t) = 0)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)) :
    TauCeti.lorentzForm (V i t) (X (i + 1) t) / TauCeti.lorentzForm (X i t) (X (i + 1) t) +
      TauCeti.lorentzForm (V i t) (X (i - 1) t) / TauCeti.lorentzForm (X i t) (X (i - 1) t) =
        -dL / Lval t := by
  have heq := (hasDerivAt_lorentzForm hV hV).unique
    ((hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hV2 s)) :
      HasDerivAt (fun s ↦ TauCeti.lorentzForm (V i s) (V i s)) dL t)
  rw [TauCeti.lorentzForm_comm (A i t) (V i t)] at heq
  have hVA : TauCeti.lorentzForm (V i t) (A i t) = -(Lval t / 2) *
      (TauCeti.lorentzForm (V i t) (X (i + 1) t) / TauCeti.lorentzForm (X i t) (X (i + 1) t) +
        TauCeti.lorentzForm (V i t) (X (i - 1) t) /
          TauCeti.lorentzForm (X i t) (X (i - 1) t)) := by
    rw [heom, map_sub, map_smul, map_smul, map_add, map_smul, map_smul,
      TauCeti.lorentzForm_comm (V i t) (X i t), hXV, smul_eq_mul, mul_zero, zero_sub,
      TauCeti.lorentzForm_comm (X (i + 1) t) (X i t)]
    simp only [smul_eq_mul, inv_mul_eq_div]; ring
  rw [hVA] at heq
  exact eq_div_of_mul_eq hL0 (by linear_combination -heq)

/-- Complexified second Virasoro relation `\label{Vir2}`. -/
theorem secondVirasoroC_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℂ → Vec15C}
    {eta : Fin J → ℂ → ℂ} {Lval : ℂ → ℂ} {dL : ℂ} {i : Fin J} {t : ℂ}
    (hV : HasDerivAt (V i) (A i t) t)
    (hV2 : ∀ s, lorentzFormC (V i s) (V i s) = Lval s)
    (hL : HasDerivAt Lval dL t) (hL0 : Lval t ≠ 0)
    (hXV : lorentzFormC (X i t) (V i t) = 0)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((lorentzFormC (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (lorentzFormC (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)) :
    lorentzFormC (V i t) (X (i + 1) t) / lorentzFormC (X i t) (X (i + 1) t) +
      lorentzFormC (V i t) (X (i - 1) t) / lorentzFormC (X i t) (X (i - 1) t) =
        -dL / Lval t := by
  have heq := (hasDerivAt_lorentzFormC hV hV).unique
    ((hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ hV2 s)) :
      HasDerivAt (fun s ↦ lorentzFormC (V i s) (V i s)) dL t)
  rw [lorentzFormC_comm (A i t) (V i t)] at heq
  have hVA : lorentzFormC (V i t) (A i t) = -(Lval t / 2) *
      (lorentzFormC (V i t) (X (i + 1) t) / lorentzFormC (X i t) (X (i + 1) t) +
        lorentzFormC (V i t) (X (i - 1) t) / lorentzFormC (X i t) (X (i - 1) t)) := by
    rw [heom, map_sub, map_smul, map_smul, map_add, map_smul, map_smul,
      lorentzFormC_comm (V i t) (X i t), hXV, smul_eq_mul, mul_zero, zero_sub,
      lorentzFormC_comm (X (i + 1) t) (X i t)]
    simp only [smul_eq_mul, inv_mul_eq_div]; ring
  rw [hVA] at heq
  exact eq_div_of_mul_eq hL0 (by linear_combination -heq)

/-- Paper proof of `∂_t(q_i^2) = ℒ (j_{i+1} q_i - q_i j_i)` via `q_i^2 = -ℒ X_i X_i` and the
second Virasoro relation (`main.tex:294-295`). -/
theorem hasDerivAt_chargeOp_sq_of_virasoro {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15}
    {Lval : ℝ → ℝ} {dL : ℝ} {i : Fin J} {t : ℝ}
    (hX : ∀ s, HasDerivAt (X i) (V i s) s)
    (hX2 : ∀ s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hV2 : ∀ s, TauCeti.lorentzForm (V i s) (V i s) = Lval s)
    (hL : HasDerivAt Lval dL t) (hL0 : Lval t ≠ 0)
    (hXXp : TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : TauCeti.lorentzForm (X (i - 1) t) (X i t) ≠ 0)
    (hVir2 : TauCeti.lorentzForm (V i t) (X (i + 1) t) /
      TauCeti.lorentzForm (X i t) (X (i + 1) t) +
        TauCeti.lorentzForm (V i t) (X (i - 1) t) /
          TauCeti.lorentzForm (X i t) (X (i - 1) t) = -dL / Lval t) :
    HasDerivAt
      (fun s ↦ (chargeOp (X i s) (V i s) * chargeOp (X i s) (V i s)).toContinuousLinearMap)
      ((Lval t • (currentOp (X i t) (X (i + 1) t) * chargeOp (X i t) (V i t) -
        chargeOp (X i t) (V i t) * currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap)
      t := by
  have hfun : (fun s ↦
      (chargeOp (X i s) (V i s) * chargeOp (X i s) (V i s)).toContinuousLinearMap) =
      (fun s ↦ (-Lval s) • clmBilin rankOneLMBilin (X i s) (X i s)) := by
    funext s
    rw [chargeOp_sq_eq_rankOneOp (hX2 s) (lorentzForm_deriv_eq_zero hX2 (hX s)) (hV2 s),
      map_smul, clmBilin_apply]
    rfl
  rw [hfun]
  have hd := hL.neg.smul
    ((clmBilin rankOneLMBilin).hasDerivAt_of_bilinear (fun _ ↦ hX t) (fun _ ↦ hX t))
  refine hd.congr_deriv (ContinuousLinearMap.ext fun W ↦ ?_)
  have hcom := commutator_currentOp_chargeOp (hX2 t) (lorentzForm_deriv_eq_zero hX2 (hX t))
    hXXp hXmX hL0 hVir2
  have hW := congrArg (fun f ↦ f W) hcom
  simp only [clmBilin_apply, rankOneLMBilin, LinearMap.coe_mk, AddHom.coe_mk, add_apply,
    neg_apply, smul_apply, Pi.neg_apply, neg_smul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    smul_add] at hW ⊢
  rw [hW]; abel

/-- Complexified proof of `∂_t(q_i^2) = ℒ (j_{i+1} q_i - q_i j_i)` via `q_i^2 = -ℒ X_i X_i`
and the second Virasoro relation (`main.tex:294-295`). -/
theorem hasDerivAt_chargeOpC_sq_of_virasoro {J : ℕ} [NeZero J] {X V : Fin J → ℂ → Vec15C}
    {Lval : ℂ → ℂ} {dL : ℂ} {i : Fin J} {t : ℂ}
    (hX : ∀ s, HasDerivAt (X i) (V i s) s)
    (hX2 : ∀ s, lorentzFormC (X i s) (X i s) = 0)
    (hV2 : ∀ s, lorentzFormC (V i s) (V i s) = Lval s)
    (hL : HasDerivAt Lval dL t) (hL0 : Lval t ≠ 0)
    (hXXp : lorentzFormC (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : lorentzFormC (X (i - 1) t) (X i t) ≠ 0)
    (hVir2 : lorentzFormC (V i t) (X (i + 1) t) /
      lorentzFormC (X i t) (X (i + 1) t) +
        lorentzFormC (V i t) (X (i - 1) t) /
          lorentzFormC (X i t) (X (i - 1) t) = -dL / Lval t) :
    HasDerivAt
      (fun s ↦ (chargeOpC (X i s) (V i s) * chargeOpC (X i s) (V i s)).toContinuousLinearMap)
      ((Lval t • (currentOpC (X i t) (X (i + 1) t) * chargeOpC (X i t) (V i t) -
        chargeOpC (X i t) (V i t) * currentOpC (X (i - 1) t) (X i t))).toContinuousLinearMap)
      t := by
  have hfun : (fun s ↦
      (chargeOpC (X i s) (V i s) * chargeOpC (X i s) (V i s)).toContinuousLinearMap) =
      (fun s ↦ (-Lval s) • clmBilin rankOneLMBilinC (X i s) (X i s)) := by
    funext s
    rw [chargeOpC_sq_eq_rankOneOpC (hX2 s) (lorentzFormC_deriv_eq_zero hX2 (hX s)) (hV2 s),
      map_smul, clmBilin_apply]
    rfl
  rw [hfun]
  have hd := hL.neg.smul
    ((clmBilin rankOneLMBilinC).hasDerivAt_of_bilinear (fun _ ↦ hX t) (fun _ ↦ hX t))
  refine hd.congr_deriv (ContinuousLinearMap.ext fun W ↦ ?_)
  have hcom := commutator_currentOpC_chargeOpC (hX2 t) (lorentzFormC_deriv_eq_zero hX2 (hX t))
    hXXp hXmX hL0 hVir2
  have hW := congrArg (fun f ↦ f W) hcom
  simp only [clmBilin_apply, rankOneLMBilinC, LinearMap.coe_mk, AddHom.coe_mk, add_apply,
    neg_apply, smul_apply, Pi.neg_apply, neg_smul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
    smul_add] at hW ⊢
  rw [hW]; abel

/-- Pointwise Leibniz-rule derivative of `q_i^2` from `∂_t q_i = (ℒ/2)(j_{i+1} - j_i)`. -/
theorem hasDerivAt_chargeOp_sq {Xm X Xp V : Vec15} {Q : ℝ → (Vec15 →ₗ[ℝ] Vec15)}
    {Lval t : ℝ} (hQt : Q t = chargeOp X V)
    (hQ : HasDerivAt (fun s ↦ (Q s).toContinuousLinearMap)
      (((Lval / 2) • (currentOp X Xp - currentOp Xm X)).toContinuousLinearMap) t)
    (hX2 : TauCeti.lorentzForm X X = 0) (hXV : TauCeti.lorentzForm X V = 0)
    (hXXp : TauCeti.lorentzForm X Xp ≠ 0) (hXmX : TauCeti.lorentzForm Xm X ≠ 0) :
    HasDerivAt (fun s ↦ (Q s * Q s).toContinuousLinearMap)
      ((Lval • (currentOp X Xp * chargeOp X V -
        chargeOp X V * currentOp Xm X)).toContinuousLinearMap) t := by
  have hmul : (fun s ↦ (Q s * Q s).toContinuousLinearMap) =
      (fun s ↦ ((Q s).toContinuousLinearMap).comp (Q s).toContinuousLinearMap) :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hmul]
  refine (hQ.clm_comp hQ).congr_deriv (ContinuousLinearMap.ext fun W ↦ ?_)
  have hswap := congrArg (fun f ↦ f W)
    (chargeOp_mul_currentOp_sub_currentOp_mul_chargeOp hX2 hXV hXXp hXmX)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hswap
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', hQt, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp]
  have h1 : (currentOp X Xp (chargeOp X V W) - currentOp Xm X (chargeOp X V W)) +
      (chargeOp X V (currentOp X Xp W) - chargeOp X V (currentOp Xm X W)) =
      (2 : ℝ) • (currentOp X Xp (chargeOp X V W) - chargeOp X V (currentOp Xm X W)) := by
    calc _ = (currentOp X Xp (chargeOp X V W) - chargeOp X V (currentOp Xm X W)) +
          (chargeOp X V (currentOp X Xp W) - currentOp Xm X (chargeOp X V W)) := by abel
      _ = _ := by rw [hswap, two_smul]
  rw [map_smul, map_sub, ← smul_add, h1, smul_smul]; congr 1; ring

/-- Complexified pointwise Leibniz-rule derivative of `q_i^2`. -/
theorem hasDerivAt_chargeOpC_sq {Xm X Xp V : Vec15C} {Q : ℂ → (Vec15C →ₗ[ℂ] Vec15C)}
    {Lval t : ℂ} (hQt : Q t = chargeOpC X V)
    (hQ : HasDerivAt (fun s ↦ (Q s).toContinuousLinearMap)
      (((Lval / 2) • (currentOpC X Xp - currentOpC Xm X)).toContinuousLinearMap) t)
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    HasDerivAt (fun s ↦ (Q s * Q s).toContinuousLinearMap)
      ((Lval • (currentOpC X Xp * chargeOpC X V -
        chargeOpC X V * currentOpC Xm X)).toContinuousLinearMap) t := by
  have hmul : (fun s ↦ (Q s * Q s).toContinuousLinearMap) =
      (fun s ↦ ((Q s).toContinuousLinearMap).comp (Q s).toContinuousLinearMap) :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hmul]
  refine (hQ.clm_comp hQ).congr_deriv (ContinuousLinearMap.ext fun W ↦ ?_)
  have hswap := congrArg (fun f ↦ f W)
    (chargeOpC_mul_currentOpC_sub_currentOpC_mul_chargeOpC hX2 hXV hXXp hXmX)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hswap
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', hQt, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp]
  have h1 : (currentOpC X Xp (chargeOpC X V W) - currentOpC Xm X (chargeOpC X V W)) +
      (chargeOpC X V (currentOpC X Xp W) - chargeOpC X V (currentOpC Xm X W)) =
      (2 : ℂ) • (currentOpC X Xp (chargeOpC X V W) - chargeOpC X V (currentOpC Xm X W)) := by
    calc _ = (currentOpC X Xp (chargeOpC X V W) - chargeOpC X V (currentOpC Xm X W)) +
          (chargeOpC X V (currentOpC X Xp W) - currentOpC Xm X (chargeOpC X V W)) := by abel
      _ = _ := by rw [hswap, two_smul]
  rw [map_smul, map_sub, ← smul_add, h1, smul_smul]; congr 1; ring

/-! ### Discrete zero-curvature condition and conserved transfer matrix (`\label{zerocurvature}`) -/

private lemma hasDerivAt_laxL6Op_combine {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {Q : 𝕜 → (E →ₗ[𝕜] E)} {q jp jm : E →ₗ[𝕜] E} {Lval u t : 𝕜}
    (hQ : HasDerivAt (fun s ↦ (Q s).toContinuousLinearMap)
      (((Lval / 2) • (jp - jm)).toContinuousLinearMap) t)
    (hQ2 : HasDerivAt (fun s ↦ (Q s * Q s).toContinuousLinearMap)
      ((Lval • (jp * q - q * jm)).toContinuousLinearMap) t) :
    HasDerivAt
      (fun s ↦ (u ^ 2 • LinearMap.id + u • Q s + (1 / 2 : 𝕜) • (Q s * Q s)).toContinuousLinearMap)
      (((u * Lval / 2) • (jp - jm) + (Lval / 2) • (jp * q - q * jm)).toContinuousLinearMap) t := by
  have hfun : (fun s ↦
      (u ^ 2 • LinearMap.id + u • Q s + (1 / 2 : 𝕜) • (Q s * Q s)).toContinuousLinearMap) =
      fun s ↦ u ^ 2 • (LinearMap.id : E →ₗ[𝕜] E).toContinuousLinearMap +
        u • (Q s).toContinuousLinearMap + (1 / 2 : 𝕜) • (Q s * Q s).toContinuousLinearMap := by
    funext s; simp only [map_add, map_smul]
  rw [hfun]
  have hd := ((hasDerivAt_const t (u ^ 2 • (LinearMap.id : E →ₗ[𝕜] E).toContinuousLinearMap)).add
    (hQ.const_smul u)).add (hQ2.const_smul (1 / 2 : 𝕜))
  refine hd.congr_deriv ?_
  rw [zero_add, ← map_smul, ← map_smul, ← map_add, smul_smul, smul_smul]
  have hu1 : u * (Lval / 2) = u * Lval / 2 := by ring
  have hu2 : (1 / 2 : 𝕜) * Lval = Lval / 2 := by ring
  rw [hu1, hu2]

/-- Discrete zero-curvature condition `∂_t 𝕃_i = 𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i`
(`\label{zerocurvature}`). -/
theorem hasDerivAt_laxL6Op {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15}
    {Lval : ℝ → ℝ} {i : Fin J} {u t : ℝ}
    (hQ : HasDerivAt (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOp (X i t) (X (i + 1) t) -
        currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : TauCeti.lorentzForm (X (i - 1) t) (X i t) ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ (laxL6Op (X i s) (V i s) u).toContinuousLinearMap)
      ((laxV6Op (Lval t) u (X i t) (X (i + 1) t) * laxL6Op (X i t) (V i t) u -
        laxL6Op (X i t) (V i t) u * laxV6Op (Lval t) u (X (i - 1) t) (X i t)).toContinuousLinearMap)
      t := by
  have hc :=
    hasDerivAt_laxL6Op_combine (u := u) hQ (hasDerivAt_chargeOp_sq rfl hQ hX2 hXV hXXp hXmX)
  rw [laxV6Op_mul_laxL6Op_sub hX2 hXV hXXp hXmX hu]
  exact hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [laxL6Op_def])

/-- Complexified discrete zero-curvature condition `∂_t 𝕃_i = 𝕍_{i+1} 𝕃_i - 𝕃_i 𝕍_i`. -/
theorem hasDerivAt_laxL6OpC {J : ℕ} [NeZero J] {X V : Fin J → ℂ → Vec15C}
    {Lval : ℂ → ℂ} {i : Fin J} {u t : ℂ}
    (hQ : HasDerivAt (fun s ↦ (chargeOpC (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOpC (X i t) (X (i + 1) t) -
        currentOpC (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : lorentzFormC (X i t) (X i t) = 0)
    (hXV : lorentzFormC (X i t) (V i t) = 0)
    (hXXp : lorentzFormC (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : lorentzFormC (X (i - 1) t) (X i t) ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ (laxL6OpC (X i s) (V i s) u).toContinuousLinearMap)
      ((laxV6OpC (Lval t) u (X i t) (X (i + 1) t) * laxL6OpC (X i t) (V i t) u -
        laxL6OpC (X i t) (V i t) u *
          laxV6OpC (Lval t) u (X (i - 1) t) (X i t)).toContinuousLinearMap) t := by
  have hc :=
    hasDerivAt_laxL6Op_combine (u := u) hQ (hasDerivAt_chargeOpC_sq rfl hQ hX2 hXV hXXp hXmX)
  rw [laxV6OpC_mul_laxL6OpC_sub hX2 hXV hXXp hXmX hu]
  exact hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [laxL6OpC_def])

/-- Paper derivation of `\label{zerocurvature}` directly from `\label{eomX}` and
`\label{Vir2}` (`main.tex:294-295`). -/
theorem hasDerivAt_laxL6Op_of_virasoro {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {Lval : ℝ → ℝ} {dL : ℝ} {i : Fin J} {u t : ℝ}
    (hX : ∀ s, HasDerivAt (X i) (V i s) s) (hV : HasDerivAt (V i) (A i t) t)
    (hX2 : ∀ s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hV2 : ∀ s, TauCeti.lorentzForm (V i s) (V i s) = Lval s)
    (hL : HasDerivAt Lval dL t) (hL0 : Lval t ≠ 0)
    (hXXp : TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : TauCeti.lorentzForm (X (i - 1) t) (X i t) ≠ 0)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t))
    (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ (laxL6Op (X i s) (V i s) u).toContinuousLinearMap)
      ((laxV6Op (Lval t) u (X i t) (X (i + 1) t) * laxL6Op (X i t) (V i t) u -
        laxL6Op (X i t) (V i t) u * laxV6Op (Lval t) u (X (i - 1) t) (X i t)).toContinuousLinearMap)
      t := by
  have hXV := lorentzForm_deriv_eq_zero hX2 (hX t)
  have hVir2 := secondVirasoro_of_eom hV hV2 hL hL0 hXV heom
  have hQ := hasDerivAt_chargeOp_of_eom (hX t) hV heom
  have hQ2 := hasDerivAt_chargeOp_sq_of_virasoro hX hX2 hV2 hL hL0 hXXp hXmX hVir2
  have hc := hasDerivAt_laxL6Op_combine (u := u) hQ hQ2
  rw [laxV6Op_mul_laxL6Op_sub (hX2 t) hXV hXXp hXmX hu]
  exact hc.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [laxL6Op_def])

/-- Discrete zero-curvature condition `\label{zerocurvature}` from `\label{eomX}`. -/
theorem hasDerivAt_laxL6Op_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {Lval : ℝ → ℝ} {i : Fin J} {u t : ℝ}
    (hX : HasDerivAt (X i) (V i t) t) (hV : HasDerivAt (V i) (A i t) t)
    (hX2 : TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : TauCeti.lorentzForm (X (i - 1) t) (X i t) ≠ 0)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t))
    (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ (laxL6Op (X i s) (V i s) u).toContinuousLinearMap)
      ((laxV6Op (Lval t) u (X i t) (X (i + 1) t) * laxL6Op (X i t) (V i t) u -
        laxL6Op (X i t) (V i t) u * laxV6Op (Lval t) u (X (i - 1) t) (X i t)).toContinuousLinearMap)
      t :=
  hasDerivAt_laxL6Op (hasDerivAt_chargeOp_of_eom hX hV heom) hX2 hXV hXXp hXmX hu

private lemma finOfNat_add_one {J : ℕ} [NeZero J] (m : ℕ) :
    Fin.ofNat J (m + 1) = Fin.ofNat J m + 1 := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod]

private lemma hasDerivAt_foldl_lax {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {J : ℕ} [NeZero J] (L : Fin J → 𝕜 → (E →ₗ[𝕜] E)) (Vop : Fin J → (E →ₗ[𝕜] E)) {t : 𝕜}
    (hL : ∀ i : Fin J, HasDerivAt (fun s ↦ (L i s).toContinuousLinearMap)
      ((Vop (i + 1) * L i t - L i t * Vop i).toContinuousLinearMap) t) :
    ∀ m ≤ J, HasDerivAt
      (fun s ↦ (((List.finRange J).take m).foldl
        (fun acc i ↦ L i s * acc) LinearMap.id).toContinuousLinearMap)
      ((Vop (Fin.ofNat J m) *
          ((List.finRange J).take m).foldl (fun acc i ↦ L i t * acc) LinearMap.id -
        ((List.finRange J).take m).foldl (fun acc i ↦ L i t * acc) LinearMap.id *
          Vop 0).toContinuousLinearMap)
      t := by
  intro m hm
  induction m with
  | zero =>
    have hz : Vop (Fin.ofNat J 0) * (LinearMap.id : E →ₗ[𝕜] E) - LinearMap.id * Vop 0 = 0 :=
      LinearMap.ext fun _ ↦ by simp
    simpa only [List.take_zero, List.foldl_nil, hz, map_zero] using
      hasDerivAt_const t (LinearMap.id : E →ₗ[𝕜] E).toContinuousLinearMap
  | succ m ih =>
    have hm_lt : m < J := hm
    have hih := ih (Nat.le_of_succ_le hm)
    have htake : (List.finRange J).take (m + 1) = (List.finRange J).take m ++ [⟨m, hm_lt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hm_lt), List.getElem_finRange]
      rfl
    have hmk : (⟨m, hm_lt⟩ : Fin J) = Fin.ofNat J m :=
      Fin.ext (Nat.mod_eq_of_lt hm_lt).symm
    let P : 𝕜 → (E →ₗ[𝕜] E) := fun s ↦
      ((List.finRange J).take m).foldl (fun acc i ↦ L i s * acc) LinearMap.id
    have hfold : ∀ s, (((List.finRange J).take (m + 1)).foldl
        (fun acc i ↦ L i s * acc) LinearMap.id).toContinuousLinearMap =
        (L (Fin.ofNat J m) s).toContinuousLinearMap.comp (P s).toContinuousLinearMap := by
      intro s
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hmk]
      exact ContinuousLinearMap.ext fun _ ↦ rfl
    have hcomp := (hL (Fin.ofNat J m)).clm_comp hih
    have hderiv :
        (Vop (Fin.ofNat J m + 1) * L (Fin.ofNat J m) t -
            L (Fin.ofNat J m) t * Vop (Fin.ofNat J m)) * P t +
          L (Fin.ofNat J m) t * (Vop (Fin.ofNat J m) * P t - P t * Vop 0) =
        Vop (Fin.ofNat J (m + 1)) * (L (Fin.ofNat J m) t * P t) -
          (L (Fin.ofNat J m) t * P t) * Vop 0 := by
      rw [finOfNat_add_one]; noncomm_ring
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hfold)).congr_deriv ?_
    refine ContinuousLinearMap.ext fun W ↦ ?_
    have hW := congrArg (fun f ↦ f W) hderiv
    have hfoldt : ((List.finRange J).take (m + 1)).foldl (fun acc i ↦ L i t * acc) LinearMap.id =
        L (Fin.ofNat J m) t * P t := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hmk]
    rw [hfoldt]
    simpa only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.add_apply, ← mul_apply_eq_comp] using hW

/-- Time derivative of the ordered monodromy `∂_t Ω^6 = [𝕍^6_0, Ω^6]` (`main.tex:288-290`). -/
theorem hasDerivAt_monodromy6Op {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15}
    {Lval : ℝ → ℝ} {u t : ℝ}
    (hQ : ∀ i : Fin J, HasDerivAt (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOp (X i t) (X (i + 1) t) -
        currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ (monodromy6Op (fun k ↦ X k s) (fun k ↦ V k s) u).toContinuousLinearMap)
      ((laxV6Op (Lval t) u (X (-1) t) (X 0 t) * monodromy6Op (fun k ↦ X k t) (fun k ↦ V k t) u -
        monodromy6Op (fun k ↦ X k t) (fun k ↦ V k t) u *
          laxV6Op (Lval t) u (X (-1) t) (X 0 t)).toContinuousLinearMap) t := by
  let L : Fin J → ℝ → (Vec15 →ₗ[ℝ] Vec15) := fun i s ↦ laxL6Op (X i s) (V i s) u
  let Vop : Fin J → (Vec15 →ₗ[ℝ] Vec15) := fun k ↦ laxV6Op (Lval t) u (X (k - 1) t) (X k t)
  have hL : ∀ i : Fin J, HasDerivAt (fun s ↦ (L i s).toContinuousLinearMap)
      ((Vop (i + 1) * L i t - L i t * Vop i).toContinuousLinearMap) t := by
    intro i
    have hXmX : TauCeti.lorentzForm (X (i - 1) t) (X i t) ≠ 0 := by
      simpa [sub_add_cancel] using hXXp (i - 1)
    simpa only [L, Vop, add_sub_cancel_right] using
      hasDerivAt_laxL6Op (hQ i) (hX2 i) (hXV i) (hXXp i) hXmX hu
  have hfold := hasDerivAt_foldl_lax L Vop hL J le_rfl
  have htakeJ : (List.finRange J).take J = List.finRange J := List.take_of_length_le (by simp)
  have hJ0 : Fin.ofNat J J = 0 := Fin.ext (Nat.mod_self J)
  simpa only [monodromy6Op_def, L, Vop, htakeJ, hJ0, zero_sub] using hfold

/-- Complexified time derivative `∂_t Ω^6 = [𝕍^6_0, Ω^6]` (`main.tex:288-290`). -/
theorem hasDerivAt_monodromy6OpC {J : ℕ} [NeZero J] {X V : Fin J → ℂ → Vec15C}
    {Lval : ℂ → ℂ} {u t : ℂ}
    (hQ : ∀ i : Fin J, HasDerivAt (fun s ↦ (chargeOpC (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOpC (X i t) (X (i + 1) t) -
        currentOpC (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : ∀ i : Fin J, lorentzFormC (X i t) (X i t) = 0)
    (hXV : ∀ i : Fin J, lorentzFormC (X i t) (V i t) = 0)
    (hXXp : ∀ i : Fin J, lorentzFormC (X i t) (X (i + 1) t) ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ (monodromy6OpC (fun k ↦ X k s) (fun k ↦ V k s) u).toContinuousLinearMap)
      ((laxV6OpC (Lval t) u (X (-1) t) (X 0 t) * monodromy6OpC (fun k ↦ X k t) (fun k ↦ V k t) u -
        monodromy6OpC (fun k ↦ X k t) (fun k ↦ V k t) u *
          laxV6OpC (Lval t) u (X (-1) t) (X 0 t)).toContinuousLinearMap) t := by
  let L : Fin J → ℂ → (Vec15C →ₗ[ℂ] Vec15C) := fun i s ↦ laxL6OpC (X i s) (V i s) u
  let Vop : Fin J → (Vec15C →ₗ[ℂ] Vec15C) := fun k ↦ laxV6OpC (Lval t) u (X (k - 1) t) (X k t)
  have hL : ∀ i : Fin J, HasDerivAt (fun s ↦ (L i s).toContinuousLinearMap)
      ((Vop (i + 1) * L i t - L i t * Vop i).toContinuousLinearMap) t := by
    intro i
    have hXmX : lorentzFormC (X (i - 1) t) (X i t) ≠ 0 := by
      simpa [sub_add_cancel] using hXXp (i - 1)
    simpa only [L, Vop, add_sub_cancel_right] using
      hasDerivAt_laxL6OpC (hQ i) (hX2 i) (hXV i) (hXXp i) hXmX hu
  have hfold := hasDerivAt_foldl_lax L Vop hL J le_rfl
  have htakeJ : (List.finRange J).take J = List.finRange J := List.take_of_length_le (by simp)
  have hJ0 : Fin.ofNat J J = 0 := Fin.ext (Nat.mod_self J)
  simpa only [monodromy6OpC_def, L, Vop, htakeJ, hJ0, zero_sub] using hfold

/-- Conservation of the representation `6` transfer matrix: `∂_t 𝕋^6(u) = 0`
(`main.tex:288-290`). -/
theorem hasDerivAt_transfer6_zero {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15}
    {Lval : ℝ → ℝ} {u t : ℝ}
    (hQ : ∀ i : Fin J, HasDerivAt (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOp (X i t) (X (i + 1) t) -
        currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ transfer6 (fun k ↦ X k s) (fun k ↦ V k s) u) 0 t := by
  have hd := traceCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_monodromy6Op hQ hX2 hXV hXXp hu)
  have hd' : HasDerivAt (fun s ↦ transfer6 (fun k ↦ X k s) (fun k ↦ V k s) u) _ t :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]; rw [transfer6_def]; rfl)
  refine hd'.congr_deriv ?_
  change LinearMap.trace ℝ Vec15
    (laxV6Op (Lval t) u (X (-1) t) (X 0 t) * monodromy6Op (fun k ↦ X k t) (fun k ↦ V k t) u -
      monodromy6Op (fun k ↦ X k t) (fun k ↦ V k t) u *
        laxV6Op (Lval t) u (X (-1) t) (X 0 t)) = 0
  rw [map_sub, LinearMap.trace_mul_comm, sub_self]

/-- Complexified conservation `∂_t 𝕋^6(u) = 0` (`main.tex:288-290`). -/
theorem hasDerivAt_transfer6C_zero {J : ℕ} [NeZero J] {X V : Fin J → ℂ → Vec15C}
    {Lval : ℂ → ℂ} {u t : ℂ}
    (hQ : ∀ i : Fin J, HasDerivAt (fun s ↦ (chargeOpC (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOpC (X i t) (X (i + 1) t) -
        currentOpC (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : ∀ i : Fin J, lorentzFormC (X i t) (X i t) = 0)
    (hXV : ∀ i : Fin J, lorentzFormC (X i t) (V i t) = 0)
    (hXXp : ∀ i : Fin J, lorentzFormC (X i t) (X (i + 1) t) ≠ 0) (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ transfer6C (fun k ↦ X k s) (fun k ↦ V k s) u) 0 t := by
  have hd :=
    traceCLMC.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_monodromy6OpC hQ hX2 hXV hXXp hu)
  have hd' : HasDerivAt (fun s ↦ transfer6C (fun k ↦ X k s) (fun k ↦ V k s) u) _ t :=
    hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]; rw [transfer6C_def]; rfl)
  refine hd'.congr_deriv ?_
  change LinearMap.trace ℂ Vec15C
    (laxV6OpC (Lval t) u (X (-1) t) (X 0 t) * monodromy6OpC (fun k ↦ X k t) (fun k ↦ V k t) u -
      monodromy6OpC (fun k ↦ X k t) (fun k ↦ V k t) u *
        laxV6OpC (Lval t) u (X (-1) t) (X 0 t)) = 0
  rw [map_sub, LinearMap.trace_mul_comm, sub_self]

/-- Conservation `∂_t 𝕋^6(u) = 0` on solutions of `\label{eomX}`. -/
theorem hasDerivAt_transfer6_zero_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {Lval : ℝ → ℝ} {u t : ℝ}
    (hX : ∀ i : Fin J, HasDerivAt (X i) (V i t) t)
    (hV : ∀ i : Fin J, HasDerivAt (V i) (A i t) t)
    (hX2 : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (heom : ∀ i : Fin J, A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t))
    (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ transfer6 (fun k ↦ X k s) (fun k ↦ V k s) u) 0 t :=
  hasDerivAt_transfer6_zero (fun i ↦ hasDerivAt_chargeOp_of_eom (hX i) (hV i) (heom i))
    hX2 hXV hXXp hu

/-- Constancy of the transfer matrix `𝕋^6(u)` on any convex time interval (`main.tex:290`). -/
theorem transfer6_const_on_convex {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15}
    {Lval : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) {u t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (hQ : ∀ t ∈ S, ∀ i : Fin J,
      HasDerivAt (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap)
        (((Lval t / 2) • (currentOp (X i t) (X (i + 1) t) -
          currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : ∀ t ∈ S, ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : ∀ t ∈ S, ∀ i : Fin J, TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : ∀ t ∈ S, ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hu : u ≠ 0) :
    transfer6 (fun k ↦ X k t₂) (fun k ↦ V k t₂) u =
      transfer6 (fun k ↦ X k t₁) (fun k ↦ V k t₁) u := by
  have hle := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ transfer6 (fun k ↦ X k s) (fun k ↦ V k s) u) (f' := fun _ ↦ 0) (C := 0)
    (fun t ht ↦ (hasDerivAt_transfer6_zero (hQ t ht) (hX2 t ht) (hXV t ht) (hXXp t ht)
      hu).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- Constancy of `𝕋^6(u)` along any convex time interval solving `\label{eomX}`. -/
theorem transfer6_const_on_convex_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {Lval : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S) {u t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (hX : ∀ t ∈ S, ∀ i : Fin J, HasDerivAt (X i) (V i t) t)
    (hV : ∀ t ∈ S, ∀ i : Fin J, HasDerivAt (V i) (A i t) t)
    (hX2 : ∀ t ∈ S, ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hXV : ∀ t ∈ S, ∀ i : Fin J, TauCeti.lorentzForm (X i t) (V i t) = 0)
    (hXXp : ∀ t ∈ S, ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (heom : ∀ t ∈ S, ∀ i : Fin J, A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t))
    (hu : u ≠ 0) :
    transfer6 (fun k ↦ X k t₂) (fun k ↦ V k t₂) u =
      transfer6 (fun k ↦ X k t₁) (fun k ↦ V k t₁) u :=
  transfer6_const_on_convex hS ht₁ ht₂
    (fun t ht i ↦ hasDerivAt_chargeOp_of_eom (hX t ht i) (hV t ht i) (heom t ht i))
    hX2 hXV hXXp hu

/-- Complexified constancy of `𝕋^6(u)` on any real-convex domain (`main.tex:290`). -/
theorem transfer6C_const_on_convex {J : ℕ} [NeZero J] {X V : Fin J → ℂ → Vec15C}
    {Lval : ℂ → ℂ} {S : Set ℂ} (hS : Convex ℝ S) {u t₁ t₂ : ℂ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (hQ : ∀ t ∈ S, ∀ i : Fin J,
      HasDerivAt (fun s ↦ (chargeOpC (X i s) (V i s)).toContinuousLinearMap)
        (((Lval t / 2) • (currentOpC (X i t) (X (i + 1) t) -
          currentOpC (X (i - 1) t) (X i t))).toContinuousLinearMap) t)
    (hX2 : ∀ t ∈ S, ∀ i : Fin J, lorentzFormC (X i t) (X i t) = 0)
    (hXV : ∀ t ∈ S, ∀ i : Fin J, lorentzFormC (X i t) (V i t) = 0)
    (hXXp : ∀ t ∈ S, ∀ i : Fin J, lorentzFormC (X i t) (X (i + 1) t) ≠ 0)
    (hu : u ≠ 0) :
    transfer6C (fun k ↦ X k t₂) (fun k ↦ V k t₂) u =
      transfer6C (fun k ↦ X k t₁) (fun k ↦ V k t₁) u := by
  have hle := hS.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ transfer6C (fun k ↦ X k s) (fun k ↦ V k s) u) (f' := fun _ ↦ 0) (C := 0)
    (fun t ht ↦ (hasDerivAt_transfer6C_zero (hQ t ht) (hX2 t ht) (hXV t ht) (hXXp t ht)
      hu).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-! ### Evaluation at `u = 0` and sign erratum resolution (`main.tex:295`) -/

@[simp]
lemma laxL6Op_zero (X V : Vec15) :
    laxL6Op X V 0 = (1 / 2 : ℝ) • (chargeOp X V * chargeOp X V) := by
  rw [laxL6Op_def]; simp

@[simp]
lemma laxL6OpC_zero (X V : Vec15C) :
    laxL6OpC X V 0 = (1 / 2 : ℂ) • (chargeOpC X V * chargeOpC X V) := by
  rw [laxL6OpC_def]; simp

private lemma laxL6OpC_zero_rankOne {X V : Vec15C} {Lval : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) (hV2 : lorentzFormC V V = Lval) :
    laxL6OpC X V 0 = (-Lval / 2) • rankOneOpC X X := by
  rw [laxL6OpC_zero, chargeOpC_sq_eq_rankOneOpC hX2 hXV hV2, smul_smul]
  congr 1; ring

private lemma monodromy6OpC_zero_take {J : ℕ} [NeZero J] {X V : Fin J → Vec15C} {Lval : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hV2 : ∀ i, lorentzFormC (V i) (V i) = Lval) :
    ∀ k, 1 ≤ k → k ≤ J →
      ((List.finRange J).take k).foldl (fun acc i ↦ laxL6OpC (X i) (V i) 0 * acc) LinearMap.id =
        ((-Lval / 2) ^ k * ∏ r ∈ Finset.range (k - 1),
          lorentzFormC (X (Fin.ofNat J r)) (X (Fin.ofNat J (r + 1)))) •
            rankOneOpC (X 0) (X (Fin.ofNat J (k - 1))) := by
  intro k hk1 hkJ
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · have h0 : 0 < J := hkJ
      have htake : (List.finRange J).take 1 = [0] := by
        rw [List.take_succ_eq_append_getElem (by simpa using h0), List.take_zero, List.nil_append,
          List.getElem_finRange]
        rfl
      have hid : laxL6OpC (X 0) (V 0) 0 * LinearMap.id = laxL6OpC (X 0) (V 0) 0 :=
        LinearMap.comp_id _
      rw [htake, List.foldl_cons, List.foldl_nil, hid,
        laxL6OpC_zero_rankOne (hX2 0) (hXV 0) (hV2 0)]
      simp
    · have hk1_le : 1 ≤ k + 1 := Nat.succ_pos k
      have hih := ih hk1_le (Nat.le_of_succ_le hkJ)
      have hk_lt : k + 1 < J := hkJ
      have htake : (List.finRange J).take (k + 2) =
          (List.finRange J).take (k + 1) ++ [⟨k + 1, hk_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hk_lt), List.getElem_finRange]
        rfl
      have hmk : (⟨k + 1, hk_lt⟩ : Fin J) = Fin.ofNat J (k + 1) :=
        Fin.ext (Nat.mod_eq_of_lt hk_lt).symm
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hmk, hih,
        laxL6OpC_zero_rankOne (hX2 (Fin.ofNat J (k + 1))) (hXV (Fin.ofNat J (k + 1)))
          (hV2 (Fin.ofNat J (k + 1))),
        smul_mul_smul_comm, rankOneOpC_mul_rankOneOpC, smul_smul, Nat.add_sub_cancel,
        lorentzFormC_comm (X (Fin.ofNat J (k + 1))) (X (Fin.ofNat J k))]
      have hprod : (∏ r ∈ Finset.range (k + 1),
            lorentzFormC (X (Fin.ofNat J r)) (X (Fin.ofNat J (r + 1)))) =
          (∏ r ∈ Finset.range k,
            lorentzFormC (X (Fin.ofNat J r)) (X (Fin.ofNat J (r + 1)))) *
            lorentzFormC (X (Fin.ofNat J k)) (X (Fin.ofNat J (k + 1))) :=
        Finset.prod_range_succ _ k
      simp only [Nat.add_sub_cancel, hprod, pow_succ']
      congr 1; ring

/-- Exact evaluation `𝕋^6(0) = (ℒ/2)^J ∏_i (-X_i · X_{i+1})` in `ℂ^{1,5}`
(`main.tex:295`). -/
theorem transfer6C_zero_eq {J : ℕ} [NeZero J] {X V : Fin J → Vec15C} {Lval : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hV2 : ∀ i, lorentzFormC (V i) (V i) = Lval) :
    transfer6C X V 0 = (Lval / 2) ^ J * ∏ i : Fin J, (-lorentzFormC (X i) (X (i + 1))) := by
  have htakeJ : (List.finRange J).take J = List.finRange J := List.take_of_length_le (by simp)
  have hmon := monodromy6OpC_zero_take hX2 hXV hV2 J (NeZero.pos J) le_rfl
  rw [htakeJ] at hmon
  rw [transfer6C_def, monodromy6OpC_def, hmon, map_smul, trace_rankOneOpC, smul_eq_mul]
  have hJ0 : Fin.ofNat J (J - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel (NeZero.pos J)]
    exact Fin.ext (Nat.mod_self J)
  have hlast : lorentzFormC (X 0) (X (Fin.ofNat J (J - 1))) =
      lorentzFormC (X (Fin.ofNat J (J - 1))) (X (Fin.ofNat J (J - 1 + 1))) := by
    rw [hJ0, lorentzFormC_comm]
  have hprod_range : (∏ r ∈ Finset.range (J - 1),
      lorentzFormC (X (Fin.ofNat J r)) (X (Fin.ofNat J (r + 1)))) *
      lorentzFormC (X 0) (X (Fin.ofNat J (J - 1))) =
      ∏ r ∈ Finset.range J, lorentzFormC (X (Fin.ofNat J r)) (X (Fin.ofNat J (r + 1))) := by
    have hJeq : Finset.range J = Finset.range (J - 1 + 1) := by
      rw [Nat.sub_add_cancel (NeZero.pos J)]
    rw [hlast, hJeq, Finset.prod_range_succ]
  have hprod_fin : (∏ r ∈ Finset.range J,
      lorentzFormC (X (Fin.ofNat J r)) (X (Fin.ofNat J (r + 1)))) =
      ∏ i : Fin J, lorentzFormC (X i) (X (i + 1)) := by
    refine Finset.prod_bij (fun r _ ↦ Fin.ofNat J r) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ (fun r _ ↦ by rw [finOfNat_add_one])
    · intro a ha b hb hab
      have ha' := Nat.mod_eq_of_lt (Finset.mem_range.mp ha)
      have hb' := Nat.mod_eq_of_lt (Finset.mem_range.mp hb)
      have hval := congrArg Fin.val hab
      simpa [ha', hb'] using hval
    · intro i _
      exact ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  rw [mul_assoc, hprod_range, hprod_fin]
  have hneg : (-Lval / 2) ^ J = (Lval / 2) ^ J * (-1 : ℂ) ^ J := by
    have h : -Lval / 2 = (Lval / 2) * (-1 : ℂ) := by ring
    rw [h, mul_pow]
  have hneg_prod : (-1 : ℂ) ^ J * ∏ i : Fin J, lorentzFormC (X i) (X (i + 1)) =
      ∏ i : Fin J, (-lorentzFormC (X i) (X (i + 1))) := by
    have hconst : (-1 : ℂ) ^ J = ∏ _i : Fin J, (-1 : ℂ) := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hneg, mul_assoc, hneg_prod]

/-- Exact evaluation `𝕋^6(0) = (ℒ/2)^J ∏_i (-X_i · X_{i+1})` in `ℝ^{1,5}` (`main.tex:295`). -/
theorem transfer6_zero_eq {J : ℕ} [NeZero J] {X V : Fin J → Vec15} {Lval : ℝ}
    (hX2 : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hXV : ∀ i, TauCeti.lorentzForm (X i) (V i) = 0)
    (hV2 : ∀ i, TauCeti.lorentzForm (V i) (V i) = Lval) :
    transfer6 X V 0 = (Lval / 2) ^ J * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1))) := by
  apply Complex.ofReal_injective
  rw [← transfer6C_realToVec15C, Complex.ofReal_zero]
  have hC := transfer6C_zero_eq (X := realToVec15C ∘ X) (V := realToVec15C ∘ V)
    (Lval := (Lval : ℂ))
    (fun i ↦ by simp only [Function.comp_apply]; rw [lorentzFormC_realToVec15C, hX2 i]; rfl)
    (fun i ↦ by simp only [Function.comp_apply]; rw [lorentzFormC_realToVec15C, hXV i]; rfl)
    (fun i ↦ by simp only [Function.comp_apply]; rw [lorentzFormC_realToVec15C, hV2 i])
  rw [hC]
  simp only [Function.comp_apply, lorentzFormC_realToVec15C]
  push_cast
  rfl

/-- Branched evaluation `𝕋^6(0) = s` whenever `(ℒ/2)^J ∏ (-X_i · X_{i+1}) = s`. -/
theorem transfer6C_zero_of_branch {J : ℕ} [NeZero J] {X V : Fin J → Vec15C} {Lval s : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hV2 : ∀ i, lorentzFormC (V i) (V i) = Lval)
    (hbranch : (Lval / 2) ^ J * ∏ i : Fin J, (-lorentzFormC (X i) (X (i + 1))) = s) :
    transfer6C X V 0 = s := by
  rw [transfer6C_zero_eq hX2 hXV hV2, hbranch]

/-- On the Virasoro potential branch `IsPotentialBranch Lval X`, `𝕋^6(0) = 1`. -/
theorem transfer6C_zero_of_isPotentialBranch {J : ℕ} [NeZero J] {X V : Fin J → Vec15C} {Lval : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hV2 : ∀ i, lorentzFormC (V i) (V i) = Lval)
    (hbranch : IsPotentialBranch Lval X) :
    transfer6C X V 0 = 1 :=
  transfer6C_zero_of_branch hX2 hXV hV2 (by rwa [← isPotentialBranch_def])

/-- On the negative-sign Virasoro branch `V_i^2 = -Lval` with `IsPotentialBranch Lval X`,
`𝕋^6(0) = (-1)^J` (`main.tex:295`). -/
theorem transfer6C_zero_of_negPotentialBranch {J : ℕ} [NeZero J] {X V : Fin J → Vec15C} {Lval : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hV2 : ∀ i, lorentzFormC (V i) (V i) = -Lval)
    (hbranch : IsPotentialBranch Lval X) :
    transfer6C X V 0 = (-1 : ℂ) ^ J := by
  refine transfer6C_zero_of_branch hX2 hXV hV2 ?_
  have hb : (Lval / 2) ^ J * ∏ i : Fin J, (-lorentzFormC (X i) (X (i + 1))) = 1 := by
    rwa [← isPotentialBranch_def]
  have hneg : (-Lval / 2) ^ J = (-1 : ℂ) ^ J * (Lval / 2) ^ J := by
    have h : -Lval / 2 = (-1 : ℂ) * (Lval / 2) := by ring
    rw [h, mul_pow]
  rw [hneg, mul_assoc, hb, mul_one]

/-- On any signed real potential branch `V_i^2 = s * fishchainPotential X`, `𝕋^6(0) = s^J`. -/
theorem transfer6_zero_of_signedFishchainPotential {J : ℕ} [NeZero J] {X V : Fin J → Vec15}
    {s : ℝ} (hX2 : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hXV : ∀ i, TauCeti.lorentzForm (X i) (V i) = 0)
    (hpos : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1)))
    (hV2 : ∀ i, TauCeti.lorentzForm (V i) (V i) = signedFishchainPotential s X) :
    transfer6 X V 0 = s ^ J := by
  rw [transfer6_zero_eq hX2 hXV hV2, signedFishchainPotential_def, fishchainPotential_def]
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hdiv : (s * (2 * ∏ i : Fin J,
      (-TauCeti.lorentzForm (X i) (X (i + 1))) ^ (-(1 : ℝ) / (J : ℝ)))) / 2 =
      s * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
    ring
  rw [hdiv, mul_pow, ← Finset.prod_pow]
  have hpow : (∏ i : Fin J,
      ((-TauCeti.lorentzForm (X i) (X (i + 1))) ^ (-(1 : ℝ) / (J : ℝ))) ^ J) =
      ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1)))⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hpos i)), div_mul_cancel₀ _ hJne,
      Real.rpow_neg_one]
  rw [hpow, mul_assoc, ← Finset.prod_mul_distrib]
  have hunit : (∏ i : Fin J,
      (-TauCeti.lorentzForm (X i) (X (i + 1)))⁻¹ * (-TauCeti.lorentzForm (X i) (X (i + 1)))) =
      1 := by
    refine Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (ne_of_gt (hpos i))
  rw [hunit, mul_one]

/-- On the principal positive Virasoro branch `V_i^2 = fishchainPotential X`
(`\label{Virasoro}`), `𝕋^6(0) = 1` for all `J ≥ 1` (`main.tex:295`). -/
theorem transfer6_zero_eq_one {J : ℕ} [NeZero J] {X V : Fin J → Vec15}
    (hX2 : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hXV : ∀ i, TauCeti.lorentzForm (X i) (V i) = 0)
    (hpos : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1)))
    (hV2 : ∀ i, TauCeti.lorentzForm (V i) (V i) = fishchainPotential X) :
    transfer6 X V 0 = 1 := by
  have h := transfer6_zero_of_signedFishchainPotential hX2 hXV hpos (s := 1) (fun i ↦ by
    rw [signedFishchainPotential_def, one_mul, hV2 i])
  simpa using h

/-- On the negative Virasoro branch `V_i^2 = -fishchainPotential X`, `𝕋^6(0) = (-1)^J`
(`main.tex:295`). -/
theorem transfer6_zero_eq_neg_one_pow {J : ℕ} [NeZero J] {X V : Fin J → Vec15}
    (hX2 : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hXV : ∀ i, TauCeti.lorentzForm (X i) (V i) = 0)
    (hpos : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1)))
    (hV2 : ∀ i, TauCeti.lorentzForm (V i) (V i) = -fishchainPotential X) :
    transfer6 X V 0 = (-1 : ℝ) ^ J :=
  transfer6_zero_of_signedFishchainPotential hX2 hXV hpos (s := -1) (fun i ↦ by
    rw [signedFishchainPotential_def, neg_one_mul, hV2 i])

/-- Sign erratum disproof (`main.tex:295`): explicit `J = 3` lightcone configuration
satisfying `\label{Virasoro}` (`V_i^2 = fishchainPotential X`) with `𝕋^6(0) = 1 ≠ (-1)^3`. -/
theorem transfer6_zero_paper_claim_false :
    ∃ (X V : Fin 3 → Vec15),
      (∀ i, TauCeti.lorentzForm (X i) (X i) = 0) ∧
      (∀ i, TauCeti.lorentzForm (X i) (V i) = 0) ∧
      (∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1))) ∧
      (∀ i, TauCeti.lorentzForm (V i) (V i) = fishchainPotential X) ∧
      transfer6 X V 0 ≠ (-1 : ℝ) ^ 3 := by
  let e0 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 0, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 1, 0, 0, 0]
  let e2 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 1, 0, 0]
  let v0 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 1, 1]
  let X : Fin 3 → Vec15 := ![((1 : ℝ), e0), ((1 : ℝ), e1), ((1 : ℝ), e2)]
  let V : Fin 3 → Vec15 := fun _ ↦ ((0 : ℝ), v0)
  have hX2 : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0 := fun i ↦ by
    fin_cases i <;> rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct] <;>
      simp [X, e0, e1, e2, dotProduct, Fin.sum_univ_five]
  have hXV : ∀ i, TauCeti.lorentzForm (X i) (V i) = 0 := fun i ↦ by
    fin_cases i <;> rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct] <;>
      simp [X, V, e0, e1, e2, v0, dotProduct, Fin.sum_univ_five]
  have hXX : ∀ i, TauCeti.lorentzForm (X i) (X (i + 1)) = -1 := fun i ↦ by
    fin_cases i <;> rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct] <;>
      simp [X, e0, e1, e2, dotProduct, Fin.sum_univ_five]
  have hpos : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1)) := fun i ↦ by
    rw [hXX i]; norm_num
  have hfish : fishchainPotential X = 2 := by
    rw [fishchainPotential_def]
    simp [hXX]
  have hV2 : ∀ i, TauCeti.lorentzForm (V i) (V i) = fishchainPotential X := fun i ↦ by
    rw [hfish, TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [V, v0, dotProduct, Fin.sum_univ_five]
    norm_num
  refine ⟨X, V, hX2, hXV, hpos, hV2, ?_⟩
  rw [transfer6_zero_eq_one hX2 hXV hpos hV2]
  norm_num

end Papers.arxiv_1903_10508

