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
public import Papers.arxiv_1903_10508.DualActionDynamics
public import Papers.arxiv_1903_10508.Integrability6
public import Papers.arxiv_1903_10508.SpinorRep
public import Papers.arxiv_1903_10508.SpinorIntegrability
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Quasi-Momenta and Spectral Asymptotics

Quasi-momenta `p_a(u)` defined by `\det(\Omega^{\bf 4}(u) - u^J e^{i p_a(u)} I₄) = 0`, large-`u`
asymptotics `p_a(u) ≃ (± Δ ± S₁ ± S₂) / (2 ξ u)`, exact `4 × 4` characteristic equation of
`\Omega^{\bf 4}(u)` linking `𝕋^4(u)`, `𝕋^6(u)`, and the complementary monodromy, and origin
`± i J log u` logarithmic singularities derived directly from `quasiMomentumEq`
(`main.tex:282, 297-298`) for Gromov and Sever's holographic fishchain (`arXiv:1903.10508v3`).
The `SO(1,5)` conformal cross-ratio count is proved in
`Papers.arxiv_1903_10508.ConformalCrossRatios`. All results use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1903_10508.quasiMomentumEq`,
  `Papers.arxiv_1903_10508.monodromy4Mat_large_u_expansion`,
  `Papers.arxiv_1903_10508.spinorRepMat_blockDiagChargeMat`,
  `Papers.arxiv_1903_10508.quasiMomentum_large_u_prod_tendsto`,
  `Papers.arxiv_1903_10508.quasiMomentum_large_u_asymptotic`:
  large-`u` asymptotics `(± Δ ± S₁ ± S₂) / (2 ξ u)` (`main.tex:282, 297-298`).
* `Papers.arxiv_1903_10508.invLaxL4Mat`, `Papers.arxiv_1903_10508.invMonodromy4Mat`,
  `Papers.arxiv_1903_10508.monodromy4Mat_char_eq`:
  complementary monodromy and exact `4 × 4` characteristic equation of `Ω^4(u)` (`main.tex:298`).
* `Papers.arxiv_1903_10508.quasiMomentum_origin_dichotomy`,
  `Papers.arxiv_1903_10508.quasiMomentum_origin_dichotomy_of_isPotentialBranch`,
  `Papers.arxiv_1903_10508.quasiMomentum_origin_im_log_bounded`,
  `Papers.arxiv_1903_10508.quasiMomentum_origin_pos_limit_and_singularity`,
  `Papers.arxiv_1903_10508.quasiMomentum_origin_neg_limit_and_singularity`:
  `± i J log u` origin singularities derived directly from `quasiMomentumEq` (`main.tex:298`).

## Source correspondence

* `main.tex:282`: block-diagonal global charge `𝒬^{-1,0} = i 𝒟, 𝒬^{1,2} = 𝒮₁, 𝒬^{3,4} = 𝒮₂`
* `main.tex:297-298`: quasi-momenta `p_a(u)` and asymptotics at `∞` and `0`
-/

public section

namespace Papers.arxiv_1903_10508

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Quasi-momenta `p_a(u)` and large-`u` asymptotics (`main.tex:282, 297-298`) -/

/-- Characteristic equation `\det(\Omega^{\bf 4}(u) - u^J e^{i p} I₄) = 0` defining the four
quasi-momenta `p_a(u)` (`main.tex:297`). -/
def quasiMomentumEq {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) (p : ℂ) : Prop :=
  (monodromy4Mat u X V - (u ^ J * Complex.exp (I * p)) • 1).det = 0

lemma quasiMomentumEq_def {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) (p : ℂ) :
    quasiMomentumEq u X V p =
      ((monodromy4Mat u X V - (u ^ J * Complex.exp (I * p)) • 1).det = 0) := by
  rw [quasiMomentumEq]

private noncomputable def prodOneAddRem (z : ℂ) :
    List (Matrix (Fin 4) (Fin 4) ℂ) → Matrix (Fin 4) (Fin 4) ℂ
  | [] => 0
  | M :: l => prodOneAddRem z l + M * l.sum + z • (M * prodOneAddRem z l)

private lemma continuous_mul_mat4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Continuous (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ M * A) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ (M * A) i j) =
      fun A ↦ ∑ k : Fin 4, M i k * A k j := funext fun _ ↦ Matrix.mul_apply ..
  rw [heq]; fun_prop

private lemma continuous_prodOneAddRem (l : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    Continuous (fun z : ℂ ↦ prodOneAddRem z l) := by
  induction l with
  | nil => simpa [prodOneAddRem] using continuous_const
  | cons M l ih =>
    simp only [prodOneAddRem]
    exact (ih.add continuous_const).add (continuous_id.smul ((continuous_mul_mat4 M).comp ih))

private lemma foldl_one_add_smul_eq (z : ℂ) (l : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    l.foldl (fun acc M ↦ (1 + z • M) * acc) 1 =
      1 + z • l.sum + z ^ 2 • prodOneAddRem z l.reverse := by
  induction l using List.reverseRecOn with
  | nil => simp [prodOneAddRem]
  | append_singleton l M ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.sum_append,
      List.sum_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append,
      prodOneAddRem, List.sum_reverse]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, sq]
    abel

/-- Explicit `O(u⁻²)` remainder matrix polynomial in the large-`u` Laurent expansion of
`u^{-J} Ω^4(u)`. -/
noncomputable def monodromy4Rem {J : ℕ} (z : ℂ) (X V : Fin J → Vec15C) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  prodOneAddRem z ((List.finRange J).map (fun i ↦ spinorBivectorMat (V i) (X i))).reverse

lemma continuous_monodromy4Rem {J : ℕ} (X V : Fin J → Vec15C) :
    Continuous (fun z : ℂ ↦ monodromy4Rem z X V) :=
  continuous_prodOneAddRem _

private lemma foldl_smul_factor {α : Type*} (u : ℂ) (f : α → Matrix (Fin 4) (Fin 4) ℂ)
    (l : List α) (init : Matrix (Fin 4) (Fin 4) ℂ) :
    l.foldl (fun acc a ↦ (u • f a) * acc) init =
      u ^ l.length • l.foldl (fun acc a ↦ f a * acc) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : ∀ (c : ℂ) (m : List α) (x : Matrix (Fin 4) (Fin 4) ℂ),
        m.foldl (fun acc b ↦ f b * acc) (c • x) = c • m.foldl (fun acc b ↦ f b * acc) x := by
      intro c m; induction m with
      | nil => intro x; rfl
      | cons b m ihm => intro x; simp only [List.foldl_cons, mul_smul_comm, ihm]
    rw [ih ((u • f a) * init), smul_mul_assoc, h1, smul_smul, pow_succ]

/-- Exact large-`u` Laurent expansion of the rescaled spinor monodromy:
`u^{-J} Ω^4(u) = I₄ + u⁻¹ 𝒬^{\bf 4} + u⁻² R(u⁻¹)` (`main.tex:298`). -/
theorem monodromy4Mat_large_u_expansion {J : ℕ} {u : ℂ} (hu : u ≠ 0) (X V : Fin J → Vec15C) :
    u⁻¹ ^ J • monodromy4Mat u X V =
      1 + u⁻¹ • spinorTotalChargeMat X V + u⁻¹ ^ 2 • monodromy4Rem u⁻¹ X V := by
  have hfactor : ∀ i : Fin J,
      laxL4Mat u (X i) (V i) = u • (1 + u⁻¹ • spinorBivectorMat (V i) (X i)) := fun i ↦ by
    rw [laxL4Mat_def, smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul]
  rw [monodromy4Mat_def]
  have hfold : (List.finRange J).foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1 =
      u ^ J • (List.finRange J).foldl
        (fun acc i ↦ (1 + u⁻¹ • spinorBivectorMat (V i) (X i)) * acc) 1 := by
    have heq : (List.finRange J).foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1 =
        (List.finRange J).foldl
          (fun acc i ↦ (u • (1 + u⁻¹ • spinorBivectorMat (V i) (X i))) * acc) 1 := by
      congr 1; funext acc i; rw [hfactor i]
    rw [heq, foldl_smul_factor, List.length_finRange]
  rw [hfold, smul_smul, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_smul,
    show (List.finRange J).foldl
      (fun acc i ↦ (1 + u⁻¹ • spinorBivectorMat (V i) (X i)) * acc) 1 =
      ((List.finRange J).map (fun i ↦ spinorBivectorMat (V i) (X i))).foldl
        (fun acc M ↦ (1 + u⁻¹ • M) * acc) 1 by rw [List.foldl_map],
    foldl_one_add_smul_eq, monodromy4Rem,
    show ((List.finRange J).map (fun i ↦ spinorBivectorMat (V i) (X i))).sum =
      spinorTotalChargeMat X V by rw [spinorTotalChargeMat_def, ← Fin.sum_univ_def]]

private lemma eventually_ne_zero_cocompact : ∀ᶠ u : ℂ in cocompact ℂ, u ≠ 0 := by
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  exact ⟨{0}, isCompact_singleton, fun u hu ↦ hu⟩

private lemma tendsto_inv_cocompact_zero : Tendsto (fun u : ℂ ↦ u⁻¹) (cocompact ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℂ) ε⁻¹, isCompact_closedBall 0 ε⁻¹, fun u hu ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
  simp only [Set.mem_ofPred_eq, dist_zero_right, norm_inv]
  exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr hε) hu) hε).mpr hu

/-- Large-`u` limit `u (u^{-J} Ω^4(u) - I₄) → 𝒬^{\bf 4}` as `‖u‖ → ∞` (`main.tex:298`). -/
theorem tendsto_monodromy4Mat_large_u {J : ℕ} (X V : Fin J → Vec15C) :
    Tendsto (fun u : ℂ ↦ u • (u⁻¹ ^ J • monodromy4Mat u X V - 1))
      (cocompact ℂ) (nhds (spinorTotalChargeMat X V)) := by
  have hrem : Tendsto (fun u : ℂ ↦ u⁻¹ • monodromy4Rem u⁻¹ X V) (cocompact ℂ) (nhds 0) := by
    have hcont : Tendsto (fun u : ℂ ↦ monodromy4Rem u⁻¹ X V) (cocompact ℂ)
        (nhds (monodromy4Rem 0 X V)) :=
      (continuous_monodromy4Rem X V).continuousAt.tendsto.comp tendsto_inv_cocompact_zero
    simpa only [zero_smul] using tendsto_inv_cocompact_zero.smul hcont
  have ht : Tendsto (fun u : ℂ ↦ spinorTotalChargeMat X V + u⁻¹ • monodromy4Rem u⁻¹ X V)
      (cocompact ℂ) (nhds (spinorTotalChargeMat X V)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem
  refine ht.congr' ?_
  filter_upwards [eventually_ne_zero_cocompact] with u hu
  rw [monodromy4Mat_large_u_expansion hu X V]
  have h1 : (1 + u⁻¹ • spinorTotalChargeMat X V + u⁻¹ ^ 2 • monodromy4Rem u⁻¹ X V) -
      (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      u⁻¹ • spinorTotalChargeMat X V + u⁻¹ ^ 2 • monodromy4Rem u⁻¹ X V := by abel
  rw [h1, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hu, one_smul,
    show u * u⁻¹ ^ 2 = u⁻¹ by field_simp]

/-! ### Block-diagonal global charge `𝒬` and large-`u` quasi-momentum asymptotics -/

/-- The four chiral eigenvalue combinations `(± 𝒟 ± 𝒮₁ ± 𝒮₂) / 2` (`main.tex:298`). -/
noncomputable def blockDiagChargeEigenval (D S1 S2 : ℂ) : Fin 4 → ℂ :=
  ![(-D - S1 - S2) / 2, (-D + S1 + S2) / 2, (D - S1 + S2) / 2, (D + S1 - S2) / 2]

lemma blockDiagChargeEigenval_def (D S1 S2 : ℂ) :
    blockDiagChargeEigenval D S1 S2 =
      ![(-D - S1 - S2) / 2, (-D + S1 + S2) / 2, (D - S1 + S2) / 2, (D + S1 - S2) / 2] := by
  rw [blockDiagChargeEigenval]

lemma blockDiagChargeMat_eq_bivector_sum (D S1 S2 : ℂ) :
    blockDiagChargeMat D S1 S2 =
      (I * D) • bivectorMatC (stdVec15C 0) (stdVec15C 1) +
        S1 • bivectorMatC (stdVec15C 2) (stdVec15C 3) +
        S2 • bivectorMatC (stdVec15C 4) (stdVec15C 5) := by
  ext M N
  rw [blockDiagChargeMat_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bivectorMatC_apply,
    vec15CEquivFin6_stdVec15C]
  fin_cases M <;> fin_cases N <;> simp

private lemma spinorBivectorMat_std_eq {M N : Fin 6} (hMN : M ≠ N) :
    spinorBivectorMat (stdVec15C M) (stdVec15C N) =
      splitA (vec15CEquivSplit (stdVec15C M)) * splitB (vec15CEquivSplit (stdVec15C N)) := by
  have horth : lorentzFormC (stdVec15C M) (stdVec15C N) = 0 := by
    rw [lorentzFormC_stdVec15C, eta6C_def, Matrix.diagonal_apply_ne _ hMN]
  rw [spinorBivectorMat_eq_of_orth horth, spinorA_def, spinorB_def]

private lemma spinorBivectorMat_std01 :
    spinorBivectorMat (stdVec15C 0) (stdVec15C 1) =
      Matrix.diagonal ![(-1 / 2 : ℂ), -1 / 2, 1 / 2, 1 / 2] := by
  rw [spinorBivectorMat_std_eq (by decide), splitA_def, splitB_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vec15CEquivSplit_fst_apply, vec15CEquivSplit_snd_zero, vec15CEquivSplit_snd_one,
      vec15CEquivSplit_snd_two, stdVec15C_def]

private lemma spinorBivectorMat_std23 :
    spinorBivectorMat (stdVec15C 2) (stdVec15C 3) =
      Matrix.diagonal ![(-I / 2 : ℂ), I / 2, -I / 2, I / 2] := by
  rw [spinorBivectorMat_std_eq (by decide), splitA_def, splitB_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vec15CEquivSplit_fst_apply, vec15CEquivSplit_snd_zero, vec15CEquivSplit_snd_one,
      vec15CEquivSplit_snd_two, stdVec15C_def] <;> ring

private lemma spinorBivectorMat_std45 :
    spinorBivectorMat (stdVec15C 4) (stdVec15C 5) =
      Matrix.diagonal ![(-I / 2 : ℂ), I / 2, I / 2, -I / 2] := by
  rw [spinorBivectorMat_std_eq (by decide), splitA_def, splitB_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vec15CEquivSplit_fst_apply, vec15CEquivSplit_snd_zero, vec15CEquivSplit_snd_one,
      vec15CEquivSplit_snd_two, stdVec15C_def] <;> ring

/-- Exact diagonalization of `spinorRepMat` on the block-diagonal global charge
`𝒬^{-1,0} = i 𝒟, 𝒬^{1,2} = 𝒮₁, 𝒬^{3,4} = 𝒮₂` (`main.tex:282, 298`). -/
theorem spinorRepMat_blockDiagChargeMat (D S1 S2 : ℂ) :
    spinorRepMat (blockDiagChargeMat D S1 S2) =
      Matrix.diagonal (fun a : Fin 4 ↦ I * blockDiagChargeEigenval D S1 S2 a) := by
  rw [blockDiagChargeMat_eq_bivector_sum, spinorRepMat_add, spinorRepMat_add,
    spinorRepMat_smul, spinorRepMat_smul, spinorRepMat_smul,
    spinorRepMat_bivectorMatC, spinorRepMat_bivectorMatC, spinorRepMat_bivectorMatC,
    spinorBivectorMat_std01, spinorBivectorMat_std23, spinorBivectorMat_std45,
    blockDiagChargeEigenval_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma norm_eigenval_le_sum (M : Matrix (Fin 4) (Fin 4) ℂ) {w : ℂ}
    (hw : (M - w • 1).det = 0) :
    ‖w‖ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖M i j‖ := by
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hw with ⟨v, hv0, hMv⟩
  have hMv' : M.mulVec v = w • v :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hMv)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hvi₀ : 0 < ‖v i₀‖ := by
    by_contra hle; push Not at hle
    exact hv0 (funext fun i ↦ norm_eq_zero.mp (le_antisymm
      (le_trans (hi₀ i (Finset.mem_univ i)) hle) (norm_nonneg _)))
  have heq : w * v i₀ = ∑ j : Fin 4, M i₀ j * v j := by
    simpa [Matrix.mulVec, dotProduct] using congrArg (fun f ↦ f i₀) hMv'.symm
  have hbound : ‖w‖ * ‖v i₀‖ ≤ (∑ j : Fin 4, ‖M i₀ j‖) * ‖v i₀‖ := by
    calc ‖w‖ * ‖v i₀‖ = ‖∑ j : Fin 4, M i₀ j * v j‖ := by rw [← norm_mul, heq]
      _ ≤ ∑ j : Fin 4, ‖M i₀ j‖ * ‖v j‖ := by
          simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin 4))
            (fun j ↦ M i₀ j * v j)
      _ ≤ ∑ j : Fin 4, ‖M i₀ j‖ * ‖v i₀‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : Fin 4, ‖M i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul ..).symm
  exact le_trans (le_of_mul_le_mul_right hbound hvi₀)
    (Finset.single_le_sum (f := fun i : Fin 4 ↦ ∑ j : Fin 4, ‖M i j‖)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i₀))

private lemma continuous_det_mat4 : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℂ → ℂ) := by
  have heq : (Matrix.det : Matrix (Fin 4) (Fin 4) ℂ → ℂ) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, M (σ i) i :=
    funext fun M ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]; fun_prop

private lemma tendsto_comp_sub_of_bounded {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [ProperSpace X] [ProperSpace Y] {f : X × Y → ℂ} (hf : Continuous f)
    {a b : ℂ → X} {y : ℂ → Y} {l : Filter ℂ} {x₀ : X} {y₀ : Y} {C : ℝ}
    (ha : Tendsto a l (nhds x₀)) (hb : Tendsto b l (nhds x₀))
    (hy : ∀ᶠ u in l, dist (y u) y₀ ≤ C) :
    Tendsto (fun u ↦ f (a u, y u) - f (b u, y u)) l (nhds 0) := by
  have hbox : IsCompact (Metric.closedBall x₀ 1 ×ˢ Metric.closedBall y₀ C) :=
    (isCompact_closedBall x₀ 1).prod (isCompact_closedBall y₀ C)
  have hunif := Metric.uniformContinuousOn_iff.mp
    (hbox.uniformContinuousOn_of_continuous hf.continuousOn)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := hunif ε hε
  have hδ' : 0 < min (δ / 2) 1 := lt_min (half_pos hδpos) zero_lt_one
  have ha' : ∀ᶠ u in l, dist (a u) x₀ < min (δ / 2) 1 := (Metric.tendsto_nhds.mp ha) _ hδ'
  have hb' : ∀ᶠ u in l, dist (b u) x₀ < min (δ / 2) 1 := (Metric.tendsto_nhds.mp hb) _ hδ'
  filter_upwards [ha', hb', hy] with u hua hub huy
  have ham : a u ∈ Metric.closedBall x₀ 1 :=
    le_of_lt (lt_of_lt_of_le hua (min_le_right _ _))
  have hbm : b u ∈ Metric.closedBall x₀ 1 :=
    le_of_lt (lt_of_lt_of_le hub (min_le_right _ _))
  have hdist : dist (a u, y u) (b u, y u) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    calc dist (a u) (b u) ≤ dist (a u) x₀ + dist x₀ (b u) := dist_triangle _ _ _
      _ = dist (a u) x₀ + dist (b u) x₀ := by rw [dist_comm x₀]
      _ < δ / 2 + δ / 2 := add_lt_add (lt_of_lt_of_le hua (min_le_left _ _))
          (lt_of_lt_of_le hub (min_le_left _ _))
      _ = δ := add_halves δ
  simpa [dist_zero_right, dist_eq_norm] using hδ (a u, y u) ⟨ham, huy⟩ (b u, y u) ⟨hbm, huy⟩ hdist

/-- Unconditional large-`u` characteristic limit for any quasi-momentum branch `p(u) → 0`:
`∏_{a=1}^4 (u p(u) - λ_a) → 0` as `‖u‖ → ∞`, where `λ_a = (± Δ ± S₁ ± S₂) / (2 ξ)`
(`main.tex:282, 297-298`). -/
theorem quasiMomentum_large_u_prod_tendsto {J : ℕ} {X V : Fin J → Vec15C}
    {Δ S1 S2 ξ : ℂ} {p : ℂ → ℂ}
    (hQ : totalChargeMatC X V = blockDiagChargeMat (Δ / ξ) (S1 / ξ) (S2 / ξ))
    (hp_eq : ∀ᶠ u in cocompact ℂ, quasiMomentumEq u X V (p u))
    (hp_zero : Tendsto p (cocompact ℂ) (nhds 0)) :
    Tendsto
      (fun u : ℂ ↦
        ∏ a : Fin 4, (u * p u - blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a))
      (cocompact ℂ) (nhds 0) := by
  let Q := spinorTotalChargeMat X V
  let M : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun u ↦ u • (u⁻¹ ^ J • monodromy4Mat u X V - 1)
  let w : ℂ → ℂ := fun u ↦ u * (Complex.exp (I * p u) - 1)
  have hM : Tendsto M (cocompact ℂ) (nhds Q) := tendsto_monodromy4Mat_large_u X V
  have hdet0 : ∀ᶠ u in cocompact ℂ, (M u - w u • 1).det = 0 := by
    filter_upwards [hp_eq, eventually_ne_zero_cocompact] with u hu_eq hu0
    rw [quasiMomentumEq_def] at hu_eq
    have hmat : M u - w u • 1 = (u * u⁻¹ ^ J) •
        (monodromy4Mat u X V - (u ^ J * Complex.exp (I * p u)) • 1) := by
      have hpow : u * u⁻¹ ^ J * (u ^ J * Complex.exp (I * p u)) = u * Complex.exp (I * p u) := by
        have h1 : u⁻¹ ^ J * u ^ J = 1 := by rw [← mul_pow, inv_mul_cancel₀ hu0, one_pow]
        calc u * u⁻¹ ^ J * (u ^ J * Complex.exp (I * p u))
            = u * (u⁻¹ ^ J * u ^ J) * Complex.exp (I * p u) := by ring
          _ = u * Complex.exp (I * p u) := by rw [h1, mul_one]
      simp only [M, w, smul_sub, smul_smul, hpow, mul_sub, sub_smul, mul_one]
      abel
    rw [hmat, Matrix.det_smul, hu_eq, mul_zero]
  have hw_bdd : ∃ C : ℝ, ∀ᶠ u in cocompact ℂ, ‖w u‖ ≤ C := by
    let C0 : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, ‖Q i j‖ + 1
    refine ⟨C0, ?_⟩
    have hsum : Tendsto (fun u ↦ ∑ i : Fin 4, ∑ j : Fin 4, ‖M u i j‖)
        (cocompact ℂ) (nhds (∑ i : Fin 4, ∑ j : Fin 4, ‖Q i j‖)) := by
      have hcont : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦
          ∑ i : Fin 4, ∑ j : Fin 4, ‖A i j‖) := by fun_prop
      exact hcont.continuousAt.tendsto.comp hM
    filter_upwards [hdet0, hsum.eventually (Iio_mem_nhds (lt_add_one _))] with u hu0 hult
    exact le_trans (norm_eigenval_le_sum (M u) hu0) (le_of_lt hult)
  rcases hw_bdd with ⟨C, hC⟩
  have hQdet : Tendsto (fun u ↦ (Q - w u • 1).det) (cocompact ℂ) (nhds 0) := by
    have hcont : Continuous (fun p : Matrix (Fin 4) (Fin 4) ℂ × ℂ ↦ (p.1 - p.2 • 1).det) :=
      continuous_det_mat4.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
    have hdiff := tendsto_comp_sub_of_bounded hcont hM tendsto_const_nhds
      (y := w) (y₀ := 0) (C := C) (by simpa [dist_zero_right] using hC)
    have hneg : Tendsto (fun u ↦ -((M u - w u • 1).det - (Q - w u • 1).det))
        (cocompact ℂ) (nhds 0) := by simpa using hdiff.neg
    exact hneg.congr' (hdet0.mono fun u hu0 ↦ by simp [hu0])
  have hratio : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (Complex.hasDerivAt_exp 0)
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hIp : Tendsto (fun u : ℂ ↦ I * p u) (cocompact ℂ) (nhds 0) := by
    simpa using tendsto_const_nhds.mul hp_zero
  have hdiff_w : Tendsto (fun u : ℂ ↦ w u - I * (u * p u)) (cocompact ℂ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * (max C 0 + 1)))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith [le_max_right C 0]))
    have hrat_ev := eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hratio) δ hδpos)
    filter_upwards [hIp.eventually hrat_ev, hC] with u hu_rat huw
    rw [dist_zero_right]
    by_cases hp0 : p u = 0
    · simp [w, hp0, hε]
    · have hIp0 : I * p u ≠ 0 := mul_ne_zero I_ne_zero hp0
      have hr : ‖(Complex.exp (I * p u) - 1) / (I * p u) - 1‖ < δ := by
        simpa [dist_eq_norm] using hu_rat hIp0
      have hge : 1 / 2 ≤ ‖(Complex.exp (I * p u) - 1) / (I * p u)‖ := by
        have htri := norm_sub_norm_le 1 ((Complex.exp (I * p u) - 1) / (I * p u))
        have hsym : ‖1 - (Complex.exp (I * p u) - 1) / (I * p u)‖ < δ := by rwa [norm_sub_rev]
        have hle12 : δ ≤ 1 / 2 := min_le_left _ _
        simp only [norm_one] at htri; linarith
      have hw_fac : w u = (I * (u * p u)) * ((Complex.exp (I * p u) - 1) / (I * p u)) := by
        simp only [w]; field_simp [hIp0]
      have hIup_le : ‖I * (u * p u)‖ ≤ 2 * max C 0 := by
        have h1 : ‖I * (u * p u)‖ * (1 / 2) ≤ ‖w u‖ := by
          rw [hw_fac, norm_mul (I * (u * p u))]
          exact mul_le_mul_of_nonneg_left hge (norm_nonneg _)
        linarith [le_max_left C 0]
      have hsub_fac : w u - I * (u * p u) =
          (I * (u * p u)) * ((Complex.exp (I * p u) - 1) / (I * p u) - 1) := by
        rw [hw_fac]; ring
      rw [hsub_fac, norm_mul]
      have hpos : 0 < ε / (2 * (max C 0 + 1)) := div_pos hε (by linarith [le_max_right C 0])
      have hne : (2 : ℝ) * (max C 0 + 1) ≠ 0 := by linarith [le_max_right C 0]
      calc ‖I * (u * p u)‖ * ‖(Complex.exp (I * p u) - 1) / (I * p u) - 1‖
          ≤ (2 * max C 0) * δ :=
            mul_le_mul hIup_le (le_of_lt hr) (norm_nonneg _) (by linarith [le_max_right C 0])
        _ ≤ (2 * max C 0) * (ε / (2 * (max C 0 + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [le_max_right C 0])
        _ < (2 * (max C 0 + 1)) * (ε / (2 * (max C 0 + 1))) := by nlinarith
        _ = ε := by field_simp [hne]
  have hQ_prod : Tendsto (fun u : ℂ ↦ (Q - (I * (u * p u)) • 1).det) (cocompact ℂ) (nhds 0) := by
    have hcont : Continuous (fun p : ℂ × ℂ ↦ (Q - (p.2 - p.1) • 1).det) :=
      continuous_det_mat4.comp
        (continuous_const.sub ((continuous_snd.sub continuous_fst).smul continuous_const))
    have hdiff := tendsto_comp_sub_of_bounded hcont hdiff_w tendsto_const_nhds
      (y := w) (y₀ := 0) (C := C) (by simpa [dist_zero_right] using hC)
    simpa [sub_sub_cancel, sub_zero] using hdiff.add hQdet
  have hQdiag : Q = Matrix.diagonal
      (fun a : Fin 4 ↦ I * blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a) := by
    rw [show Q = spinorRepMat (totalChargeMatC X V) from spinorTotalChargeMat_eq_spinorRepMat X V,
      hQ, spinorRepMat_blockDiagChargeMat]
  refine hQ_prod.congr fun u ↦ ?_
  rw [hQdiag]
  have hdiag : Matrix.diagonal
      (fun a : Fin 4 ↦ I * blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a) -
        (I * (u * p u)) • 1 =
      Matrix.diagonal (fun a : Fin 4 ↦
        (-I) * (u * p u - blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a)) := by
    ext i j; by_cases h : i = j <;> simp [h]; ring
  rw [hdiag, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, show (-I : ℂ) ^ 4 = 1 by calc (-I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [I_sq]; norm_num, one_mul]

/-- Large-`u` quasi-momentum asymptotic: if `p(u)` solves `quasiMomentumEq` near `∞` and
`u * p u → L`, then `L = (± Δ ± S₁ ± S₂) / (2 ξ)` (`main.tex:298`). -/
theorem quasiMomentum_large_u_asymptotic {J : ℕ} {X V : Fin J → Vec15C}
    {Δ S1 S2 ξ L : ℂ} {p : ℂ → ℂ}
    (hQ : totalChargeMatC X V = blockDiagChargeMat (Δ / ξ) (S1 / ξ) (S2 / ξ))
    (hp_eq : ∀ᶠ u in cocompact ℂ, quasiMomentumEq u X V (p u))
    (hL : Tendsto (fun u : ℂ ↦ u * p u) (cocompact ℂ) (nhds L)) :
    ∃ a : Fin 4, L = blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a := by
  have hp_zero : Tendsto p (cocompact ℂ) (nhds 0) := by
    have h1 : Tendsto (fun u : ℂ ↦ u⁻¹ * (u * p u)) (cocompact ℂ) (nhds 0) := by
      simpa using tendsto_inv_cocompact_zero.mul hL
    exact h1.congr' (eventually_ne_zero_cocompact.mono fun u hu ↦ by field_simp [hu])
  have hprod0 := quasiMomentum_large_u_prod_tendsto hQ hp_eq hp_zero
  have hprodL : Tendsto
      (fun u : ℂ ↦ ∏ a : Fin 4, (u * p u - blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a))
      (cocompact ℂ)
      (nhds (∏ a : Fin 4, (L - blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a))) := by
    have hcont : Continuous
        (fun z : ℂ ↦ ∏ a : Fin 4, (z - blockDiagChargeEigenval (Δ / ξ) (S1 / ξ) (S2 / ξ) a)) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp hL
  obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp (tendsto_nhds_unique hprodL hprod0)
  exact ⟨a, sub_eq_zero.mp ha⟩

/-! ### Sum of quasi-momenta, exact `4 × 4` characteristic equation, and origin `± i J log u` -/

/-- From `det Ω^4(u) = u^{4J}`, the four quasi-momenta satisfy `∏_{a=1}^4 e^{i p_a(u)} = 1`. -/
theorem quasiMomentum_prod_exp_eq_one {J : ℕ} {u : ℂ} (hu : u ≠ 0) {X V : Fin J → Vec15C}
    {p : Fin 4 → ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hchar : ∀ μ : ℂ, (monodromy4Mat u X V - μ • 1).det =
      ∏ a : Fin 4, (u ^ J * Complex.exp (I * p a) - μ)) :
    ∏ a : Fin 4, Complex.exp (I * p a) = 1 := by
  have h0 := hchar 0
  simp only [zero_smul, sub_zero] at h0
  rw [det_monodromy4Mat u hX2 hXV, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, mul_comm J 4] at h0
  exact mul_left_cancel₀ (pow_ne_zero _ hu) (by simpa [mul_one] using h0.symm)

/-- Equivalently, the sum of the four quasi-momenta vanishes modulo `2π`:
`∑_{a=1}^4 p_a(u) ∈ 2π ℤ` (`main.tex:298`). -/
theorem quasiMomentum_sum_mem_two_pi_int {J : ℕ} {u : ℂ} (hu : u ≠ 0) {X V : Fin J → Vec15C}
    {p : Fin 4 → ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hchar : ∀ μ : ℂ, (monodromy4Mat u X V - μ • 1).det =
      ∏ a : Fin 4, (u ^ J * Complex.exp (I * p a) - μ)) :
    ∃ k : ℤ, ∑ a : Fin 4, p a = 2 * Real.pi * k := by
  have hprod := quasiMomentum_prod_exp_eq_one hu hX2 hXV hchar
  rw [← Complex.exp_sum, ← Finset.mul_sum, Complex.exp_eq_one_iff] at hprod
  rcases hprod with ⟨k, hk⟩
  exact ⟨k, mul_left_cancel₀ I_ne_zero (by rw [hk]; ring)⟩

/-- Complementary spinor Lax matrix `u I₄ - q_k^{\bf 4}`, satisfying
`invLaxL4Mat u X V * laxL4Mat u X V = u² I₄` on the lightcone (`main.tex:295, 298`). -/
noncomputable def invLaxL4Mat (u : ℂ) (X V : Vec15C) : Matrix (Fin 4) (Fin 4) ℂ :=
  u • (1 : Matrix (Fin 4) (Fin 4) ℂ) - spinorBivectorMat V X

lemma invLaxL4Mat_def (u : ℂ) (X V : Vec15C) :
    invLaxL4Mat u X V = u • (1 : Matrix (Fin 4) (Fin 4) ℂ) - spinorBivectorMat V X := by
  rw [invLaxL4Mat]

/-- Reversed complementary spinor monodromy `∏_{k=1}^J (u I₄ - q_k^{\bf 4})` (`main.tex:298`). -/
noncomputable def invMonodromy4Mat {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (List.finRange J).foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1

lemma invMonodromy4Mat_def {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) :
    invMonodromy4Mat u X V =
      (List.finRange J).foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1 := by
  rw [invMonodromy4Mat]

theorem invLaxL4Mat_mul_laxL4Mat (u : ℂ) {X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) :
    invLaxL4Mat u X V * laxL4Mat u X V = u ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hsq : spinorBivectorMat V X * spinorBivectorMat V X = 0 := by
    simpa [sq] using spinorBivectorMat_sq_eq_zero hX2 hXV
  rw [invLaxL4Mat_def, laxL4Mat_def, sub_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, smul_smul, one_mul, one_mul, mul_one, hsq, sq]
  abel

theorem laxL4Mat_mul_invLaxL4Mat (u : ℂ) {X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) :
    laxL4Mat u X V * invLaxL4Mat u X V = u ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hsq : spinorBivectorMat V X * spinorBivectorMat V X = 0 := by
    simpa [sq] using spinorBivectorMat_sq_eq_zero hX2 hXV
  rw [invLaxL4Mat_def, laxL4Mat_def, add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, smul_smul, one_mul, one_mul, mul_one, hsq, sq]
  abel

/-- Complementary monodromy identity `invMonodromy4Mat u X V * monodromy4Mat u X V = u^{2J} I₄`
on the lightcone (`main.tex:298`). -/
theorem invMonodromy4Mat_mul_monodromy4Mat {J : ℕ} (u : ℂ) {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    invMonodromy4Mat u X V * monodromy4Mat u X V =
      u ^ (2 * J) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [invMonodromy4Mat_def, monodromy4Mat_def]
  have hfold : ∀ l : List (Fin J),
      l.foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1 *
        l.foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1 =
      u ^ (2 * l.length) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, List.length_singleton]
      calc (l.foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1 * invLaxL4Mat u (X a) (V a)) *
            (laxL4Mat u (X a) (V a) * l.foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1)
          = l.foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1 *
              (invLaxL4Mat u (X a) (V a) * laxL4Mat u (X a) (V a)) *
              l.foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1 := by
            simp only [Matrix.mul_assoc]
        _ = u ^ 2 • (l.foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1 *
              l.foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1) := by
            rw [invLaxL4Mat_mul_laxL4Mat u (hX2 a) (hXV a), mul_smul_comm, mul_one, smul_mul_assoc]
        _ = u ^ (2 * (l.length + 1)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
            rw [ih, smul_smul, show u ^ 2 * u ^ (2 * l.length) = u ^ (2 * (l.length + 1)) by
              rw [mul_add, pow_add, mul_comm, mul_one]]
  simpa only [List.length_finRange] using hfold (List.finRange J)

/-- Exact adjugate identity `adjugate (monodromy4Mat u X V) = u^{2J} invMonodromy4Mat u X V`
for `u ≠ 0` on the lightcone. -/
theorem adjugate_monodromy4Mat {J : ℕ} {u : ℂ} (hu : u ≠ 0) {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    (monodromy4Mat u X V).adjugate = u ^ (2 * J) • invMonodromy4Mat u X V := by
  have h1 : invMonodromy4Mat u X V * (monodromy4Mat u X V * (monodromy4Mat u X V).adjugate) =
      u ^ (4 * J) • invMonodromy4Mat u X V := by
    rw [Matrix.mul_adjugate, det_monodromy4Mat u hX2 hXV, mul_smul_comm, mul_one]
  have h2 : invMonodromy4Mat u X V * (monodromy4Mat u X V * (monodromy4Mat u X V).adjugate) =
      u ^ (2 * J) • (monodromy4Mat u X V).adjugate := by
    rw [← Matrix.mul_assoc, invMonodromy4Mat_mul_monodromy4Mat u hX2 hXV, smul_mul_assoc, one_mul]
  have h3 : u ^ (2 * J) • (monodromy4Mat u X V).adjugate =
      u ^ (2 * J) • (u ^ (2 * J) • invMonodromy4Mat u X V) := by
    rw [← h2, h1, smul_smul, ← pow_add, show 2 * J + 2 * J = 4 * J by omega]
  exact smul_right_injective _ (pow_ne_zero (2 * J) hu) h3

private abbrev strictUpperFin4 : Type := { p : Fin 4 × Fin 4 // p.1 < p.2 }

private lemma wedgeToSkewMat_injective : Function.Injective wedgeToSkewMat := by
  intro w₁ w₂ h
  apply vec15CEquivWedge.symm.injective
  apply spinorA_injective
  rw [← wedgeToSkewMat_vec15CEquivWedge, ← wedgeToSkewMat_vec15CEquivWedge,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]

private lemma wedgeToSkewMat_transpose (w : ⋀[ℂ]^2 (Fin 4 → ℂ)) :
    (wedgeToSkewMat w)ᵀ = -wedgeToSkewMat w := by
  have heq : wedgeToSkewMat w = spinorA (vec15CEquivWedge.symm w) := by
    rw [← wedgeToSkewMat_vec15CEquivWedge, LinearEquiv.apply_symm_apply]
  rw [heq, spinorA_transpose]

private noncomputable def wedgeEquivStrictUpper :
    ⋀[ℂ]^2 (Fin 4 → ℂ) ≃ₗ[ℂ] (strictUpperFin4 → ℂ) where
  toFun w p := wedgeToSkewMat w p.1.1 p.1.2
  map_add' w₁ w₂ := by ext p; simp [map_add]
  map_smul' c w := by ext p; simp [map_smul]
  invFun f := ∑ p : strictUpperFin4,
    f p • exteriorPower.ιMulti ℂ 2 ![Pi.single p.1.1 (1 : ℂ), Pi.single p.1.2 (1 : ℂ)]
  left_inv w := by
    apply wedgeToSkewMat_injective
    ext i j
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, wedgeToSkewMat_ιMulti,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Finset.sum_eq_single (⟨(i, j), hij⟩ : strictUpperFin4)]
      · simp [ne_of_lt hij]
      · intro p _ hp
        have hne : p.1 ≠ (i, j) := fun h ↦ hp (Subtype.ext h)
        by_cases h1 : i = p.1.1 ∧ j = p.1.2
        · exact absurd (Prod.ext h1.1.symm h1.2.symm) hne
        · by_cases h2 : j = p.1.1 ∧ i = p.1.2
          · exact absurd (lt_trans hij (h2.1 ▸ h2.2 ▸ p.2)) (lt_irrefl _)
          · rcases not_and_or.mp h1 with h1a | h1b <;>
              rcases not_and_or.mp h2 with h2a | h2b <;> simp [*]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hdiag : wedgeToSkewMat w i i = 0 := by
        have htr := congrArg (fun M ↦ M i i) (wedgeToSkewMat_transpose w)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at htr
        have h2 : (2 : ℂ) * wedgeToSkewMat w i i = 0 := by linear_combination htr
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hdiag]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases h1 : i = p.1.1
      · simp [h1]
      · simp [h1]
    · have hswap : wedgeToSkewMat w i j = -wedgeToSkewMat w j i := by
        simpa [Matrix.transpose_apply] using congrArg (fun M ↦ M j i) (wedgeToSkewMat_transpose w)
      rw [hswap, Finset.sum_eq_single (⟨(j, i), hji⟩ : strictUpperFin4)]
      · simp [ne_of_gt hji]
      · intro p _ hp
        have hne : p.1 ≠ (j, i) := fun h ↦ hp (Subtype.ext h)
        by_cases h1 : i = p.1.1 ∧ j = p.1.2
        · exact absurd (lt_trans hji (h1.1 ▸ h1.2 ▸ p.2)) (lt_irrefl _)
        · by_cases h2 : j = p.1.1 ∧ i = p.1.2
          · exact absurd (Prod.ext h2.1.symm h2.2.symm) hne
          · rcases not_and_or.mp h1 with h1a | h1b <;>
              rcases not_and_or.mp h2 with h2a | h2b <;> simp [*]
      · intro h; exact absurd (Finset.mem_univ _) h
  right_inv f := by
    ext q
    dsimp only
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, wedgeToSkewMat_ιMulti,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply]
    rw [Finset.sum_eq_single q]
    · simp [ne_of_lt q.2]
    · intro p _ hp
      have hne : p.1 ≠ q.1 := fun h ↦ hp (Subtype.ext h)
      by_cases h1 : q.1.1 = p.1.1 ∧ q.1.2 = p.1.2
      · exact absurd (Prod.ext h1.1.symm h1.2.symm) hne
      · by_cases h2 : q.1.2 = p.1.1 ∧ q.1.1 = p.1.2
        · exact absurd (lt_trans q.2 (h2.1 ▸ h2.2 ▸ p.2)) (lt_irrefl _)
        · rcases not_and_or.mp h1 with h1a | h1b <;>
            rcases not_and_or.mp h2 with h2a | h2b <;> simp [*]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma trace_exteriorPower_map_fin4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.trace ℂ (⋀[ℂ]^2 (Fin 4 → ℂ)) (exteriorPower.map 2 M.mulVecLin) =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
      (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2) := by
  have hconj := LinearMap.trace_conj' (exteriorPower.map 2 M.mulVecLin) wedgeEquivStrictUpper
  rw [← hconj, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ strictUpperFin4), Matrix.trace]
  have hdiag : ∀ p : strictUpperFin4,
      (LinearMap.toMatrix (Pi.basisFun ℂ strictUpperFin4) (Pi.basisFun ℂ strictUpperFin4)
        (wedgeEquivStrictUpper.conj (exteriorPower.map 2 M.mulVecLin))) p p =
        M p.1.1 p.1.1 * M p.1.2 p.1.2 - M p.1.1 p.1.2 * M p.1.2 p.1.1 := fun p ↦ by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change wedgeToSkewMat (exteriorPower.map 2 M.mulVecLin
      (wedgeEquivStrictUpper.symm (Pi.single p (1 : ℂ)))) p.1.1 p.1.2 = _
    have hsymm : wedgeEquivStrictUpper.symm (Pi.single p (1 : ℂ)) =
        exteriorPower.ιMulti ℂ 2 ![Pi.single p.1.1 (1 : ℂ), Pi.single p.1.2 (1 : ℂ)] := by
      change ∑ q : strictUpperFin4, (Pi.single p (1 : ℂ) : strictUpperFin4 → ℂ) q •
        exteriorPower.ιMulti ℂ 2 ![(Pi.single q.1.1 (1 : ℂ) : Fin 4 → ℂ),
          (Pi.single q.1.2 (1 : ℂ) : Fin 4 → ℂ)] = _
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsymm, wedgeToSkewMat_exteriorPower_map]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, wedgeToSkewMat_ιMulti,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply]
    have h1 : ∀ a : Fin 4,
        ∑ b : Fin 4, M p.1.1 b * ((if b = p.1.1 then (1 : ℂ) else 0) *
          (if a = p.1.2 then 1 else 0) - (if b = p.1.2 then 1 else 0) *
          (if a = p.1.1 then 1 else 0)) =
        M p.1.1 p.1.1 * (if a = p.1.2 then 1 else 0) -
          M p.1.1 p.1.2 * (if a = p.1.1 then 1 else 0) := fun a ↦ by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp_rw [h1]
    simp [sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hsum : ∑ p : strictUpperFin4,
      (LinearMap.toMatrix (Pi.basisFun ℂ strictUpperFin4) (Pi.basisFun ℂ strictUpperFin4)
        (wedgeEquivStrictUpper.conj (exteriorPower.map 2 M.mulVecLin))) p p =
      ∑ p : strictUpperFin4, (M p.1.1 p.1.1 * M p.1.2 p.1.2 - M p.1.1 p.1.2 * M p.1.2 p.1.1) :=
    Finset.sum_congr rfl fun p _ ↦ hdiag p
  simp only [Matrix.diag_apply]
  rw [hsum]
  have huniv : (Finset.univ : Finset strictUpperFin4) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Exact `4 × 4` characteristic-polynomial expansion in terms of `tr M`, `tr(⋀² M)`,
`tr(adj M)`, and `det M`. -/
theorem det_sub_smul_one_fin4 (M : Matrix (Fin 4) (Fin 4) ℂ) (μ : ℂ) :
    (M - μ • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      μ ^ 4 - M.trace * μ ^ 3 +
        LinearMap.trace ℂ (⋀[ℂ]^2 (Fin 4 → ℂ)) (exteriorPower.map 2 M.mulVecLin) * μ ^ 2 -
        M.adjugate.trace * μ + M.det := by
  rw [trace_exteriorPower_map_fin4, Matrix.det_fin_four, Matrix.det_fin_four]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.adjugate_apply,
    Matrix.det_fin_four, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.updateRow_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte]
  ring

/-- Exact `4 × 4` characteristic equation of the spinor monodromy `Ω^4(u)` on the lightcone:
`det(Ω^4(u) - μ I₄) = μ⁴ - 𝕋^4(u) μ³ + 𝕋^6(u) μ² - u^{2J} tr(invMonodromy4Mat u X V) μ + u^{4J}`
(`main.tex:297-298`). -/
theorem monodromy4Mat_char_eq {J : ℕ} {u : ℂ} (hu : u ≠ 0) (μ : ℂ) {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    (monodromy4Mat u X V - μ • 1).det =
      μ ^ 4 - transfer4 u X V * μ ^ 3 + transfer6C X V u * μ ^ 2 -
        (u ^ (2 * J) * (invMonodromy4Mat u X V).trace) * μ + u ^ (4 * J) := by
  rw [det_sub_smul_one_fin4, transfer4_def,
    transfer6C_eq_trace_exteriorPower_monodromy4Mat u hX2 hXV,
    adjugate_monodromy4Mat hu hX2 hXV, Matrix.trace_smul, smul_eq_mul,
    det_monodromy4Mat u hX2 hXV]

private lemma continuous_laxL4Mat (X V : Vec15C) :
    Continuous (fun u : ℂ ↦ laxL4Mat u X V) := by
  have heq : (fun u : ℂ ↦ laxL4Mat u X V) =
      fun u ↦ u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + spinorBivectorMat V X :=
    funext fun u ↦ laxL4Mat_def u X V
  rw [heq]; fun_prop

private lemma continuous_invLaxL4Mat (X V : Vec15C) :
    Continuous (fun u : ℂ ↦ invLaxL4Mat u X V) := by
  have heq : (fun u : ℂ ↦ invLaxL4Mat u X V) =
      fun u ↦ u • (1 : Matrix (Fin 4) (Fin 4) ℂ) - spinorBivectorMat V X :=
    funext fun u ↦ invLaxL4Mat_def u X V
  rw [heq]; fun_prop

private lemma continuous_mat4_mul {f g : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun u ↦ f u * g u) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun u ↦ (f u * g u) i j) = fun u ↦ ∑ k : Fin 4, f u i k * g u k j :=
    funext fun _ ↦ Matrix.mul_apply ..
  rw [heq]
  have hfij : ∀ k, Continuous (fun u ↦ f u i k) := fun k ↦
    (continuous_apply k).comp ((continuous_apply i).comp hf)
  have hgij : ∀ k, Continuous (fun u ↦ g u k j) := fun k ↦
    (continuous_apply j).comp ((continuous_apply k).comp hg)
  fun_prop

private lemma continuous_monodromy4Mat {J : ℕ} (X V : Fin J → Vec15C) :
    Continuous (fun u : ℂ ↦ monodromy4Mat u X V) := by
  have heq : (fun u : ℂ ↦ monodromy4Mat u X V) =
      fun u ↦ (List.finRange J).foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1 :=
    funext fun u ↦ monodromy4Mat_def u X V
  rw [heq]
  have hfold : ∀ l : List (Fin J),
      Continuous (fun u : ℂ ↦ l.foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simpa using continuous_const
    | append_singleton l a ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact continuous_mat4_mul (continuous_laxL4Mat (X a) (V a)) ih
  exact hfold (List.finRange J)

private lemma continuous_invMonodromy4Mat {J : ℕ} (X V : Fin J → Vec15C) :
    Continuous (fun u : ℂ ↦ invMonodromy4Mat u X V) := by
  have heq : (fun u : ℂ ↦ invMonodromy4Mat u X V) =
      fun u ↦ (List.finRange J).foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1 :=
    funext fun u ↦ invMonodromy4Mat_def u X V
  rw [heq]
  have hfold : ∀ l : List (Fin J),
      Continuous (fun u : ℂ ↦ l.foldl (fun acc i ↦ acc * invLaxL4Mat u (X i) (V i)) 1) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simpa using continuous_const
    | append_singleton l a ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact continuous_mat4_mul ih (continuous_invLaxL4Mat (X a) (V a))
  exact hfold (List.finRange J)

private lemma continuous_transfer4 {J : ℕ} (X V : Fin J → Vec15C) :
    Continuous (fun u : ℂ ↦ transfer4 u X V) := by
  have heq : (fun u : ℂ ↦ transfer4 u X V) = fun u ↦ ∑ i : Fin 4, monodromy4Mat u X V i i :=
    funext fun u ↦ by rw [transfer4_def, Matrix.trace]; rfl
  rw [heq]
  have hM := continuous_monodromy4Mat X V
  have hdiag : ∀ i : Fin 4, Continuous (fun u : ℂ ↦ monodromy4Mat u X V i i) := fun i ↦
    (continuous_apply i).comp ((continuous_apply i).comp hM)
  fun_prop

private lemma continuous_trace_invMonodromy4Mat {J : ℕ} (X V : Fin J → Vec15C) :
    Continuous (fun u : ℂ ↦ (invMonodromy4Mat u X V).trace) := by
  have heq : (fun u : ℂ ↦ (invMonodromy4Mat u X V).trace) =
      fun u ↦ ∑ i : Fin 4, invMonodromy4Mat u X V i i :=
    funext fun u ↦ by rw [Matrix.trace]; rfl
  rw [heq]
  have hM := continuous_invMonodromy4Mat X V
  have hdiag : ∀ i : Fin 4, Continuous (fun u : ℂ ↦ invMonodromy4Mat u X V i i) := fun i ↦
    (continuous_apply i).comp ((continuous_apply i).comp hM)
  fun_prop

private lemma continuous_transfer6C_of_lightcone {J : ℕ} {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    Continuous (fun u : ℂ ↦ transfer6C X V u) := by
  have heq : (fun u : ℂ ↦ transfer6C X V u) = fun u ↦
      let M := monodromy4Mat u X V
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
      (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2) :=
    funext fun u ↦ by
      rw [transfer6C_eq_trace_exteriorPower_monodromy4Mat u hX2 hXV, trace_exteriorPower_map_fin4]
  rw [heq]
  have hM := continuous_monodromy4Mat X V
  have hij : ∀ i j : Fin 4, Continuous (fun u : ℂ ↦ monodromy4Mat u X V i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  fun_prop

private lemma quadratic_norm_bounds {a b r z : ℂ} {A B₀ B₁ : ℝ}
    (hA : 0 ≤ A) (hB₀ : 0 < B₀) (hB₁ : 0 ≤ B₁)
    (ha : ‖a‖ ≤ A) (hb_lo : B₀ ≤ ‖b‖) (hb_hi : ‖b‖ ≤ B₁) (hr : ‖r‖ ≤ B₀ / 2)
    (heq : z ^ 2 - a * z + b = r) :
    B₀ / (2 * (A + (A + B₁ + B₀ / 2 + 1))) ≤ ‖z‖ ∧
      ‖z‖ ≤ A + B₁ + B₀ / 2 + 1 := by
  have hMpos : 0 < A + B₁ + B₀ / 2 + 1 := by linarith
  have hupper : ‖z‖ ≤ A + B₁ + B₀ / 2 + 1 := by
    have hz2 : ‖z‖ ^ 2 ≤ A * ‖z‖ + B₁ + B₀ / 2 := by
      have h1 : z ^ 2 = a * z - b + r := by linear_combination heq
      calc ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
        _ = ‖a * z - b + r‖ := by rw [h1]
        _ ≤ ‖a * z - b‖ + ‖r‖ := norm_add_le _ _
        _ ≤ ‖a * z‖ + ‖b‖ + ‖r‖ := by linarith [norm_sub_le (a * z) b]
        _ = ‖a‖ * ‖z‖ + ‖b‖ + ‖r‖ := by rw [norm_mul]
        _ ≤ A * ‖z‖ + B₁ + B₀ / 2 := by nlinarith [norm_nonneg z]
    by_cases h1 : ‖z‖ ≤ 1
    · linarith
    · push Not at h1
      nlinarith
  have hlower : B₀ / (2 * (A + (A + B₁ + B₀ / 2 + 1))) ≤ ‖z‖ := by
    have h1 : b = a * z - z ^ 2 + r := by linear_combination heq
    have hb_est : B₀ ≤ A * ‖z‖ + ‖z‖ ^ 2 + B₀ / 2 := by
      calc B₀ ≤ ‖b‖ := hb_lo
        _ = ‖a * z - z ^ 2 + r‖ := by rw [h1]
        _ ≤ ‖a * z - z ^ 2‖ + ‖r‖ := norm_add_le _ _
        _ ≤ ‖a * z‖ + ‖z ^ 2‖ + ‖r‖ := by linarith [norm_sub_le (a * z) (z ^ 2)]
        _ = ‖a‖ * ‖z‖ + ‖z‖ ^ 2 + ‖r‖ := by rw [norm_mul, norm_pow]
        _ ≤ A * ‖z‖ + ‖z‖ ^ 2 + B₀ / 2 := by nlinarith [norm_nonneg z]
    have hprod : B₀ / 2 ≤ ‖z‖ * (A + (A + B₁ + B₀ / 2 + 1)) := by nlinarith [norm_nonneg z]
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨hlower, hupper⟩

private lemma exp_sub_iJlog_eq {J : ℕ} {u : ℝ} (hu : 0 < u) (p : ℂ) :
    Complex.exp (I * (p - I * (J : ℂ) * Complex.log (u : ℂ))) =
      (u : ℂ) ^ J * Complex.exp (I * p) := by
  have hexp : I * (p - I * (J : ℂ) * Complex.log (u : ℂ)) =
      I * p + (J : ℂ) * Complex.log (u : ℂ) := by
    have hI2 : I * I = -1 := I_mul_I; linear_combination -(J : ℂ) * Complex.log (u : ℂ) * hI2
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_log (Complex.ofReal_ne_zero.mpr (ne_of_gt hu)), mul_comm]

private lemma exp_add_iJlog_eq {J : ℕ} {u : ℝ} (hu : 0 < u) (p : ℂ) :
    Complex.exp (I * (p + I * (J : ℂ) * Complex.log (u : ℂ))) =
      Complex.exp (I * p) / (u : ℂ) ^ J := by
  have hexp : I * (p + I * (J : ℂ) * Complex.log (u : ℂ)) =
      I * p - (J : ℂ) * Complex.log (u : ℂ) := by
    have hI2 : I * I = -1 := I_mul_I; linear_combination (J : ℂ) * Complex.log (u : ℂ) * hI2
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul,
    Complex.exp_log (Complex.ofReal_ne_zero.mpr (ne_of_gt hu))]

private lemma quad_from_char_pos {J : ℕ} {u μ t₁ t₂ t₃ : ℂ} (hμ : μ ≠ 0)
    (hchar : μ ^ 4 - t₁ * μ ^ 3 + t₂ * μ ^ 2 - (u ^ (2 * J) * t₃) * μ + u ^ (4 * J) = 0) :
    μ ^ 2 - t₁ * μ + t₂ = (u ^ (2 * J) / μ) * t₃ - (u ^ (2 * J) / μ) ^ 2 := by
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  field_simp [hμ, hμ2]
  have h4 : u ^ (4 * J) = (u ^ (2 * J)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  linear_combination hchar - h4

private lemma quad_from_char_neg {J : ℕ} {u μ t₁ t₂ t₃ : ℂ} (hu : u ≠ 0) (hμ : μ ≠ 0)
    (hchar : μ ^ 4 - t₁ * μ ^ 3 + t₂ * μ ^ 2 - (u ^ (2 * J) * t₃) * μ + u ^ (4 * J) = 0) :
    let ν := u ^ (2 * J) / μ
    ν ^ 2 - t₃ * ν + t₂ = (u ^ (2 * J) / ν) * t₁ - (u ^ (2 * J) / ν) ^ 2 := by
  intro ν
  have hu2J : u ^ (2 * J) ≠ 0 := pow_ne_zero (2 * J) hu
  have hν_inv : u ^ (2 * J) / ν = μ := by simp only [ν]; field_simp [hu2J, hμ]
  rw [hν_inv]
  simp only [ν]
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  field_simp [hμ, hμ2]
  have h4 : u ^ (4 * J) = (u ^ (2 * J)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  linear_combination hchar - h4

private lemma tendsto_ofReal_zero_right :
    Tendsto (fun u : ℝ ↦ (u : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℂ)) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_pow_zero_right (k : ℕ) [NeZero k] :
    Tendsto (fun u : ℝ ↦ u ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) := by
  have h0 : (0 : ℝ) ^ k = 0 := zero_pow (NeZero.ne k)
  simpa only [h0] using
    ((continuous_pow k).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Uniform origin `± i J log u` dichotomy derived directly from `quasiMomentumEq`: on any
lightcone configuration with `𝕋^6(0) ≠ 0`, there exist uniform `0 < δ ≤ M` such that every
quasi-momentum solution `p(u)` of `quasiMomentumEq u X V (p u)` near `u = 0⁺` satisfies either
`δ ≤ ‖exp(i (p(u) - i J log u))‖ ≤ M` (`+i J log u` branch) or
`δ ≤ ‖exp(i (p(u) + i J log u))‖ ≤ M` (`-i J log u` branch) (`main.tex:298`). -/
theorem quasiMomentum_origin_dichotomy {J : ℕ} [NeZero J] {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hT6 : transfer6C X V 0 ≠ 0) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ∀ p : ℝ → ℂ, (∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u)) →
        ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (δ ≤ ‖Complex.exp (I * (p u - I * (J : ℂ) * Complex.log (u : ℂ)))‖ ∧
            ‖Complex.exp (I * (p u - I * (J : ℂ) * Complex.log (u : ℂ)))‖ ≤ M) ∨
          (δ ≤ ‖Complex.exp (I * (p u + I * (J : ℂ) * Complex.log (u : ℂ)))‖ ∧
            ‖Complex.exp (I * (p u + I * (J : ℂ) * Complex.log (u : ℂ)))‖ ≤ M) := by
  let A : ℝ := max ‖transfer4 0 X V‖ ‖(invMonodromy4Mat 0 X V).trace‖ + 1
  let B₀ : ℝ := ‖transfer6C X V 0‖ / 2
  let B₁ : ℝ := ‖transfer6C X V 0‖ * 2
  have hApos : 0 ≤ A := by positivity
  have hB₀pos : 0 < B₀ := half_pos (norm_pos_iff.mpr hT6)
  have hB₁pos : 0 ≤ B₁ := by positivity
  let M₁ : ℝ := A + B₁ + B₀ / 2 + 1
  let δ₁ : ℝ := B₀ / (2 * (A + M₁))
  have hM₁pos : 0 < M₁ := by dsimp only [M₁]; linarith
  have hδ₁pos : 0 < δ₁ := div_pos hB₀pos (by linarith)
  refine ⟨min δ₁ M₁⁻¹, max M₁ δ₁⁻¹, lt_min hδ₁pos (inv_pos.mpr hM₁pos),
    lt_of_lt_of_le hM₁pos (le_max_left _ _), fun p hp_eq ↦ ?_⟩
  have hofR := tendsto_ofReal_zero_right
  have ht1 : Tendsto (fun u : ℝ ↦ ‖transfer4 (u : ℂ) X V‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖transfer4 0 X V‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((continuous_transfer4 X V).continuousAt.tendsto.comp hofR)
  have ht3 : Tendsto (fun u : ℝ ↦ ‖(invMonodromy4Mat (u : ℂ) X V).trace‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖(invMonodromy4Mat 0 X V).trace‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((continuous_trace_invMonodromy4Mat X V).continuousAt.tendsto.comp hofR)
  have ht2 : Tendsto (fun u : ℝ ↦ ‖transfer6C X V (u : ℂ)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖transfer6C X V 0‖) :=
    continuous_norm.continuousAt.tendsto.comp
      ((continuous_transfer6C_of_lightcone hX2 hXV).continuousAt.tendsto.comp hofR)
  have huJ := tendsto_pow_zero_right J
  have hrem_lim : Tendsto (fun u : ℝ ↦ u ^ J * A + (u ^ J) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (huJ.mul tendsto_const_nhds).add (huJ.pow 2)
  have ht1_lt : ‖transfer4 0 X V‖ < A := by
    dsimp only [A]
    linarith [le_max_left ‖transfer4 0 X V‖ ‖(invMonodromy4Mat 0 X V).trace‖]
  have ht3_lt : ‖(invMonodromy4Mat 0 X V).trace‖ < A := by
    dsimp only [A]
    linarith [le_max_right ‖transfer4 0 X V‖ ‖(invMonodromy4Mat 0 X V).trace‖]
  have ht2_gt : B₀ < ‖transfer6C X V 0‖ := by dsimp only [B₀]; linarith [norm_pos_iff.mpr hT6]
  have ht2_lt : ‖transfer6C X V 0‖ < B₁ := by dsimp only [B₁]; linarith [norm_pos_iff.mpr hT6]
  have ev_t1 : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖transfer4 (u : ℂ) X V‖ ≤ A :=
    (ht1.eventually (Iio_mem_nhds ht1_lt)).mono fun _ h ↦ le_of_lt h
  have ev_t3 : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖(invMonodromy4Mat (u : ℂ) X V).trace‖ ≤ A :=
    (ht3.eventually (Iio_mem_nhds ht3_lt)).mono fun _ h ↦ le_of_lt h
  have ev_t2_lo : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), B₀ ≤ ‖transfer6C X V (u : ℂ)‖ :=
    (ht2.eventually (Ioi_mem_nhds ht2_gt)).mono fun _ h ↦ le_of_lt h
  have ev_t2_hi : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖transfer6C X V (u : ℂ)‖ ≤ B₁ :=
    (ht2.eventually (Iio_mem_nhds ht2_lt)).mono fun _ h ↦ le_of_lt h
  have ev_rem : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), u ^ J * A + (u ^ J) ^ 2 ≤ B₀ / 2 :=
    (hrem_lim.eventually (Iio_mem_nhds (half_pos hB₀pos))).mono fun _ h ↦ le_of_lt h
  filter_upwards [self_mem_nhdsWithin, hp_eq, ev_t1, ev_t3, ev_t2_lo, ev_t2_hi, ev_rem] with
    u (hu : 0 < u) hu_eq ht1u ht3u ht2lo ht2hi hremu
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
  let μ : ℂ := (u : ℂ) ^ J * Complex.exp (I * p u)
  have hμ0 : μ ≠ 0 := mul_ne_zero (pow_ne_zero J huC) (Complex.exp_ne_zero _)
  have hchar : μ ^ 4 - transfer4 (u : ℂ) X V * μ ^ 3 + transfer6C X V (u : ℂ) * μ ^ 2 -
      ((u : ℂ) ^ (2 * J) * (invMonodromy4Mat (u : ℂ) X V).trace) * μ + (u : ℂ) ^ (4 * J) = 0 := by
    rw [← monodromy4Mat_char_eq huC μ hX2 hXV]
    rwa [quasiMomentumEq_def] at hu_eq
  have huJ_norm : ‖(u : ℂ) ^ J‖ = u ^ J := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu)]
  have hu2J_eq : (u : ℂ) ^ (2 * J) = (u : ℂ) ^ J * (u : ℂ) ^ J := by rw [two_mul, pow_add]
  by_cases hbr : 1 ≤ ‖Complex.exp (I * p u)‖
  · left
    have hq := quad_from_char_pos hμ0 hchar
    have hratio : ‖(u : ℂ) ^ (2 * J) / μ‖ ≤ u ^ J := by
      have hsimp : (u : ℂ) ^ (2 * J) / μ = (u : ℂ) ^ J / Complex.exp (I * p u) := by
        simp only [μ, hu2J_eq]; field_simp [pow_ne_zero J huC, Complex.exp_ne_zero _]
      rw [hsimp, norm_div, huJ_norm]
      exact div_le_self (pow_nonneg (le_of_lt hu) J) hbr
    have hr_le : ‖((u : ℂ) ^ (2 * J) / μ) * (invMonodromy4Mat (u : ℂ) X V).trace -
        ((u : ℂ) ^ (2 * J) / μ) ^ 2‖ ≤ B₀ / 2 := by
      calc _ ≤ ‖((u : ℂ) ^ (2 * J) / μ) * (invMonodromy4Mat (u : ℂ) X V).trace‖ +
              ‖((u : ℂ) ^ (2 * J) / μ) ^ 2‖ := norm_sub_le _ _
        _ = ‖(u : ℂ) ^ (2 * J) / μ‖ * ‖(invMonodromy4Mat (u : ℂ) X V).trace‖ +
              ‖(u : ℂ) ^ (2 * J) / μ‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ u ^ J * A + (u ^ J) ^ 2 := by
            nlinarith [norm_nonneg ((u : ℂ) ^ (2 * J) / μ),
              norm_nonneg (invMonodromy4Mat (u : ℂ) X V).trace, pow_nonneg (le_of_lt hu) J]
        _ ≤ B₀ / 2 := hremu
    have ⟨hlo, hhi⟩ := quadratic_norm_bounds hApos hB₀pos hB₁pos ht1u ht2lo ht2hi hr_le hq
    rw [exp_sub_iJlog_eq hu]
    exact ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_left _ _)⟩
  · right
    push Not at hbr
    let ν : ℂ := (u : ℂ) ^ (2 * J) / μ
    have hq := quad_from_char_neg huC hμ0 hchar
    have hν_eq : ν = (u : ℂ) ^ J / Complex.exp (I * p u) := by
      simp only [ν, μ, hu2J_eq]; field_simp [pow_ne_zero J huC, Complex.exp_ne_zero _]
    have hinv_eq : (u : ℂ) ^ (2 * J) / ν = μ := by
      simp only [ν]; field_simp [pow_ne_zero (2 * J) huC, hμ0]
    have hratio : ‖(u : ℂ) ^ (2 * J) / ν‖ ≤ u ^ J := by
      rw [hinv_eq]
      simp only [μ, norm_mul, huJ_norm]
      nlinarith [pow_nonneg (le_of_lt hu) J]
    have hr_le : ‖((u : ℂ) ^ (2 * J) / ν) * transfer4 (u : ℂ) X V -
        ((u : ℂ) ^ (2 * J) / ν) ^ 2‖ ≤ B₀ / 2 := by
      calc _ ≤ ‖((u : ℂ) ^ (2 * J) / ν) * transfer4 (u : ℂ) X V‖ +
              ‖((u : ℂ) ^ (2 * J) / ν) ^ 2‖ := norm_sub_le _ _
        _ = ‖(u : ℂ) ^ (2 * J) / ν‖ * ‖transfer4 (u : ℂ) X V‖ +
              ‖(u : ℂ) ^ (2 * J) / ν‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ u ^ J * A + (u ^ J) ^ 2 := by
            nlinarith [norm_nonneg ((u : ℂ) ^ (2 * J) / ν),
              norm_nonneg (transfer4 (u : ℂ) X V), pow_nonneg (le_of_lt hu) J]
        _ ≤ B₀ / 2 := hremu
    have ⟨hlo, hhi⟩ := quadratic_norm_bounds hApos hB₀pos hB₁pos ht3u ht2lo ht2hi hr_le hq
    have hexp_eq : Complex.exp (I * (p u + I * (J : ℂ) * Complex.log (u : ℂ))) = ν⁻¹ := by
      rw [exp_add_iJlog_eq hu, hν_eq, inv_div]
    rw [hexp_eq, norm_inv]
    have hνpos : 0 < ‖ν‖ := lt_of_lt_of_le hδ₁pos hlo
    exact ⟨le_trans (min_le_right _ _) ((inv_le_inv₀ hM₁pos hνpos).mpr hhi),
      le_trans ((inv_le_inv₀ hνpos hδ₁pos).mpr hlo) (le_max_right _ _)⟩

/-- Virasoro (`IsPotentialBranch`) specialization of the origin `± i J log u` dichotomy:
since `𝕋^6(0) = 1 ≠ 0` on any `IsPotentialBranch`, no extra nonvanishing assumption on
`transfer6C X V 0` is needed (`main.tex:295, 298`). -/
theorem quasiMomentum_origin_dichotomy_of_isPotentialBranch {J : ℕ} [NeZero J]
    {X V : Fin J → Vec15C} {Lval : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hV2 : ∀ i, lorentzFormC (V i) (V i) = Lval)
    (hbranch : IsPotentialBranch Lval X) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ∀ p : ℝ → ℂ, (∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u)) →
        ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (δ ≤ ‖Complex.exp (I * (p u - I * (J : ℂ) * Complex.log (u : ℂ)))‖ ∧
            ‖Complex.exp (I * (p u - I * (J : ℂ) * Complex.log (u : ℂ)))‖ ≤ M) ∨
          (δ ≤ ‖Complex.exp (I * (p u + I * (J : ℂ) * Complex.log (u : ℂ)))‖ ∧
            ‖Complex.exp (I * (p u + I * (J : ℂ) * Complex.log (u : ℂ)))‖ ≤ M) := by
  have hT6 : transfer6C X V 0 ≠ 0 := by
    rw [transfer6C_zero_of_isPotentialBranch hX2 hXV hV2 hbranch]; exact one_ne_zero
  exact quasiMomentum_origin_dichotomy hX2 hXV hT6

/-- Logarithmic-imaginary-part form of the origin dichotomy: every quasi-momentum solution near
`u = 0⁺` satisfies `|Im(p(u)) - J log u| ≤ C` or `|Im(p(u)) + J log u| ≤ C` (`main.tex:298`). -/
theorem quasiMomentum_origin_im_log_bounded {J : ℕ} [NeZero J] {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hT6 : transfer6C X V 0 ≠ 0) :
    ∃ C : ℝ, ∀ p : ℝ → ℂ,
      (∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u)) →
        ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
          |(p u).im - (J : ℝ) * Real.log u| ≤ C ∨
          |(p u).im + (J : ℝ) * Real.log u| ≤ C := by
  obtain ⟨δ, M, hδ, hM, hdich⟩ := quasiMomentum_origin_dichotomy hX2 hXV hT6
  refine ⟨max |Real.log δ| |Real.log M|, fun p hp_eq ↦ ?_⟩
  filter_upwards [self_mem_nhdsWithin, hdich p hp_eq] with u (hu : 0 < u) h
  have hnorm_pos : ‖Complex.exp (I * (p u - I * (J : ℂ) * Complex.log (u : ℂ)))‖ =
      Real.exp (-((p u).im - (J : ℝ) * Real.log u)) := by
    rw [exp_sub_iJlog_eq hu, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp, mul_re, I_re, I_im, zero_mul, one_mul,
      zero_sub, neg_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hu, div_eq_mul_inv,
      Real.exp_neg, mul_comm]
  have hnorm_neg : ‖Complex.exp (I * (p u + I * (J : ℂ) * Complex.log (u : ℂ)))‖ =
      Real.exp (-((p u).im + (J : ℝ) * Real.log u)) := by
    rw [exp_add_iJlog_eq hu, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp, mul_re, I_re, I_im, zero_mul, one_mul,
      zero_sub, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hu, div_eq_mul_inv]
  rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · left
    rw [hnorm_pos] at hlo hhi
    have h1 := Real.log_le_log hδ hlo
    have h2 := Real.log_le_log (Real.exp_pos _) hhi
    rw [Real.log_exp] at h1 h2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log δ), le_abs_self (Real.log δ),
      neg_abs_le (Real.log M), le_abs_self (Real.log M),
      le_max_left |Real.log δ| |Real.log M|, le_max_right |Real.log δ| |Real.log M|]
  · right
    rw [hnorm_neg] at hlo hhi
    have h1 := Real.log_le_log hδ hlo
    have h2 := Real.log_le_log (Real.exp_pos _) hhi
    rw [Real.log_exp] at h1 h2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log δ), le_abs_self (Real.log δ),
      neg_abs_le (Real.log M), le_abs_self (Real.log M),
      le_max_left |Real.log δ| |Real.log M|, le_max_right |Real.log δ| |Real.log M|]

/-- Positive origin `+i J log u` singularity tied directly to `quasiMomentumEq`: if `p(u)` solves
`quasiMomentumEq u X V (p u)` on the `‖e^{i p(u)}‖ ≥ 1` branch with `u^J e^{i p(u)} → c` as
`u → 0⁺` (and `𝕋^6(0) ≠ 0`), then `c` satisfies `c² - 𝕋^4(0) c + 𝕋^6(0) = 0`, `c ≠ 0`, and
`Im(p(u)) - J log u → -log ‖c‖` (`main.tex:298`). -/
theorem quasiMomentum_origin_pos_limit_and_singularity {J : ℕ} [NeZero J]
    {X V : Fin J → Vec15C} {p : ℝ → ℂ} {c : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hT6 : transfer6C X V 0 ≠ 0)
    (hp_eq : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u))
    (hbranch : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 ≤ ‖Complex.exp (I * p u)‖)
    (hc : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ J * Complex.exp (I * p u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) :
    (c ^ 2 - transfer4 0 X V * c + transfer6C X V 0 = 0) ∧
    c ≠ 0 ∧
    Tendsto (fun u : ℝ ↦ (p u).im - (J : ℝ) * Real.log u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log ‖c‖)) := by
  have hofR := tendsto_ofReal_zero_right
  have ht1 : Tendsto (fun u : ℝ ↦ transfer4 (u : ℂ) X V)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transfer4 0 X V)) :=
    (continuous_transfer4 X V).continuousAt.tendsto.comp hofR
  have ht2 : Tendsto (fun u : ℝ ↦ transfer6C X V (u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transfer6C X V 0)) :=
    (continuous_transfer6C_of_lightcone hX2 hXV).continuousAt.tendsto.comp hofR
  have ht3 : Tendsto (fun u : ℝ ↦ (invMonodromy4Mat (u : ℂ) X V).trace)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (invMonodromy4Mat 0 X V).trace) :=
    (continuous_trace_invMonodromy4Mat X V).continuousAt.tendsto.comp hofR
  let μ : ℝ → ℂ := fun u ↦ (u : ℂ) ^ J * Complex.exp (I * p u)
  have hlhs : Tendsto (fun u : ℝ ↦ μ u ^ 2 - transfer4 (u : ℂ) X V * μ u + transfer6C X V (u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (c ^ 2 - transfer4 0 X V * c + transfer6C X V 0)) :=
    ((hc.pow 2).sub (ht1.mul hc)).add ht2
  have huJ := tendsto_pow_zero_right J
  have hzero : Tendsto (fun u : ℝ ↦ μ u ^ 2 - transfer4 (u : ℂ) X V * μ u + transfer6C X V (u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_lim : Tendsto (fun u : ℝ ↦ u ^ J * ‖(invMonodromy4Mat (u : ℂ) X V).trace‖ +
        (u ^ J) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (huJ.mul (continuous_norm.continuousAt.tendsto.comp ht3)).add (huJ.pow 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim
    filter_upwards [self_mem_nhdsWithin, hp_eq, hbranch] with u (hu : 0 < u) hu_eq hbr
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    have hμ0 : μ u ≠ 0 := mul_ne_zero (pow_ne_zero J huC) (Complex.exp_ne_zero _)
    have hchar : μ u ^ 4 - transfer4 (u : ℂ) X V * μ u ^ 3 + transfer6C X V (u : ℂ) * μ u ^ 2 -
        ((u : ℂ) ^ (2 * J) * (invMonodromy4Mat (u : ℂ) X V).trace) * μ u +
        (u : ℂ) ^ (4 * J) = 0 := by
      rw [← monodromy4Mat_char_eq huC (μ u) hX2 hXV]
      rwa [quasiMomentumEq_def] at hu_eq
    rw [quad_from_char_pos hμ0 hchar]
    have hu2J_eq : (u : ℂ) ^ (2 * J) = (u : ℂ) ^ J * (u : ℂ) ^ J := by rw [two_mul, pow_add]
    have hratio : ‖(u : ℂ) ^ (2 * J) / μ u‖ ≤ u ^ J := by
      have hsimp : (u : ℂ) ^ (2 * J) / μ u = (u : ℂ) ^ J / Complex.exp (I * p u) := by
        simp only [μ, hu2J_eq]; field_simp [pow_ne_zero J huC, Complex.exp_ne_zero _]
      rw [hsimp, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu)]
      exact div_le_self (pow_nonneg (le_of_lt hu) J) hbr
    calc _ ≤ ‖((u : ℂ) ^ (2 * J) / μ u) * (invMonodromy4Mat (u : ℂ) X V).trace‖ +
            ‖((u : ℂ) ^ (2 * J) / μ u) ^ 2‖ := norm_sub_le _ _
      _ = ‖(u : ℂ) ^ (2 * J) / μ u‖ * ‖(invMonodromy4Mat (u : ℂ) X V).trace‖ +
            ‖(u : ℂ) ^ (2 * J) / μ u‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ u ^ J * ‖(invMonodromy4Mat (u : ℂ) X V).trace‖ + (u ^ J) ^ 2 := by
          nlinarith [norm_nonneg ((u : ℂ) ^ (2 * J) / μ u),
            norm_nonneg (invMonodromy4Mat (u : ℂ) X V).trace, pow_nonneg (le_of_lt hu) J]
  have hquad : c ^ 2 - transfer4 0 X V * c + transfer6C X V 0 = 0 :=
    tendsto_nhds_unique hlhs hzero
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hquad
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
      zero_add] at hquad
    exact hT6 hquad
  refine ⟨hquad, hc0, ?_⟩
  have hlog : Tendsto (fun u : ℝ ↦ -Real.log ‖μ u‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log ‖c‖)) :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hc0)).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hc)).neg
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [μ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu),
    Complex.norm_exp, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
    Real.log_mul (pow_ne_zero J (ne_of_gt hu)) (ne_of_gt (Real.exp_pos _)),
    Real.log_pow, Real.log_exp]; ring

/-- Complex principal-branch `+i J log u` origin singularity tied to `quasiMomentumEq`
(`main.tex:298`). -/
theorem quasiMomentum_origin_pos_log_singularity {J : ℕ} [NeZero J]
    {X V : Fin J → Vec15C} {p : ℝ → ℂ} {c : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hT6 : transfer6C X V 0 ≠ 0)
    (hp_eq : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u))
    (hbranch : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 ≤ ‖Complex.exp (I * p u)‖)
    (hc_slit : c ∈ Complex.slitPlane)
    (hp_branch : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
      p u - I * (J : ℂ) * Complex.log (u : ℂ) =
        -I * Complex.log ((u : ℂ) ^ J * Complex.exp (I * p u)))
    (hc : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ J * Complex.exp (I * p u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) :
    (c ^ 2 - transfer4 0 X V * c + transfer6C X V 0 = 0) ∧
    Tendsto (fun u : ℝ ↦ p u - I * (J : ℂ) * Complex.log (u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-I * Complex.log c)) :=
  ⟨(quasiMomentum_origin_pos_limit_and_singularity hX2 hXV hT6 hp_eq hbranch hc).1,
    (tendsto_const_nhds.mul ((continuousAt_clog hc_slit).tendsto.comp hc)).congr'
      (hp_branch.mono fun _ h ↦ h.symm)⟩

/-- Negative origin `-i J log u` singularity tied directly to `quasiMomentumEq`: if `p(u)` solves
`quasiMomentumEq u X V (p u)` with `e^{i p(u)} / u^J → c` as `u → 0⁺`, then `c` satisfies the
dual limit quadratic `𝕋^6(0) c² - tr(invMonodromy4Mat 0 X V) c + 1 = 0`, `c ≠ 0` automatically,
and `Im(p(u)) + J log u → -log ‖c‖` (`main.tex:298`). -/
theorem quasiMomentum_origin_neg_limit_and_singularity {J : ℕ} [NeZero J]
    {X V : Fin J → Vec15C} {p : ℝ → ℂ} {c : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hp_eq : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u))
    (hc : Tendsto (fun u : ℝ ↦ Complex.exp (I * p u) / (u : ℂ) ^ J)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) :
    (transfer6C X V 0 * c ^ 2 - (invMonodromy4Mat 0 X V).trace * c + 1 = 0) ∧
    c ≠ 0 ∧
    Tendsto (fun u : ℝ ↦ (p u).im + (J : ℝ) * Real.log u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log ‖c‖)) := by
  have hofR := tendsto_ofReal_zero_right
  have ht1 : Tendsto (fun u : ℝ ↦ transfer4 (u : ℂ) X V)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transfer4 0 X V)) :=
    (continuous_transfer4 X V).continuousAt.tendsto.comp hofR
  have ht2 : Tendsto (fun u : ℝ ↦ transfer6C X V (u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (transfer6C X V 0)) :=
    (continuous_transfer6C_of_lightcone hX2 hXV).continuousAt.tendsto.comp hofR
  have ht3 : Tendsto (fun u : ℝ ↦ (invMonodromy4Mat (u : ℂ) X V).trace)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (invMonodromy4Mat 0 X V).trace) :=
    (continuous_trace_invMonodromy4Mat X V).continuousAt.tendsto.comp hofR
  have hu2J : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (2 * J)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℂ) ^ (2 * J) = 0 := zero_pow (mul_ne_zero two_ne_zero (NeZero.ne J))
    simpa only [Function.comp_def, h0] using
      ((continuous_pow (2 * J)).continuousAt (x := (0 : ℂ))).tendsto.comp hofR
  have hu4J : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (4 * J)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℂ) ^ (4 * J) = 0 := zero_pow (mul_ne_zero (by norm_num) (NeZero.ne J))
    simpa only [Function.comp_def, h0] using
      ((continuous_pow (4 * J)).continuousAt (x := (0 : ℂ))).tendsto.comp hofR
  let w : ℝ → ℂ := fun u ↦ Complex.exp (I * p u) / (u : ℂ) ^ J
  have hlhs : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (4 * J) * w u ^ 4 -
        transfer4 (u : ℂ) X V * (u : ℂ) ^ (2 * J) * w u ^ 3 +
        transfer6C X V (u : ℂ) * w u ^ 2 - (invMonodromy4Mat (u : ℂ) X V).trace * w u + 1)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (transfer6C X V 0 * c ^ 2 - (invMonodromy4Mat 0 X V).trace * c + 1)) := by
    have h := ((((hu4J.mul (hc.pow 4)).sub ((ht1.mul hu2J).mul (hc.pow 3))).add
      (ht2.mul (hc.pow 2))).sub (ht3.mul hc)).add (tendsto_const_nhds (x := (1 : ℂ)))
    simpa using h
  have hev0 : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (u : ℂ) ^ (4 * J) * w u ^ 4 - transfer4 (u : ℂ) X V * (u : ℂ) ^ (2 * J) * w u ^ 3 +
        transfer6C X V (u : ℂ) * w u ^ 2 - (invMonodromy4Mat (u : ℂ) X V).trace * w u + 1 = 0 := by
    filter_upwards [self_mem_nhdsWithin, hp_eq] with u (hu : 0 < u) hu_eq
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
    let μ : ℂ := (u : ℂ) ^ J * Complex.exp (I * p u)
    have hchar : μ ^ 4 - transfer4 (u : ℂ) X V * μ ^ 3 + transfer6C X V (u : ℂ) * μ ^ 2 -
        ((u : ℂ) ^ (2 * J) * (invMonodromy4Mat (u : ℂ) X V).trace) * μ + (u : ℂ) ^ (4 * J) = 0 := by
      rw [← monodromy4Mat_char_eq huC μ hX2 hXV]
      rwa [quasiMomentumEq_def] at hu_eq
    have hμw : μ = (u : ℂ) ^ (2 * J) * w u := by
      simp only [μ, w]
      have h2 : (u : ℂ) ^ (2 * J) = (u : ℂ) ^ J * (u : ℂ) ^ J := by rw [two_mul, pow_add]
      rw [h2]; field_simp [pow_ne_zero J huC]
    have h4 : (u : ℂ) ^ (4 * J) = ((u : ℂ) ^ (2 * J)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have hu4J0 : (u : ℂ) ^ (4 * J) ≠ 0 := pow_ne_zero (4 * J) huC
    apply mul_left_cancel₀ hu4J0
    rw [mul_zero]
    rw [hμw] at hchar
    calc (u : ℂ) ^ (4 * J) * ((u : ℂ) ^ (4 * J) * w u ^ 4 -
          transfer4 (u : ℂ) X V * (u : ℂ) ^ (2 * J) * w u ^ 3 +
          transfer6C X V (u : ℂ) * w u ^ 2 - (invMonodromy4Mat (u : ℂ) X V).trace * w u + 1)
        = ((u : ℂ) ^ (2 * J) * w u) ^ 4 - transfer4 (u : ℂ) X V * ((u : ℂ) ^ (2 * J) * w u) ^ 3 +
          transfer6C X V (u : ℂ) * ((u : ℂ) ^ (2 * J) * w u) ^ 2 -
          ((u : ℂ) ^ (2 * J) * (invMonodromy4Mat (u : ℂ) X V).trace) *
            ((u : ℂ) ^ (2 * J) * w u) + (u : ℂ) ^ (4 * J) := by
          rw [h4]; ring
      _ = 0 := hchar
  have hzero : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (4 * J) * w u ^ 4 -
        transfer4 (u : ℂ) X V * (u : ℂ) ^ (2 * J) * w u ^ 3 +
        transfer6C X V (u : ℂ) * w u ^ 2 - (invMonodromy4Mat (u : ℂ) X V).trace * w u + 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  have hquad : transfer6C X V 0 * c ^ 2 - (invMonodromy4Mat 0 X V).trace * c + 1 = 0 :=
    tendsto_nhds_unique hlhs hzero
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hquad; norm_num at hquad
  refine ⟨hquad, hc0, ?_⟩
  have hlog : Tendsto (fun u : ℝ ↦ -Real.log ‖w u‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log ‖c‖)) :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hc0)).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hc)).neg
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [w, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu),
    Complex.norm_exp, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,
    Real.log_div (ne_of_gt (Real.exp_pos _)) (pow_ne_zero J (ne_of_gt hu)),
    Real.log_exp, Real.log_pow]; ring

/-- Complex principal-branch `-i J log u` origin singularity tied to `quasiMomentumEq`
(`main.tex:298`). -/
theorem quasiMomentum_origin_neg_log_singularity {J : ℕ} [NeZero J]
    {X V : Fin J → Vec15C} {p : ℝ → ℂ} {c : ℂ}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0)
    (hp_eq : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), quasiMomentumEq (u : ℂ) X V (p u))
    (hc_slit : c ∈ Complex.slitPlane)
    (hp_branch : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0),
      p u + I * (J : ℂ) * Complex.log (u : ℂ) =
        -I * Complex.log (Complex.exp (I * p u) / (u : ℂ) ^ J))
    (hc : Tendsto (fun u : ℝ ↦ Complex.exp (I * p u) / (u : ℂ) ^ J)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds c)) :
    (transfer6C X V 0 * c ^ 2 - (invMonodromy4Mat 0 X V).trace * c + 1 = 0) ∧
    Tendsto (fun u : ℝ ↦ p u + I * (J : ℂ) * Complex.log (u : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-I * Complex.log c)) :=
  ⟨(quasiMomentum_origin_neg_limit_and_singularity hX2 hXV hp_eq hc).1,
    (tendsto_const_nhds.mul ((continuousAt_clog hc_slit).tendsto.comp hc)).congr'
      (hp_branch.mono fun _ h ↦ h.symm)⟩

end Papers.arxiv_1903_10508
