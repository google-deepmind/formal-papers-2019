module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa, Mauricio
   Delbracio, Pablo Musé, Pauline Tan, "Solving Inverse Problems by Joint Posterior Maximization
   with a VAE Prior", arXiv:1911.06379, https://arxiv.org/abs/1911.06379v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan, "Solving Inverse Problems by Joint Posterior
Maximization with a VAE Prior", arXiv:1911.06379 (v1), https://arxiv.org/abs/1911.06379v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1911_06379.Convergence
import Papers.arxiv_1911_06379.NeuralNetworks

/-!
# Section 3 MNIST Instantiations and Intended-Domain Non-Vacuity Witnesses

Formalization of the Section 3.1/3.3 VAE architectures, degradation setup, regularized
pseudo-inverse initialization (`body.tex` lines 277–286, 359–365, 386–389), and concrete
intended-domain non-vacuity witnesses (including a coupled non-constant linear Bayes-exact
Gaussian VAE with $A \ne 0$ and $y \ne 0$) for Propositions 1 and 2 of
Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`).

## Main declarations

* `Papers.arxiv_1911_06379.contDiff_jpmapEnergy1Prod_isotropicGaussianDecoder`: $C^1$
  differentiability of `jpmapEnergy1Prod` for isotropic Gaussian decoders with $C^1$ mean.
* `Papers.arxiv_1911_06379.exactIsotropicDecoder`,
  `Papers.arxiv_1911_06379.exactIsotropicEncoder`: isotropic zero-mean Bayes-exact Gaussian VAE
  satisfying Assumption 1, Assumption 2(A), Assumption 2(B), and $C^1$ differentiability.
* `Papers.arxiv_1911_06379.coupledLinearDecoder`,
  `Papers.arxiv_1911_06379.coupledLinearEncoder`,
  `Papers.arxiv_1911_06379.coupledNonzeroDegradationModel`,
  `Papers.arxiv_1911_06379.coupled_nonzero_convergence_witness`: coupled non-constant linear
  Bayes-exact Gaussian VAE witness ($\mu_\theta(z) = z$, $\mu_\phi(x) = \frac{1}{2} x$,
  $\Sigma_\phi(x) = \frac{1}{2} I$) with $A \ne 0$, $y \ne 0$, and non-zero Algorithm 1 iterates.
* `Papers.arxiv_1911_06379.mnistDegradationModel`,
  `Papers.arxiv_1911_06379.mnist_joint_hypotheses_inhabited`,
  `Papers.arxiv_1911_06379.mnistEluGaussianDecoder`,
  `Papers.arxiv_1911_06379.mnistEluGaussianEncoder`,
  `Papers.arxiv_1911_06379.contDiff_and_coercive_mnistEluGaussianDecoder`,
  `Papers.arxiv_1911_06379.mnist_elu_tikhonov_init_and_convergence`: Section 3.1/3.3 MNIST
  ($n = 784, m = 100, k = 12, \sigma = 2/255, n_{\min} = 5$) ELU VAE and regularized
  pseudo-inverse initialization (`regPseudoInverse`) theorem.

## Source correspondence

* Section 3.1 (`body.tex:277–286`) ↔ `Papers.arxiv_1911_06379.mnistEluGaussianDecoder`,
  `Papers.arxiv_1911_06379.mnistEluGaussianEncoder`,
  `Papers.arxiv_1911_06379.contDiff_and_coercive_mnistEluGaussianDecoder`.
* Section 3.3 (`body.tex:359–365, 386–389`) ↔ `Papers.arxiv_1911_06379.mnistDegradationModel`,
  `Papers.arxiv_1911_06379.mnist_joint_hypotheses_inhabited`,
  `Papers.arxiv_1911_06379.mnist_elu_tikhonov_init_and_convergence`.

## Formalization Notes

* Section 3.1 (`body.tex:278–284`) calls networks with 4 layer sizes
  (`784 → 500 → 500 → (12 + 12)` and `12 → 500 → 500 → 784`) "4 fully connected layers"; these
  have 3 linear transitions (`W₁, W₂, W₃`) in `mnistEncoderNetwork`, `mnistMeanEncoderNetwork`,
  and `mnistDecoderNetwork`. See `README.md#formalization-notes`.
-/

public section

open Filter PaperLib.Optimization Set
open _root_.Optimization
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_1911_06379

section IsotropicC1

variable {n m k : ℕ}

/-- For any isotropic Gaussian decoder $\Sigma_\theta(z) = \gamma I_n$ with $C^1$ mean network
$\mu_\theta$, `jpmapEnergy1Prod` is $C^1$ on $\mathbb{R}^n \times \mathbb{R}^k$
(`body.tex` lines 183, 282–285). -/
theorem contDiff_jpmapEnergy1Prod_isotropicGaussianDecoder (M : LinearDegradationModel n m)
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ_cont : Continuous μ) (hμ_c1 : ContDiff ℝ 1 μ) (γ : ℝ) (hγ : 0 < γ) :
    ContDiff ℝ 1 (jpmapEnergy1Prod M (isotropicGaussianDecoder μ hμ_cont γ hγ)) :=
  contDiff_jpmapEnergy1_isotropicGaussianDecoder M μ hμ_cont hμ_c1 γ hγ

end IsotropicC1

/-! ### Exact Zero-Mean Isotropic VAE Witness -/

section ExactIsotropicWitness

variable {n m k : ℕ}

/-- Canonical isotropic Gaussian decoder $p_\theta(x \mid z) = \mathcal{N}(x; 0, \gamma I_n)$
with $\gamma > 0$ in arbitrary dimensions $n, k \in \mathbb{N}$. -/
noncomputable def exactIsotropicDecoder (n k : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    GaussianDecoder n k :=
  isotropicGaussianDecoder (fun _ ↦ 0) continuous_const γ hγ

/-- Matching exact-posterior Gaussian encoder $q_\phi(z \mid x) = \mathcal{N}(z; 0, I_k)$ with
marginal log-prior matching Equation (10) for `exactIsotropicDecoder n k γ hγ`. -/
noncomputable def exactIsotropicEncoder (n k : ℕ) (γ : ℝ) (_hγ : 0 < γ) :
    GaussianEncoder n k where
  μ := fun _ ↦ 0
  continuous_μ := continuous_const
  covHalf := fun _ ↦ ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))
  isSymm_covHalf := fun _ _ _ ↦ rfl
  continuous_covHalf := continuous_const
  continuous_covInvHalf := continuous_const
  logPrior := fun x ↦
    (1 / 2 : ℝ) * ((k : ℝ) * Real.log (2 * Real.pi)) -
      (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) +
        Real.log (γ ^ n) + γ⁻¹ * ‖x‖ ^ 2)
  continuous_logPrior :=
    continuous_const.sub (continuous_const.mul
      (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))))

@[simp]
theorem exactIsotropicEncoder_μ (n k : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (exactIsotropicEncoder n k γ hγ).μ x = 0 := by
  unfold exactIsotropicEncoder; rfl

@[simp]
theorem exactIsotropicEncoder_zMin (n k : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    zMin (exactIsotropicEncoder n k γ hγ) x = 0 := by
  rw [zMin_def, exactIsotropicEncoder_μ]

@[simp]
theorem exactIsotropicEncoder_covInvHalf_apply (n k : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) :
    (exactIsotropicEncoder n k γ hγ).covInvHalf x u = u := by
  rw [GaussianEncoder.covInvHalf_def]
  unfold exactIsotropicEncoder
  rfl

@[simp]
theorem exactIsotropicEncoder_covDet (n k : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (exactIsotropicEncoder n k γ hγ).covDet x = 1 := by
  rw [GaussianEncoder.covDet_def]
  have hlin : ((exactIsotropicEncoder n k γ hγ).cov x).toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro u
    change (exactIsotropicEncoder n k γ hγ).cov x u = u
    rw [GaussianEncoder.cov_apply]
    unfold exactIsotropicEncoder
    rfl
  rw [hlin, LinearMap.det_id]

@[simp]
theorem exactIsotropicEncoder_logPrior (n k : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (exactIsotropicEncoder n k γ hγ).logPrior x =
      (1 / 2 : ℝ) * ((k : ℝ) * Real.log (2 * Real.pi)) -
        (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) +
          Real.log (γ ^ n) + γ⁻¹ * ‖x‖ ^ 2) := by
  unfold exactIsotropicEncoder; rfl

/-- The Gaussian VAE pair `(exactIsotropicDecoder n k γ hγ, exactIsotropicEncoder n k γ hγ)`
satisfies **Assumption 1** (`ExactApproximation`, $J_1 = J_2$) for every `M`. -/
theorem exactApproximation_exactIsotropic (M : LinearDegradationModel n m) (k : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    ExactApproximation M (exactIsotropicDecoder n k γ hγ) (exactIsotropicEncoder n k γ hγ) := by
  rw [exactApproximation_iff]
  intro x z
  rw [jpmapEnergy1_eq_jpmapEnergy2_iff, GaussianDecoder.coupling_def, GaussianEncoder.coupling_def]
  have hdet_dec : (exactIsotropicDecoder n k γ hγ).covDet z = γ ^ n := by
    unfold exactIsotropicDecoder
    exact isotropicGaussianDecoder_covDet (fun _ ↦ 0) continuous_const γ hγ z
  have hμ_dec : (exactIsotropicDecoder n k γ hγ).μ z = 0 := by
    unfold exactIsotropicDecoder
    rw [isotropicGaussianDecoder_μ]
  have hnorm_dec :
      ‖(exactIsotropicDecoder n k γ hγ).covInvHalf z
        (x - (exactIsotropicDecoder n k γ hγ).μ z)‖ ^ 2 = γ⁻¹ * ‖x‖ ^ 2 := by
    rw [hμ_dec, sub_zero]
    unfold exactIsotropicDecoder
    rw [isotropicGaussianDecoder_covInvHalf_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inv_pow, Real.sq_sqrt hγ.le]
  have hdet_enc : (exactIsotropicEncoder n k γ hγ).covDet x = 1 :=
    exactIsotropicEncoder_covDet n k γ hγ x
  have hnorm_enc :
      ‖(exactIsotropicEncoder n k γ hγ).covInvHalf x
        (z - (exactIsotropicEncoder n k γ hγ).μ x)‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [exactIsotropicEncoder_covInvHalf_apply, exactIsotropicEncoder_μ, sub_zero]
  rw [hdet_dec, hnorm_dec, hdet_enc, hnorm_enc, exactIsotropicEncoder_logPrior, Real.log_one]
  ring

/-- `(exactIsotropicDecoder n k γ hγ, exactIsotropicEncoder n k γ hγ)` with `gd := fun _ _ ↦ 0`
satisfies **Assumption 2(A)** (`Assumption2A`) for every `M`. -/
theorem assumption2A_exactIsotropic (M : LinearDegradationModel n m) (k : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    Assumption2A M (exactIsotropicDecoder n k γ hγ) (exactIsotropicEncoder n k γ hγ)
      (fun _ _ ↦ 0) := by
  rw [assumption2A_iff]
  intro x zInit _ z
  have hExact := exactApproximation_exactIsotropic M k γ hγ
  rw [hExact x 0, hExact x z, ← exactIsotropicEncoder_zMin n k γ hγ x]
  exact jpmapEnergy2_zMin_le M (exactIsotropicEncoder n k γ hγ) x z

/-- `exactIsotropicDecoder n k γ hγ` satisfies **Assumption 2(B)** (`Assumption2B`). -/
theorem assumption2B_exactIsotropic (M : LinearDegradationModel n m) (k : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    Assumption2B M (exactIsotropicDecoder n k γ hγ) :=
  (exactApproximation_exactIsotropic M k γ hγ).assumption2B

/-- `jpmapEnergy1Prod M (exactIsotropicDecoder n k γ hγ)` is $C^1$ (`ContDiff ℝ 1`). -/
theorem contDiff_jpmapEnergy1Prod_exactIsotropic (M : LinearDegradationModel n m) (k : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    ContDiff ℝ 1 (jpmapEnergy1Prod M (exactIsotropicDecoder n k γ hγ)) := by
  unfold exactIsotropicDecoder
  exact contDiff_jpmapEnergy1Prod_isotropicGaussianDecoder M (fun _ ↦ 0)
    continuous_const contDiff_const γ hγ

/-- `jpmapEnergy1Prod M (exactIsotropicDecoder n k γ hγ)` is Fréchet differentiable. -/
theorem differentiable_jpmapEnergy1Prod_exactIsotropic (M : LinearDegradationModel n m) (k : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    Differentiable ℝ (jpmapEnergy1Prod M (exactIsotropicDecoder n k γ hγ)) :=
  (contDiff_jpmapEnergy1Prod_exactIsotropic M k γ hγ).differentiable one_ne_zero

end ExactIsotropicWitness

/-! ### Non-Constant Coupled Linear Bayes-Exact Gaussian VAE Witness ($A \ne 0, y \ne 0$) -/

section CoupledLinearWitness

/-- Non-constant linear Gaussian decoder $p_\theta(x \mid z) = \mathcal{N}(x; z, I_d)$
coupled with the latent variable via $\mu_\theta(z) = z$. -/
noncomputable def coupledLinearDecoder (d : ℕ) : GaussianDecoder d d :=
  isotropicGaussianDecoder id continuous_id 1 one_pos

/-- Exact Bayesian posterior Gaussian encoder
$q_\phi(z \mid x) = \mathcal{N}(z; \frac{1}{2}x, \frac{1}{2}I_d)$ for `coupledLinearDecoder d`
with standard normal prior $p_Z = \mathcal{N}(0, I_d)$ and marginal log-prior absorbing the
constant $\frac{d}{2}\log(2\pi)$ from Equation (6). -/
noncomputable def coupledLinearEncoder (d : ℕ) : GaussianEncoder d d :=
  diagonalGaussianEncoder
    (fun x ↦ (1 / 2 : ℝ) • x) (continuous_id.const_smul (1 / 2 : ℝ))
    (fun _ _ ↦ 1 / Real.sqrt 2) (fun _ ↦ continuous_const)
    (fun _ _ ↦ div_pos one_pos (Real.sqrt_pos.mpr two_pos))
    (fun x ↦ (1 / 2 : ℝ) * ((d : ℝ) * Real.log (1 / 2 : ℝ)) - (1 / 4 : ℝ) * ‖x‖ ^ 2)
    (continuous_const.sub (continuous_const.mul (continuous_norm.pow 2)))

@[simp]
theorem coupledLinearDecoder_μ (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    (coupledLinearDecoder d).μ z = z := by
  unfold coupledLinearDecoder
  rw [isotropicGaussianDecoder_μ, id_eq]

@[simp]
theorem coupledLinearEncoder_μ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (coupledLinearEncoder d).μ x = (1 / 2 : ℝ) • x := by
  unfold coupledLinearEncoder
  rw [diagonalGaussianEncoder_μ]

/-- The coupled linear Gaussian VAE `(coupledLinearDecoder d, coupledLinearEncoder d)` satisfies
**Assumption 1** (`ExactApproximation`, $J_1 = J_2$) for every `M : LinearDegradationModel d m`.
-/
theorem exactApproximation_coupledLinear {d m : ℕ} (M : LinearDegradationModel d m) :
    ExactApproximation M (coupledLinearDecoder d) (coupledLinearEncoder d) := by
  rw [exactApproximation_iff]
  intro x z
  rw [jpmapEnergy1_eq_jpmapEnergy2_iff, GaussianDecoder.coupling_def, GaussianEncoder.coupling_def]
  have hdet_dec : (coupledLinearDecoder d).covDet z = 1 := by
    unfold coupledLinearDecoder
    rw [isotropicGaussianDecoder_covDet, one_pow]
  have hnorm_dec :
      ‖(coupledLinearDecoder d).covInvHalf z (x - (coupledLinearDecoder d).μ z)‖ ^ 2 =
        ‖x - z‖ ^ 2 := by
    rw [coupledLinearDecoder_μ]
    unfold coupledLinearDecoder
    rw [isotropicGaussianDecoder_covInvHalf_apply, Real.sqrt_one, inv_one, one_smul]
  have hdet_enc : (coupledLinearEncoder d).covDet x = (1 / 2 : ℝ) ^ d := by
    unfold coupledLinearEncoder
    rw [diagonalGaussianEncoder_covDet]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, div_pow, one_pow, mul_comm d 2, pow_mul, Real.sq_sqrt two_pos.le]
    simp [div_eq_mul_inv]
  have hnorm_enc :
      ‖(coupledLinearEncoder d).covInvHalf x (z - (coupledLinearEncoder d).μ x)‖ ^ 2 =
        2 * ‖z - (1 / 2 : ℝ) • x‖ ^ 2 := by
    have hvec :
        (coupledLinearEncoder d).covInvHalf x (z - (coupledLinearEncoder d).μ x) =
          Real.sqrt 2 • (z - (1 / 2 : ℝ) • x) := by
      ext i
      rw [coupledLinearEncoder_μ]
      unfold coupledLinearEncoder
      rw [diagonalGaussianEncoder_covInvHalf_apply, one_div, inv_inv]
      rfl
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt two_pos.le]
  have hlogP :
      (coupledLinearEncoder d).logPrior x =
        (1 / 2 : ℝ) * ((d : ℝ) * Real.log (1 / 2 : ℝ)) - (1 / 4 : ℝ) * ‖x‖ ^ 2 := by
    unfold coupledLinearEncoder
    rw [diagonalGaussianEncoder_logPrior]
  have hinner :
      ‖z - (1 / 2 : ℝ) • x‖ ^ 2 + (1 / 4 : ℝ) * ‖x‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x - z‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm z x,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hdet_dec, hnorm_dec, hdet_enc, hnorm_enc, hlogP, Real.log_one, Real.log_pow]
  linarith

/-- Concrete non-degenerate linear degradation model on `EuclideanSpace ℝ (Fin d)` with
`A = id ≠ 0`, nonzero measurement `y = (1, 0, ...) ≠ 0`, and `σ = 1`. -/
noncomputable def coupledNonzeroDegradationModel (d : ℕ) : LinearDegradationModel d d where
  A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  y := WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0)
  σ := 1
  σ_pos := one_pos

/-- **Non-Degenerate Coupled Convergence Witness**: for every positive dimension `d ≥ 1`,
`(coupledNonzeroDegradationModel d, coupledLinearDecoder d, coupledLinearEncoder d)` has
`A ≠ 0`, `y ≠ 0`, non-constant coupled `μ_θ(z) = z` and `μ_φ(x) = (1/2)x`, non-zero Algorithm 1
first iterate `x₁ ≠ 0`, and satisfies all hypotheses and conclusions of both Proposition 1
(`convergence_exact_init`) and Proposition 2 (`convergence_approx_alg2`,
`convergence_approx_alg3`). -/
theorem coupled_nonzero_convergence_witness {d : ℕ} (hd : 0 < d) (nMin : ℕ) :
    let M := coupledNonzeroDegradationModel d
    let dec := coupledLinearDecoder d
    let enc := coupledLinearEncoder d
    let gd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x _ ↦ zMin enc x
    M.A ≠ 0 ∧ M.y ≠ 0 ∧
      dec.μ M.y ≠ dec.μ 0 ∧ enc.μ M.y ≠ enc.μ 0 ∧
      (jpmapExactSeqInit M dec enc 0 1).1 ≠ 0 ∧
      ExactApproximation M dec enc ∧
      Assumption2A M dec enc gd ∧
      Assumption2B M dec ∧
      ContDiff ℝ 1 (jpmapEnergy1Prod M dec) ∧
      (Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeqInit M dec enc 0 t)) ∧
        (clusterSet (jpmapExactSeqInit M dec enc 0)).Nonempty ∧
        (∀ p ∈ clusterSet (jpmapExactSeqInit M dec enc 0),
          IsPartialOpt (jpmapEnergy1Prod M dec) p ∧
            IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
        IsConnected (clusterSet (jpmapExactSeqInit M dec enc 0)) ∧
        IsCompact (clusterSet (jpmapExactSeqInit M dec enc 0))) ∧
      (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd 0 0),
        IsPartialOpt (jpmapEnergy1Prod M dec) p ∧
          IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd nMin 0 0),
        IsPartialOpt (jpmapEnergy1Prod M dec) p ∧
          IsStationaryPoint (jpmapEnergy1Prod M dec) p) := by
  intro M dec enc gd
  have hy_ne : M.y ≠ 0 := by
    intro hy0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hy0
    change (1 : ℝ) = 0 at h0
    exact one_ne_zero h0
  have hA_ne : M.A ≠ 0 := by
    intro hA0
    apply hy_ne
    have := congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ T M.y) hA0
    simpa [M, coupledNonzeroDegradationModel] using this
  have hdec_nc : dec.μ M.y ≠ dec.μ 0 := by
    rw [coupledLinearDecoder_μ, coupledLinearDecoder_μ]; exact hy_ne
  have henc_nc : enc.μ M.y ≠ enc.μ 0 := by
    rw [coupledLinearEncoder_μ, coupledLinearEncoder_μ, smul_zero]
    exact smul_ne_zero (by norm_num) hy_ne
  have hx1_ne : (jpmapExactSeqInit M dec enc 0 1).1 ≠ 0 := by
    rw [jpmapExactSeqInit_def, jpmapExactSeq_succ, jpmapExactSeq_zero, jpmapExactStep_fst]
    intro hx1
    have hnorm := xStepCLM_xMin M dec (zMin enc 0)
    rw [hx1, map_zero, xStepRhs_def, zMin_def, coupledLinearEncoder_μ, smul_zero,
      coupledLinearDecoder_μ, map_zero, smul_zero, add_zero] at hnorm
    have hAy : M.A.adjoint M.y = M.y := by
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [hAy] at hnorm
    exact hy_ne hnorm.symm
  have hExact : ExactApproximation M dec enc := exactApproximation_coupledLinear M
  have h2A : Assumption2A M dec enc gd := by
    rw [assumption2A_iff]
    intro x zInit _ z
    rw [hExact x (gd x zInit), hExact x z]
    exact jpmapEnergy2_zMin_le M enc x z
  have h2B : Assumption2B M dec := hExact.assumption2B
  have hC1 : ContDiff ℝ 1 (jpmapEnergy1Prod M dec) := by
    unfold dec coupledLinearDecoder
    exact contDiff_jpmapEnergy1Prod_isotropicGaussianDecoder M id continuous_id contDiff_id
      1 one_pos
  have hcoerc :
      Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop := by
    unfold dec coupledLinearDecoder
    exact tendsto_log_covDet_add_norm_sq_isotropic id continuous_id 1 one_pos
  have hP1 := convergence_exact_init hExact hcoerc (hC1.differentiable one_ne_zero) 0
  have hP2_2 := convergence_approx_alg2 h2A h2B hcoerc hC1 0 0
  have hP2_3 := convergence_approx_alg3 h2A h2B hcoerc hC1 nMin 0 0
  refine ⟨hA_ne, hy_ne, hdec_nc, henc_nc, hx1_ne, hExact, h2A, h2B, hC1,
    ⟨hP1.1, hP1.2.2.1, fun p hp ↦ ⟨hP1.2.2.2.1 p hp, hP1.2.2.2.2.1 p hp⟩,
      hP1.2.2.2.2.2.2.1, hP1.2.2.2.2.2.2.2⟩,
    fun p hp ↦ ⟨hP2_2.2.2.2.1 p hp, hP2_2.2.2.2.2.1 p hp⟩,
    fun p hp ↦ ⟨hP2_3.2.2.2.1 p hp, hP2_3.2.2.2.2.1 p hp⟩⟩

end CoupledLinearWitness

/-! ### Section 3.1 and Section 3.3 MNIST Instantiations (`n = 784, m = 100, k = 12, σ = 2/255`) -/

section MNISTInstantiations

/-- Concrete linear degradation model on the paper's MNIST dimensions ($n = 784, m = 100$) with
noise standard deviation $\sigma = 2 / 255$ (Section 3.3, `body.tex` lines 364–387). -/
noncomputable def mnistDegradationModel
    (A : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 100))
    (y : EuclideanSpace ℝ (Fin 100)) : LinearDegradationModel 784 100 where
  A := A
  y := y
  σ := 2 / 255
  σ_pos := by norm_num

/-- **Joint Intended-Domain Non-Vacuity Theorem on MNIST Dimensions** ($n = 784, m = 100, k = 12,
\sigma = 2/255$, Section 3.1 & 3.3). -/
theorem mnist_joint_hypotheses_inhabited
    (A : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 100))
    (y : EuclideanSpace ℝ (Fin 100)) :
    ∃ (dec : GaussianDecoder 784 12) (enc : GaussianEncoder 784 12)
      (gd : EuclideanSpace ℝ (Fin 784) → EuclideanSpace ℝ (Fin 12) → EuclideanSpace ℝ (Fin 12)),
      ExactApproximation (mnistDegradationModel A y) dec enc ∧
        Assumption2A (mnistDegradationModel A y) dec enc gd ∧
        Assumption2B (mnistDegradationModel A y) dec ∧
        ContDiff ℝ 1 (jpmapEnergy1Prod (mnistDegradationModel A y) dec) ∧
        Differentiable ℝ (jpmapEnergy1Prod (mnistDegradationModel A y) dec) :=
  ⟨exactIsotropicDecoder 784 12 1 one_pos,
    exactIsotropicEncoder 784 12 1 one_pos,
    fun _ _ ↦ 0,
    exactApproximation_exactIsotropic (mnistDegradationModel A y) 12 1 one_pos,
    assumption2A_exactIsotropic (mnistDegradationModel A y) 12 1 one_pos,
    assumption2B_exactIsotropic (mnistDegradationModel A y) 12 1 one_pos,
    contDiff_jpmapEnergy1Prod_exactIsotropic (mnistDegradationModel A y) 12 1 one_pos,
    differentiable_jpmapEnergy1Prod_exactIsotropic (mnistDegradationModel A y) 12 1 one_pos⟩

/-- The 4-layer-width (3-transition) ELU isotropic Gaussian decoder (`12 → 500 → 500 → 784`) from
Section 3.1 (`body.tex` lines 282–285). -/
noncomputable def mnistEluGaussianDecoder
    (W₁ : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 784))
    (γ : ℝ) (hγ : 0 < γ) : GaussianDecoder 784 12 :=
  isotropicGaussianDecoder (mnistDecoderNetwork W₁ W₂ W₃).eval
    ((mnistDecoderNetwork W₁ W₂ W₃).continuous_eval continuous_eluOne) γ hγ

/-- The 4-layer-width (3-transition) ELU diagonal Gaussian encoder (`784 → 500 → 500 → 12`) from
Section 3.1 (`body.tex` lines 277–280). -/
noncomputable def mnistEluGaussianEncoder
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (σHalf : EuclideanSpace ℝ (Fin 784) → Fin 12 → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin 784) → ℝ)
    (hlogPrior : Continuous logPrior) : GaussianEncoder 784 12 :=
  diagonalGaussianEncoder (mnistMeanEncoderNetwork W₁ W₂ W₃).eval
    ((mnistMeanEncoderNetwork W₁ W₂ W₃).continuous_eval continuous_eluOne)
    σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior

/-- For every `M : LinearDegradationModel 784 100`, 3-transition ELU decoder weights `W₁, W₂, W₃`,
and variance `γ > 0`, `jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ)` is $C^1$,
Fréchet differentiable, has compact sublevel sets, and is strictly convex in $x$ with unique
closed-form minimizer `xMin` (Section 2.2 & Section 3.1, `body.tex` lines 183, 282–285). -/
theorem contDiff_and_coercive_mnistEluGaussianDecoder
    (M : LinearDegradationModel 784 100)
    (W₁ : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 784))
    (γ : ℝ) (hγ : 0 < γ) :
    ContDiff ℝ 1 (jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ)) ∧
      Differentiable ℝ (jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ)) ∧
      (∀ C : ℝ,
        IsCompact {p | jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ) p ≤ C}) ∧
      (∀ z : EuclideanSpace ℝ (Fin 12),
        StrictConvexOn ℝ Set.univ
          (fun x ↦ jpmapEnergy1 M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ) x z) ∧
        HasUniqueXMinOn (jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ))
          Set.univ z) := by
  have hC1 : ContDiff ℝ 1 (jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ)) := by
    unfold mnistEluGaussianDecoder
    exact contDiff_jpmapEnergy1Prod_isotropicGaussianDecoder M
      (mnistDecoderNetwork W₁ W₂ W₃).eval
      ((mnistDecoderNetwork W₁ W₂ W₃).continuous_eval continuous_eluOne)
      (mnistDecoderNetwork W₁ W₂ W₃).contDiff_eval_eluOne γ hγ
  exact ⟨hC1, hC1.differentiable one_ne_zero,
    isCompact_sublevel_jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ)
      (tendsto_log_covDet_add_norm_sq_isotropic (mnistDecoderNetwork W₁ W₂ W₃).eval
        ((mnistDecoderNetwork W₁ W₂ W₃).continuous_eval continuous_eluOne) γ hγ),
    fun z ↦ ⟨strictConvexOn_jpmapEnergy1_fst M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ) z,
      hasUniqueXMinOn_univ_jpmapEnergy1Prod M (mnistEluGaussianDecoder W₁ W₂ W₃ γ hγ) z⟩⟩

/-- **Section 3.3 Regularized Pseudo-Inverse Initialization & Algorithm 2/3 Convergence**: on the
MNIST degradation model `M := mnistDegradationModel A y` with ELU decoder `dec` and encoder `enc`,
the initialization $x_0 = (A^T A + \varepsilon I)^{-1} A^T y$ (`regPseudoInverse M ε hε`) uniquely
minimizes the Tikhonov objective, and under Assumptions 2(A)–2(B) both Algorithm 2 and
Algorithm 3 (with Section 3.3 threshold `nMin = 5`) converge to a compact connected set of
stationary partial optima. -/
theorem mnist_elu_tikhonov_init_and_convergence
    (A : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 100))
    (y : EuclideanSpace ℝ (Fin 100)) (ε : ℝ) (hε : 0 < ε)
    (Wd₁ : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (Wd₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (Wd₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 784))
    (γ : ℝ) (hγ : 0 < γ)
    (We₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (We₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (We₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (σHalf : EuclideanSpace ℝ (Fin 784) → Fin 12 → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin 784) → ℝ) (hlogPrior : Continuous logPrior)
    (gd : EuclideanSpace ℝ (Fin 784) → EuclideanSpace ℝ (Fin 12) → EuclideanSpace ℝ (Fin 12))
    (z₀ : EuclideanSpace ℝ (Fin 12))
    (h2A : Assumption2A (mnistDegradationModel A y)
      (mnistEluGaussianDecoder Wd₁ Wd₂ Wd₃ γ hγ)
      (mnistEluGaussianEncoder We₁ We₂ We₃ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior) gd)
    (h2B : Assumption2B (mnistDegradationModel A y)
      (mnistEluGaussianDecoder Wd₁ Wd₂ Wd₃ γ hγ)) :
    let M := mnistDegradationModel A y
    let dec := mnistEluGaussianDecoder Wd₁ Wd₂ Wd₃ γ hγ
    let enc := mnistEluGaussianEncoder We₁ We₂ We₃ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior
    let x₀ := regPseudoInverse M ε hε
    IsMinOn (tikhonovObjective M ε) Set.univ x₀ ∧
      (∀ p ∈ clusterSet (jpmapApproxSeq M dec enc gd x₀ z₀),
        IsPartialOpt (jpmapEnergy1Prod M dec) p ∧
          IsStationaryPoint (jpmapEnergy1Prod M dec) p) ∧
      (∀ p ∈ clusterSet (jpmapFastSeq M dec enc gd 5 x₀ z₀),
        IsPartialOpt (jpmapEnergy1Prod M dec) p ∧
          IsStationaryPoint (jpmapEnergy1Prod M dec) p) := by
  intro M dec enc x₀
  have hC1 := (contDiff_and_coercive_mnistEluGaussianDecoder M Wd₁ Wd₂ Wd₃ γ hγ).1
  have hcoerc :
      Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop := by
    unfold dec mnistEluGaussianDecoder
    exact tendsto_log_covDet_add_norm_sq_isotropic (mnistDecoderNetwork Wd₁ Wd₂ Wd₃).eval
      ((mnistDecoderNetwork Wd₁ Wd₂ Wd₃).continuous_eval continuous_eluOne) γ hγ
  have h2 := convergence_approx_alg2 h2A h2B hcoerc hC1 x₀ z₀
  have h3 := convergence_approx_alg3 h2A h2B hcoerc hC1 5 x₀ z₀
  refine ⟨(isMinOn_univ_tikhonovObjective_iff M ε hε x₀).mpr rfl,
    fun p hp ↦ ⟨h2.2.2.2.1 p hp, h2.2.2.2.2.1 p hp⟩,
    fun p hp ↦ ⟨h3.2.2.2.1 p hp, h3.2.2.2.2.1 p hp⟩⟩

end MNISTInstantiations

end Papers.arxiv_1911_06379
