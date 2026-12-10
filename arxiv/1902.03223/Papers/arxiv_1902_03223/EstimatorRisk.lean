module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_1902_03223.Models

/-!
# Definition 2: estimator risk, worst-case risk, and uniform rate optimality

An estimator is an actual Markov kernel from observed data to the canonical projection
Grassmannian. An admissible algorithm class is an extensional set of these estimators. This
permits the source's streaming class without asserting an unformalized memory or runtime bound.

Rate optimality quantifies a single positive constant before all varying problem parameters.
The condition-number and coordinate-noise bounds are fixed, and the operating regime is an
explicit predicate on the problem parameters.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory ProbabilityTheory Statistics.MinimaxBounds
open scoped ENNReal

/-- A genuine randomized PCA estimator, including the Markov property. -/
abbrev PCAEstimator (p k T : ℕ) :=
  {K : Kernel (ObservationPath p T) (PrincipalSubspace p k) // IsMarkovKernel K}

/-- Definition 2(i), averaged over both the actual observations and algorithm randomization. -/
def pcaEstimatorRisk {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T) (σ : ℝ)
    (K : PCAEstimator p k T) (θ : PCAParameter p k T δ Γ μ κ) : ℝ≥0∞ :=
  randomizedRisk (fun η : PCAParameter p k T δ Γ μ κ ↦ η.law σ) (terminalLoss hT) K.1 θ

theorem pcaEstimatorRisk_def {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T) (σ : ℝ)
    (K : PCAEstimator p k T) (θ : PCAParameter p k T δ Γ μ κ) :
    pcaEstimatorRisk hT σ K θ =
      randomizedRisk (fun η : PCAParameter p k T δ Γ μ κ ↦ η.law σ)
        (terminalLoss hT) K.1 θ := by rfl

/-- The risk is the actual iterated expectation of the paper's terminal loss. -/
theorem pcaEstimatorRisk_eq_lintegral {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T) (σ : ℝ)
    (K : PCAEstimator p k T) (θ : PCAParameter p k T δ Γ μ κ) :
    pcaEstimatorRisk hT σ K θ =
      ∫⁻ x, ∫⁻ Q, terminalLoss hT θ Q ∂K.1 x ∂θ.law σ := by
  let : IsMarkovKernel K.1 := K.2
  rw [pcaEstimatorRisk_def, randomizedRisk_def,
    Measure.lintegral_bind K.1.aemeasurable (measurable_terminalLoss hT θ).aemeasurable]

/-- Definition 2(ii), with the source's distributional index made explicit. -/
def pcaWorstCaseRisk {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (K : PCAEstimator p k T) : ℝ≥0∞ :=
  ⨆ θ : PCAParameter p k T δ Γ μ κ, pcaEstimatorRisk hT σ K θ

theorem pcaWorstCaseRisk_def {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (K : PCAEstimator p k T) :
    pcaWorstCaseRisk δ Γ μ κ σ hT K =
      ⨆ θ : PCAParameter p k T δ Γ μ κ, pcaEstimatorRisk hT σ K θ := by rfl

/-- Each admissible statistical experiment is controlled by the genuine worst-case risk. -/
theorem pcaEstimatorRisk_le_worstCase {p k T : ℕ} {δ Γ μ κ : ℝ} (hT : 0 < T) (σ : ℝ)
    (K : PCAEstimator p k T) (θ : PCAParameter p k T δ Γ μ κ) :
    pcaEstimatorRisk hT σ K θ ≤ pcaWorstCaseRisk δ Γ μ κ σ hT K := by
  rw [pcaWorstCaseRisk_def]
  exact le_iSup _ θ

/-- Definition 2(iii), restricted to an explicit admissible algorithm class. -/
def pcaClassMinimaxRisk {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) : ℝ≥0∞ :=
  ⨅ (K : PCAEstimator p k T) (_ : K ∈ Φ), pcaWorstCaseRisk δ Γ μ κ σ hT K

theorem pcaClassMinimaxRisk_def {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) :
    pcaClassMinimaxRisk δ Γ μ κ σ hT Φ =
      ⨅ (K : PCAEstimator p k T) (_ : K ∈ Φ), pcaWorstCaseRisk δ Γ μ κ σ hT K := by rfl

/-- The class minimax risk is at most the worst-case risk of any actual member. -/
theorem pcaClassMinimaxRisk_le_worstCase {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    {Φ : Set (PCAEstimator p k T)} {K : PCAEstimator p k T} (hK : K ∈ Φ) :
    pcaClassMinimaxRisk δ Γ μ κ σ hT Φ ≤ pcaWorstCaseRisk δ Γ μ κ σ hT K := by
  rw [pcaClassMinimaxRisk_def]
  exact iInf₂_le K hK

/-- Enlarging the available algorithm class decreases minimax risk. -/
theorem pcaClassMinimaxRisk_antitone {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    {Φ Ψ : Set (PCAEstimator p k T)} (hsub : Φ ⊆ Ψ) :
    pcaClassMinimaxRisk δ Γ μ κ σ hT Ψ ≤ pcaClassMinimaxRisk δ Γ μ κ σ hT Φ := by
  rw [pcaClassMinimaxRisk_def]
  exact le_iInf₂ fun K hK ↦ pcaClassMinimaxRisk_le_worstCase δ Γ μ κ σ hT (hsub hK)

/-- The unrestricted class agrees exactly with the existing canonical randomized minimax risk. -/
theorem pcaClassMinimaxRisk_univ {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T) :
    pcaClassMinimaxRisk (p := p) (k := k) δ Γ μ κ σ hT Set.univ =
      pcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [pcaClassMinimaxRisk_def, pcaMinimaxRisk_def, randomizedMinimaxRisk_def]
  simp only [pcaWorstCaseRisk_def, pcaEstimatorRisk_def]
  apply le_antisymm
  · refine le_iInf₂ fun K hK ↦ ?_
    exact iInf₂_le_of_le ⟨K, hK⟩ (Set.mem_univ _) le_rfl
  · refine le_iInf₂ fun K _ ↦ ?_
    exact iInf₂_le K.1 K.2

/-- Restricting algorithms to a streaming or other specified class can only raise minimax risk. -/
theorem pcaMinimaxRisk_le_class {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) :
    pcaMinimaxRisk p k T δ Γ μ κ σ hT ≤ pcaClassMinimaxRisk δ Γ μ κ σ hT Φ := by
  rw [← pcaClassMinimaxRisk_univ]
  exact pcaClassMinimaxRisk_antitone δ Γ μ κ σ hT (Set.subset_univ Φ)

/-- Every lower bound already proved over all randomized estimators transfers to every class. -/
theorem le_pcaClassMinimaxRisk_of_le_minimax {p k T : ℕ} {δ Γ μ κ σ : ℝ} (hT : 0 < T)
    {b : ℝ≥0∞} (hb : b ≤ pcaMinimaxRisk p k T δ Γ μ κ σ hT)
    (Φ : Set (PCAEstimator p k T)) : b ≤ pcaClassMinimaxRisk δ Γ μ κ σ hT Φ :=
  hb.trans (pcaMinimaxRisk_le_class δ Γ μ κ σ hT Φ)

/-- Definition 2(ii) restricted exactly to the source's common i.i.d. coordinate law. -/
def iidPcaWorstCaseRisk {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (K : PCAEstimator p k T) : ℝ≥0∞ :=
  ⨆ θ : IidPCAParameter p k T δ Γ μ κ, pcaEstimatorRisk hT σ K θ.1

theorem iidPcaWorstCaseRisk_def {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (K : PCAEstimator p k T) :
    iidPcaWorstCaseRisk δ Γ μ κ σ hT K =
      ⨆ θ : IidPCAParameter p k T δ Γ μ κ, pcaEstimatorRisk hT σ K θ.1 := by rfl

theorem iidPcaWorstCaseRisk_le {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (K : PCAEstimator p k T) :
    iidPcaWorstCaseRisk δ Γ μ κ σ hT K ≤ pcaWorstCaseRisk δ Γ μ κ σ hT K := by
  rw [iidPcaWorstCaseRisk_def]
  exact iSup_le fun θ ↦ pcaEstimatorRisk_le_worstCase hT σ K θ.1

/-- Definition 2(iii) for the exact i.i.d. model and an explicit estimator class. -/
def iidPcaClassMinimaxRisk {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) : ℝ≥0∞ :=
  ⨅ (K : PCAEstimator p k T) (_ : K ∈ Φ), iidPcaWorstCaseRisk δ Γ μ κ σ hT K

theorem iidPcaClassMinimaxRisk_def {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) :
    iidPcaClassMinimaxRisk δ Γ μ κ σ hT Φ =
      ⨅ (K : PCAEstimator p k T) (_ : K ∈ Φ), iidPcaWorstCaseRisk δ Γ μ κ σ hT K := by rfl

theorem iidPcaClassMinimaxRisk_univ {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T) :
    iidPcaClassMinimaxRisk (p := p) (k := k) δ Γ μ κ σ hT Set.univ =
      iidPcaMinimaxRisk p k T δ Γ μ κ σ hT := by
  rw [iidPcaClassMinimaxRisk_def, iidPcaMinimaxRisk_def, randomizedMinimaxRisk_def]
  simp only [iidPcaWorstCaseRisk_def, pcaEstimatorRisk_def, randomizedRisk_def]
  apply le_antisymm
  · refine le_iInf₂ fun K hK ↦ ?_
    exact iInf₂_le_of_le ⟨K, hK⟩ (Set.mem_univ _) le_rfl
  · refine le_iInf₂ fun K _ ↦ ?_
    exact iInf₂_le K.1 K.2

/-- The source's i.i.d. minimax lower bounds apply to every specified algorithm subclass. -/
theorem iidPcaMinimaxRisk_le_class {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) :
    iidPcaMinimaxRisk p k T δ Γ μ κ σ hT ≤ iidPcaClassMinimaxRisk δ Γ μ κ σ hT Φ := by
  rw [← iidPcaClassMinimaxRisk_univ, iidPcaClassMinimaxRisk_def,
    iidPcaClassMinimaxRisk_def]
  exact le_iInf₂ fun K _ ↦ iInf₂_le K (Set.mem_univ _)

theorem iidPcaClassMinimaxRisk_le {p k T : ℕ} (δ Γ μ κ σ : ℝ) (hT : 0 < T)
    (Φ : Set (PCAEstimator p k T)) :
    iidPcaClassMinimaxRisk δ Γ μ κ σ hT Φ ≤ pcaClassMinimaxRisk δ Γ μ κ σ hT Φ := by
  rw [iidPcaClassMinimaxRisk_def, pcaClassMinimaxRisk_def]
  exact iInf_mono fun K ↦ iInf_mono fun _ ↦ iidPcaWorstCaseRisk_le δ Γ μ κ σ hT K

/-- The varying parameters of a PCA problem. Source standing assumptions or operating
regimes are imposed by an explicit predicate, rather than hidden in this index type. -/
structure PCAProblem where
  /-- The ambient dimension of each observed vector. -/
  p : ℕ
  /-- The rank of the subspace to be estimated. -/
  k : ℕ
  rank_le_dim : k ≤ p
  /-- The number of observations in the finite chronological sample path. -/
  T : ℕ
  /-- The lower bound on the smallest signal covariance eigenvalue within the target rank. -/
  δ : ℝ
  /-- The allowed operator-norm change of the signal covariance in one time step. -/
  Γ : ℝ
  /-- The real noise parameter whose square multiplies the isotropic covariance. -/
  σ : ℝ
  horizon_pos : 0 < T

/-- An estimator family whose domains and output dimensions follow the actual problem. -/
abbrev PCAEstimatorFamily := (a : PCAProblem) → PCAEstimator a.p a.k a.T

/-- An extensional family of admissible algorithm classes. -/
abbrev PCAClassFamily := (a : PCAProblem) → Set (PCAEstimator a.p a.k a.T)

/-- The problem index only includes attainable output ranks, so actual estimator families
exist; no empty Grassmannian can make the family quantifier vacuous. -/
theorem nonempty_pcaEstimator {p k T : ℕ} (hkp : k ≤ p) :
    Nonempty (PCAEstimator p k T) := by
  have hdim : k ≤ Module.finrank ℝ (Observation p) := by simpa using hkp
  obtain ⟨P, hP⟩ := (nonempty_projectionGrassmannian_iff (E := Observation p) (k := k)).mpr hdim
  let Q : PrincipalSubspace p k := ⟨P, hP⟩
  exact ⟨⟨Kernel.deterministic (fun _ : ObservationPath p T ↦ Q) measurable_const,
    inferInstance⟩⟩

theorem nonempty_pcaEstimatorFamily : Nonempty PCAEstimatorFamily := by
  classical
  exact ⟨fun a ↦ Classical.choice (nonempty_pcaEstimator a.rank_le_dim)⟩

/-- Definition 2(iv): a single positive constant works simultaneously for all varying
`T,p,k,σ,δ,Γ` in the stated regime. The estimator must also belong to its claimed class. -/
def IsPCARateOptimal (μ κ : ℝ) (regime : PCAProblem → Prop) (Φ : PCAClassFamily)
    (estimator : PCAEstimatorFamily) : Prop :=
  (∀ a, regime a → estimator a ∈ Φ a) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ a, regime a →
      pcaWorstCaseRisk a.δ a.Γ μ κ a.σ a.horizon_pos (estimator a) ≤
        ENNReal.ofReal C * pcaClassMinimaxRisk a.δ a.Γ μ κ a.σ a.horizon_pos (Φ a)

theorem isPCARateOptimal_iff (μ κ : ℝ) (regime : PCAProblem → Prop) (Φ : PCAClassFamily)
    (estimator : PCAEstimatorFamily) :
    IsPCARateOptimal μ κ regime Φ estimator ↔
      (∀ a, regime a → estimator a ∈ Φ a) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ a, regime a →
          pcaWorstCaseRisk a.δ a.Γ μ κ a.σ a.horizon_pos (estimator a) ≤
            ENNReal.ofReal C * pcaClassMinimaxRisk a.δ a.Γ μ κ a.σ a.horizon_pos (Φ a) := by rfl

/-- A uniform rate-optimality constant remains valid after restricting the operating regime. -/
theorem IsPCARateOptimal.mono_regime {μ κ : ℝ} {regime smaller : PCAProblem → Prop}
    {Φ : PCAClassFamily} {estimator : PCAEstimatorFamily}
    (h : IsPCARateOptimal μ κ regime Φ estimator) (hsub : ∀ a, smaller a → regime a) :
    IsPCARateOptimal μ κ smaller Φ estimator := by
  rw [isPCARateOptimal_iff] at h ⊢
  obtain ⟨hmem, C, hC, hbound⟩ := h
  exact ⟨fun a ha ↦ hmem a (hsub a ha), C, hC, fun a ha ↦ hbound a (hsub a ha)⟩

/-- The exact i.i.d. version of Definition 2(iv), with the same uniform-constant order. -/
def IsIidPCARateOptimal (μ κ : ℝ) (regime : PCAProblem → Prop) (Φ : PCAClassFamily)
    (estimator : PCAEstimatorFamily) : Prop :=
  (∀ a, regime a → estimator a ∈ Φ a) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ a, regime a →
      iidPcaWorstCaseRisk a.δ a.Γ μ κ a.σ a.horizon_pos (estimator a) ≤
        ENNReal.ofReal C * iidPcaClassMinimaxRisk a.δ a.Γ μ κ a.σ a.horizon_pos (Φ a)

theorem isIidPCARateOptimal_iff (μ κ : ℝ) (regime : PCAProblem → Prop) (Φ : PCAClassFamily)
    (estimator : PCAEstimatorFamily) :
    IsIidPCARateOptimal μ κ regime Φ estimator ↔
      (∀ a, regime a → estimator a ∈ Φ a) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ a, regime a →
          iidPcaWorstCaseRisk a.δ a.Γ μ κ a.σ a.horizon_pos (estimator a) ≤
            ENNReal.ofReal C * iidPcaClassMinimaxRisk a.δ a.Γ μ κ a.σ a.horizon_pos (Φ a) :=
  by rfl

end

end

end Papers.arxiv_1902_03223
