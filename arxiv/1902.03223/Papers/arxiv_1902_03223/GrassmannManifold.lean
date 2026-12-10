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

public import Papers.arxiv_1902_03223.GrassmannModel
public import PaperLib.Geometry.Riemannian.Grassmannian
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# The Grassmann manifold underlying the projection loss

Definition 3 identifies the set of rank-`k` subspaces with a compact Riemannian
manifold of dimension `k * (p - k)`. The homeomorphism below uses each subspace's
actual orthogonal projection and transports the canonical Grassmann atlas and
Riemannian metric to the statistical model's existing `PrincipalSubspace` carrier.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open MeasureTheory TauCeti.finiteGrassmannian
open scoped Manifold ContDiff

/-- The rank-trace and rank-range descriptions define the same projector set. -/
theorem projectionGrassmannian_eq_projectorLocus (p k : ℕ) :
    projectionGrassmannian (Observation p) k = projectorLocus ℝ k p := by
  ext P
  constructor
  · intro hP
    exact mem_projectorLocus_iff.mpr
      ⟨isIdempotentElem_of_mem_projectionGrassmannian hP,
        isSelfAdjoint_of_mem_projectionGrassmannian hP,
        finrank_range_of_mem_projectionGrassmannian hP⟩
  · intro hP
    rw [← range_starProjectionMap_eq_projectorLocus] at hP
    obtain ⟨V, rfl⟩ := hP
    rw [starProjectionMap_def]
    exact starProjection_mem_projectionGrassmannian_iff.mpr (finrank_toEuclidean V)

/-- The loss's projector carrier is canonically homeomorphic to the Grassmann manifold. -/
def principalSubspaceHomeomorph (p k : ℕ) :
    PrincipalSubspace p k ≃ₜ TauCeti.finiteGrassmannian ℝ k p :=
  (Homeomorph.setCongr (projectionGrassmannian_eq_projectorLocus p k)).trans
    projectorLocusHomeomorph.symm

/-- The inverse homeomorphism takes the actual orthogonal projection. -/
theorem principalSubspaceHomeomorph_symm_apply (p k : ℕ)
    (V : TauCeti.finiteGrassmannian ℝ k p) :
    ((principalSubspaceHomeomorph p k).symm V).val = starProjectionMap V := by
  -- Unfold the inverse homeomorphism as the canonical projector-locus map.
  change (projectorLocusHomeomorph V).val = starProjectionMap V
  exact coe_projectorLocusHomeomorph_apply V

/-- The canonical Grassmann atlas on the existing projection carrier. -/
@[expose, instance_reducible]
def principalSubspaceChartedSpace (p k : ℕ) :
    ChartedSpace (Fin k → Fin (p - k) → ℝ) (PrincipalSubspace p k) :=
  (principalSubspaceHomeomorph p k).pullbackChartedSpace

/-- The transported Grassmann atlas is smooth. -/
theorem principalSubspace_isManifold (p k : ℕ) :
    letI := principalSubspaceChartedSpace p k
    IsManifold 𝓘(ℝ, Fin k → Fin (p - k) → ℝ) ∞ (PrincipalSubspace p k) :=
  (principalSubspaceHomeomorph p k).pullback_isManifold
    𝓘(ℝ, Fin k → Fin (p - k) → ℝ) ∞

/-- The canonical Grassmann Riemannian metric pulled back to orthogonal projectors. -/
def principalSubspaceRiemannianMetric (p k : ℕ) :
    letI := principalSubspaceChartedSpace p k
    letI := principalSubspace_isManifold p k
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin k → Fin (p - k) → ℝ) ∞
      (Fin k → Fin (p - k) → ℝ)
      (fun P : PrincipalSubspace p k ↦ TangentSpace 𝓘(ℝ, Fin k → Fin (p - k) → ℝ) P) := by
  letI := principalSubspaceChartedSpace p k
  have := principalSubspace_isManifold p k
  let φ := (principalSubspaceHomeomorph p k).pullbackDiffeomorph
    𝓘(ℝ, Fin k → Fin (p - k) → ℝ) ∞
  refine (grassmannianMetric k p).pullback φ ?_ ?_
  · simpa using φ.contMDiff
  · intro P
    exact TauCeti.mfderiv_injective_of_leftInverse
      (φ.symm.mdifferentiable (by simp) (φ P))
      (φ.mdifferentiable (by simp) P) φ.symm_apply_apply

/-- The model space of the Grassmann atlas has the dimension stated in Definition 3. -/
theorem principalSubspace_modelDimension (p k : ℕ) :
    Module.finrank ℝ (Fin k → Fin (p - k) → ℝ) = k * (p - k) := by
  simp [Module.finrank_pi_fintype]

/-- Definition 3's compact Riemannian manifold is the actual carrier used by the loss. -/
theorem principalSubspace_compactRiemannian {p k : ℕ} (hkp : k ≤ p) :
    letI := principalSubspaceChartedSpace p k
    letI := principalSubspace_isManifold p k
    Nonempty (PrincipalSubspace p k) ∧ CompactSpace (PrincipalSubspace p k) ∧
      IsManifold 𝓘(ℝ, Fin k → Fin (p - k) → ℝ) ∞ (PrincipalSubspace p k) ∧
      Nonempty (Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin k → Fin (p - k) → ℝ) ∞
        (Fin k → Fin (p - k) → ℝ)
        (fun P : PrincipalSubspace p k ↦
          TangentSpace 𝓘(ℝ, Fin k → Fin (p - k) → ℝ) P)) ∧
      Module.finrank ℝ (Fin k → Fin (p - k) → ℝ) = k * (p - k) := by
  let := principalSubspaceChartedSpace p k
  have := principalSubspace_isManifold p k
  have hne : (projectionGrassmannian (Observation p) k).Nonempty :=
    nonempty_projectionGrassmannian_iff.mpr (by simpa using hkp)
  exact ⟨hne.to_subtype, isCompact_iff_compactSpace.mp (principalSubspace_isCompact p k),
    principalSubspace_isManifold p k, ⟨principalSubspaceRiemannianMetric p k⟩,
    principalSubspace_modelDimension p k⟩

end

end

end Papers.arxiv_1902_03223
