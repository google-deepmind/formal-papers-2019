module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Ankita Sarkar, Nupur Kumari,
   Akash Rupela, Piyush Gupta, Balaji Krishnamurthy, "Multimapper: Data Density Sensitive
   Topological Visualization", arXiv:1903.02755 (v2), https://arxiv.org/abs/1903.02755v2, DOI:
   https://doi.org/10.1109/ICDMW.2018.00153. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_02755.TowerHomology

/-!
# Multiscale Persistence: Birth, Death, Lifespan, and Persistent Betti Modes

This module formalizes birth scales, death scales, persistence lifespans, and persistent Betti
frequency mode estimation on simplicial towers and `multiscaleMapper`, under standard Lean axioms.

## Main declarations

- `featureBirth`, `featureDeath`, `featureLifespan`: birth scale, death scale, and lifespan
  over a nonempty finite set of scales.
- `TowerVoid`, `TowerVoid.IsAliveAt`, `TowerVoid.IsBornAt`, `TowerVoid.aliveScales`,
  `TowerVoid.birth`, `TowerVoid.death`, `TowerVoid.lifespan`,
  `TowerVoid.aliveScales_convex_in_grid`, `TowerVoid.mem_aliveScales_of_birth_le_le_death`,
  `TowerVoid.birth_le_scale`, `TowerVoid.birth_eq_scale_iff`,
  `TowerVoid.one_le_towerBetti_of_mem_aliveScales`: persistence of nonzero homology classes along
  a simplicial tower across both preimage (`ε ≤ v.scale`) and forward (`v.scale ≤ ε`) scales, plus
  the concrete birth-death witness `witnessMergeTower` / `witnessMergeVoid` /
  `witnessMergeVoidLate`.
- `bettiFrequency`, `exists_persistentBetti_maximizer`, `persistentBetti_eq_of_const`,
  `towerBettiFrequency`, `IsPersistentBetti`, `multiscaleMapperBettiFrequency`,
  `IsPersistentMultiscaleBetti`, `exists_persistentMultiscaleBetti_maximizer`,
  `persistentMultiscaleBetti_eq_of_const`, `towerBettiFrequency_zero_le_card_sub_aliveScales`,
  `one_le_of_isPersistentBetti_of_birth_death`,
  `one_le_of_isPersistentMultiscaleBetti_of_birth_death`: frequency function `φ_m`, existence
  and uniqueness of persistent Betti modes `arg max φ_m`, and lower bounds from persistent voids.

## Source correspondence

Formalizes the persistence birth/death definitions and persistent Betti mode equations (`φ_m` and
`β_m = arg max φ_m`) in Section `sec:det bad`, Subsection  ("Our Algorithm:
Clustering-Independent Version") of `main.tex` (`arXiv:1903.02755v2`).
-/

public section

namespace Papers.arxiv_1903_02755

universe u v w

/-! ### Multiscale persistence birth, death, lifespan, and mode estimator -/

section PersistenceAndRefinement

open CategoryTheory

/-- Birth scale `min S` of a topological feature appearing over a nonempty finite set of scales. -/
noncomputable def featureBirth (S : Finset ℝ) (hS : S.Nonempty) : ℝ := S.min' hS

theorem featureBirth_def (S : Finset ℝ) (hS : S.Nonempty) : featureBirth S hS = S.min' hS := by rfl

theorem featureBirth_mem (S : Finset ℝ) (hS : S.Nonempty) : featureBirth S hS ∈ S :=
  Finset.min'_mem S hS

theorem featureBirth_le (S : Finset ℝ) (hS : S.Nonempty) {ε : ℝ} (hε : ε ∈ S) :
    featureBirth S hS ≤ ε := Finset.min'_le S ε hε

/-- Death scale `max S` of a topological feature appearing over a nonempty finite set of scales. -/
noncomputable def featureDeath (S : Finset ℝ) (hS : S.Nonempty) : ℝ := S.max' hS

theorem featureDeath_def (S : Finset ℝ) (hS : S.Nonempty) : featureDeath S hS = S.max' hS := by rfl

theorem featureDeath_mem (S : Finset ℝ) (hS : S.Nonempty) : featureDeath S hS ∈ S :=
  Finset.max'_mem S hS

theorem le_featureDeath (S : Finset ℝ) (hS : S.Nonempty) {ε : ℝ} (hε : ε ∈ S) :
    ε ≤ featureDeath S hS := Finset.le_max' S ε hε

/-- Every topological feature's birth scale is at most its death scale. -/
theorem featureBirth_le_featureDeath (S : Finset ℝ) (hS : S.Nonempty) :
    featureBirth S hS ≤ featureDeath S hS :=
  featureBirth_le S hS (featureDeath_mem S hS)

/-- Lifespan (persistence) `death(H) - birth(H)` of a feature over a nonempty scale set `S`. -/
noncomputable def featureLifespan (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  featureDeath S hS - featureBirth S hS

theorem featureLifespan_def (S : Finset ℝ) (hS : S.Nonempty) :
    featureLifespan S hS = featureDeath S hS - featureBirth S hS := by rfl

theorem featureLifespan_nonneg (S : Finset ℝ) (hS : S.Nonempty) : 0 ≤ featureLifespan S hS :=
  sub_nonneg.mpr (featureBirth_le_featureDeath S hS)

/-- An `m`-dimensional persistent void (nonzero homology class) observed at `scale` in `T`. -/
structure TowerVoid {r : ℝ} (T : SimplicialComplexTower.{v} r) (m : ℕ) where
  /-- Scale at which the void is observed. -/
  scale : {ε : ℝ // r ≤ ε}
  /-- Homology class representing the void at `scale`. -/
  cls : (towerHomologyFunctor T m).obj scale
  /-- The void represents a nontrivial homology class at `scale`. -/
  ne_zero : cls ≠ 0

namespace TowerVoid

/-- `v` is alive at scale `ε`: either `ε ≤ v.scale` and some homology class at `ε` maps forward to
`v.cls`, or `v.scale ≤ ε` and `v.cls` maps forward to a nonzero homology class at `ε`. -/
def IsAliveAt {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ} (v : TowerVoid T m)
    (ε : {ε : ℝ // r ≤ ε}) : Prop :=
  (∃ h : ε ≤ v.scale, ∃ x : (towerHomologyFunctor T m).obj ε,
    ((towerHomologyFunctor T m).map (homOfLE h)) x = v.cls) ∨
  (∃ h : v.scale ≤ ε, ((towerHomologyFunctor T m).map (homOfLE h)) v.cls ≠ 0)

theorem isAliveAt_def {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ} (v : TowerVoid T m)
    (ε : {ε : ℝ // r ≤ ε}) :
    v.IsAliveAt ε =
      ((∃ h : ε ≤ v.scale, ∃ x : (towerHomologyFunctor T m).obj ε,
        ((towerHomologyFunctor T m).map (homOfLE h)) x = v.cls) ∨
      (∃ h : v.scale ≤ ε, ((towerHomologyFunctor T m).map (homOfLE h)) v.cls ≠ 0)) := by
  rfl

theorem isAliveAt_iff_of_le {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {v : TowerVoid T m} {ε : {ε : ℝ // r ≤ ε}} (h : ε ≤ v.scale) :
    v.IsAliveAt ε ↔ ∃ x : (towerHomologyFunctor T m).obj ε,
      ((towerHomologyFunctor T m).map (homOfLE h)) x = v.cls := by
  rw [isAliveAt_def]
  refine ⟨?_, fun hx ↦ Or.inl ⟨h, hx⟩⟩
  rintro (⟨h', hx⟩ | ⟨h', _⟩)
  · exact hx
  · obtain rfl : ε = v.scale := le_antisymm h h'
    exact ⟨v.cls, by
      change ((towerHomologyFunctor T m).map (𝟙 v.scale)) v.cls = v.cls
      rw [(towerHomologyFunctor T m).map_id v.scale]; rfl⟩

theorem isAliveAt_iff_of_ge {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {v : TowerVoid T m} {ε : {ε : ℝ // r ≤ ε}} (h : v.scale ≤ ε) :
    v.IsAliveAt ε ↔ ((towerHomologyFunctor T m).map (homOfLE h)) v.cls ≠ 0 := by
  rw [isAliveAt_def]
  refine ⟨?_, fun hnz ↦ Or.inr ⟨h, hnz⟩⟩
  rintro (⟨h', x, hx⟩ | ⟨h', hnz⟩)
  · obtain rfl : ε = v.scale := le_antisymm h' h
    change ((towerHomologyFunctor T m).map (𝟙 v.scale)) v.cls ≠ 0
    rw [(towerHomologyFunctor T m).map_id v.scale]
    exact v.ne_zero
  · exact hnz

theorem isAliveAt_self {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ} (v : TowerVoid T m) :
    v.IsAliveAt v.scale := by
  refine (isAliveAt_iff_of_ge (le_refl v.scale)).mpr ?_
  change ((towerHomologyFunctor T m).map (𝟙 v.scale)) v.cls ≠ 0
  rw [(towerHomologyFunctor T m).map_id v.scale]
  exact v.ne_zero

/-- `v` genuinely originates at `v.scale`: no strictly earlier scale `ε' < v.scale` maps any
homology class onto `v.cls`. -/
def IsBornAt {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ} (v : TowerVoid T m) : Prop :=
  ∀ (ε' : {ε : ℝ // r ≤ ε}) (h : ε' < v.scale),
    ∀ x : (towerHomologyFunctor T m).obj ε',
      ((towerHomologyFunctor T m).map (homOfLE h.le)) x ≠ v.cls

theorem isBornAt_def {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ} (v : TowerVoid T m) :
    v.IsBornAt =
      (∀ (ε' : {ε : ℝ // r ≤ ε}) (h : ε' < v.scale),
        ∀ x : (towerHomologyFunctor T m).obj ε',
          ((towerHomologyFunctor T m).map (homOfLE h.le)) x ≠ v.cls) := by
  rfl

/-- Scales in a finite grid `E` at which the persistent void `v` is alive. -/
noncomputable def aliveScales {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) : Finset ℝ := by
  classical
  exact (E.filter fun ε ↦ v.IsAliveAt ε).image Subtype.val

theorem mem_aliveScales_iff {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} {v : TowerVoid T m} {x : ℝ} :
    x ∈ v.aliveScales E ↔ ∃ ε ∈ E, v.IsAliveAt ε ∧ ε.1 = x := by
  classical
  rw [aliveScales, Finset.mem_image]
  constructor
  · rintro ⟨ε, hε, rfl⟩
    rw [Finset.mem_filter] at hε
    exact ⟨ε, hε.1, hε.2, rfl⟩
  · rintro ⟨ε, hε, halive, rfl⟩
    exact ⟨ε, Finset.mem_filter.mpr ⟨hε, halive⟩, rfl⟩

theorem scale_mem_aliveScales {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} {v : TowerVoid T m} (hv : v.scale ∈ E) :
    v.scale.1 ∈ v.aliveScales E :=
  mem_aliveScales_iff.mpr ⟨v.scale, hv, v.isAliveAt_self, rfl⟩

theorem aliveScales_nonempty {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} {v : TowerVoid T m} (hv : v.scale ∈ E) :
    (v.aliveScales E).Nonempty :=
  ⟨v.scale.1, v.scale_mem_aliveScales hv⟩

/-- A persistent void has a convex (interval) lifespan inside any scale grid `E`: if it is alive
at `ε₁` and `ε₃` with `ε₁ ≤ ε₂ ≤ ε₃` and `ε₂ ∈ E`, then it is alive at `ε₂`. -/
theorem aliveScales_convex_in_grid {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} {v : TowerVoid T m} {ε₁ ε₂ ε₃ : {ε : ℝ // r ≤ ε}}
    (hε₂ : ε₂ ∈ E) (h₁₂ : ε₁ ≤ ε₂) (h₂₃ : ε₂ ≤ ε₃)
    (h₁_alive : ε₁.1 ∈ v.aliveScales E) (h₃_alive : ε₃.1 ∈ v.aliveScales E) :
    ε₂.1 ∈ v.aliveScales E := by
  obtain ⟨ε₁', _, h₁', hval₁⟩ := mem_aliveScales_iff.mp h₁_alive
  obtain rfl : ε₁' = ε₁ := Subtype.ext hval₁
  obtain ⟨ε₃', _, h₃', hval₃⟩ := mem_aliveScales_iff.mp h₃_alive
  obtain rfl : ε₃' = ε₃ := Subtype.ext hval₃
  refine mem_aliveScales_iff.mpr ⟨ε₂, hε₂, ?_, rfl⟩
  rcases le_total ε₂ v.scale with h₂s | hs₂
  · rw [isAliveAt_iff_of_le h₂s]
    obtain ⟨x₁, hx₁⟩ := (isAliveAt_iff_of_le (h₁₂.trans h₂s)).mp h₁'
    refine ⟨((towerHomologyFunctor T m).map (homOfLE h₁₂)) x₁, ?_⟩
    have hfac : homOfLE h₁₂ ≫ homOfLE h₂s = homOfLE (h₁₂.trans h₂s) := rfl
    change (((towerHomologyFunctor T m).map (homOfLE h₁₂) ≫
      (towerHomologyFunctor T m).map (homOfLE h₂s))) x₁ = v.cls
    rw [← (towerHomologyFunctor T m).map_comp, hfac, hx₁]
  · rw [isAliveAt_iff_of_ge hs₂]
    have h₃nz := (isAliveAt_iff_of_ge (hs₂.trans h₂₃)).mp h₃'
    intro hzero
    apply h₃nz
    have hfac : homOfLE hs₂ ≫ homOfLE h₂₃ = homOfLE (hs₂.trans h₂₃) := rfl
    rw [← hfac, (towerHomologyFunctor T m).map_comp]
    change ((towerHomologyFunctor T m).map (homOfLE h₂₃))
      (((towerHomologyFunctor T m).map (homOfLE hs₂)) v.cls) = 0
    rw [hzero, map_zero]

/-- Birth scale `birth(v)` over the grid `E`. -/
noncomputable def birth {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) : ℝ :=
  featureBirth (v.aliveScales E) (v.aliveScales_nonempty hv)

theorem birth_def {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.birth E hv = featureBirth (v.aliveScales E) (v.aliveScales_nonempty hv) := by rfl

/-- Death scale `death(v)` over the grid `E`. -/
noncomputable def death {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) : ℝ :=
  featureDeath (v.aliveScales E) (v.aliveScales_nonempty hv)

theorem death_def {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.death E hv = featureDeath (v.aliveScales E) (v.aliveScales_nonempty hv) := by rfl

/-- Lifespan `death(v) - birth(v)` over the grid `E`. -/
noncomputable def lifespan {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) : ℝ :=
  featureLifespan (v.aliveScales E) (v.aliveScales_nonempty hv)

theorem lifespan_def {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.lifespan E hv = featureLifespan (v.aliveScales E) (v.aliveScales_nonempty hv) := by rfl

theorem birth_le_scale {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.birth E hv ≤ v.scale.1 :=
  featureBirth_le _ _ (v.scale_mem_aliveScales hv)

theorem scale_le_death {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.scale.1 ≤ v.death E hv :=
  le_featureDeath _ _ (v.scale_mem_aliveScales hv)

theorem birth_le_death {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.birth E hv ≤ v.death E hv :=
  featureBirth_le_featureDeath _ _

theorem lifespan_nonneg {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    0 ≤ v.lifespan E hv :=
  featureLifespan_nonneg _ _

/-- `v.birth E hv` equals the observation scale `v.scale.1` if and only if no strictly earlier
scale in `E` maps a homology class onto `v.cls`. -/
theorem birth_eq_scale_iff {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) :
    v.birth E hv = v.scale.1 ↔
      ∀ ε' ∈ E, ∀ (h : ε' < v.scale) (x : (towerHomologyFunctor T m).obj ε'),
        ((towerHomologyFunctor T m).map (homOfLE h.le)) x ≠ v.cls := by
  constructor
  · intro heq ε' hε' hlt x hx
    have halive : ε'.1 ∈ v.aliveScales E :=
      mem_aliveScales_iff.mpr ⟨ε', hε', (isAliveAt_iff_of_le hlt.le).mpr ⟨x, hx⟩, rfl⟩
    have hle : v.birth E hv ≤ ε'.1 := featureBirth_le _ _ halive
    have hltR : ε'.1 < v.scale.1 := hlt
    linarith
  · intro hnone
    refine le_antisymm (v.birth_le_scale E hv) ?_
    obtain ⟨ε', hε', halive, hval⟩ :=
      mem_aliveScales_iff.mp (featureBirth_mem _ (v.aliveScales_nonempty hv))
    rw [birth, ← hval]
    by_contra hnot
    have hlt : ε' < v.scale := lt_of_not_ge hnot
    obtain ⟨x, hx⟩ := (isAliveAt_iff_of_le hlt.le).mp halive
    exact hnone ε' hε' hlt x hx

/-- Whenever `v` originates at `v.scale` (`v.IsBornAt`), `v.birth E hv` equals `v.scale.1`. -/
theorem birth_eq_scale_of_isBornAt {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    (E : Finset {ε : ℝ // r ≤ ε}) (v : TowerVoid T m) (hv : v.scale ∈ E) (hborn : v.IsBornAt) :
    v.birth E hv = v.scale.1 :=
  (v.birth_eq_scale_iff E hv).mpr fun ε' _ h x ↦ hborn ε' h x

theorem nontrivial_of_isAliveAt {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {v : TowerVoid T m} {ε : {ε : ℝ // r ≤ ε}} (halive : v.IsAliveAt ε) :
    Nontrivial ((towerHomologyFunctor T m).obj ε) := by
  rcases le_total ε v.scale with hle | hge
  · obtain ⟨x, hx⟩ := (isAliveAt_iff_of_le hle).mp halive
    refine ⟨⟨x, 0, fun hzero ↦ v.ne_zero ?_⟩⟩
    rw [← hx, hzero, map_zero]
  · refine ⟨⟨((towerHomologyFunctor T m).map (homOfLE hge)) v.cls, 0,
      (isAliveAt_iff_of_ge hge).mp halive⟩⟩

/-- Every finite-complex scale at which `v` is alive contributes at least `1` to `towerBetti`. -/
theorem one_le_towerBetti_of_isAliveAt {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {v : TowerVoid T m} {ε : {ε : ℝ // r ≤ ε}} (halive : v.IsAliveAt ε)
    (hfin : (T.obj ε).complex.faces.Finite) :
    1 ≤ towerBetti T m ε := by
  have : FiniteDimensional (ZMod 2) ((towerHomologyFunctor T m).obj ε) := by
    rw [towerHomologyFunctor_obj]
    exact PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite hfin m
  have : Nontrivial ((towerHomologyFunctor T m).obj ε) := v.nontrivial_of_isAliveAt halive
  rw [towerBetti_def]
  exact Module.finrank_pos

/-- Every grid scale in `v.aliveScales E` with finite faces has `1 ≤ towerBetti T m ε`. -/
theorem one_le_towerBetti_of_mem_aliveScales {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} {v : TowerVoid T m} {ε : {ε : ℝ // r ≤ ε}}
    (hmem : ε.1 ∈ v.aliveScales E) (hfin : (T.obj ε).complex.faces.Finite) :
    1 ≤ towerBetti T m ε := by
  obtain ⟨ε', _, halive, hval⟩ := mem_aliveScales_iff.mp hmem
  obtain rfl : ε' = ε := Subtype.ext hval
  exact v.one_le_towerBetti_of_isAliveAt halive hfin

/-- Every grid scale at which a `multiscaleMapper` void `v` is alive with finite Mapper faces
satisfies `1 ≤ multiscaleMapperBetti f T m ε`. -/
theorem one_le_multiscaleMapperBetti_of_mem_aliveScales {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] {f : X → Z} {T : CoverTower.{w, v} (Set.range f) r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} {v : TowerVoid (multiscaleMapper f T) m}
    {ε : {ε : ℝ // r ≤ ε}} (hmem : ε.1 ∈ v.aliveScales E)
    (hfin : (mapper f (T.obj ε).sets).faces.Finite) :
    1 ≤ multiscaleMapperBetti f T m ε := by
  rw [multiscaleMapperBetti_def]
  refine v.one_le_towerBetti_of_mem_aliveScales hmem ?_
  rw [multiscaleMapper_complex_eq_mapper]
  exact hfin

/-- Any grid scale `ε` lying in the interval `[v.birth E hv, v.death E hv]` belongs to
`v.aliveScales E`. -/
theorem mem_aliveScales_of_birth_le_le_death {r : ℝ} {T : SimplicialComplexTower.{v} r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} (v : TowerVoid T m) (hv : v.scale ∈ E)
    {ε : {ε : ℝ // r ≤ ε}} (hε : ε ∈ E) (hb : v.birth E hv ≤ ε.1) (hd : ε.1 ≤ v.death E hv) :
    ε.1 ∈ v.aliveScales E := by
  have hne := v.aliveScales_nonempty hv
  obtain ⟨ε₁, _, _, hval₁⟩ := mem_aliveScales_iff.mp (featureBirth_mem (v.aliveScales E) hne)
  obtain ⟨ε₃, _, _, hval₃⟩ := mem_aliveScales_iff.mp (featureDeath_mem (v.aliveScales E) hne)
  have h₁_mem : ε₁.1 ∈ v.aliveScales E := hval₁ ▸ featureBirth_mem (v.aliveScales E) hne
  have h₃_mem : ε₃.1 ∈ v.aliveScales E := hval₃ ▸ featureDeath_mem (v.aliveScales E) hne
  rw [birth_def] at hb
  rw [death_def] at hd
  have h₁₂ : ε₁ ≤ ε := Subtype.mk_le_mk.mpr (by rw [hval₁]; exact hb)
  have h₂₃ : ε ≤ ε₃ := Subtype.mk_le_mk.mpr (by rw [hval₃]; exact hd)
  exact v.aliveScales_convex_in_grid hε h₁₂ h₂₃ h₁_mem h₃_mem

end TowerVoid

/-- Frequency count `φ_m(k) = |{ε ∈ E | β(ε) = k}|` of a Betti value `k` across a finite scale
grid `E`. -/
def bettiFrequency {ι : Type*} (E : Finset ι) (β : ι → ℕ) (k : ℕ) : ℕ :=
  (E.filter fun ε ↦ β ε = k).card

theorem bettiFrequency_def {ι : Type*} (E : Finset ι) (β : ι → ℕ) (k : ℕ) :
    bettiFrequency E β k = (E.filter fun ε ↦ β ε = k).card := by rfl

@[simp] theorem bettiFrequency_eq_zero_iff {ι : Type*} {E : Finset ι} {β : ι → ℕ} {k : ℕ} :
    bettiFrequency E β k = 0 ↔ k ∉ E.image β := by
  rw [bettiFrequency_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_image]
  push Not
  rfl

theorem bettiFrequency_pos_iff {ι : Type*} {E : Finset ι} {β : ι → ℕ} {k : ℕ} :
    0 < bettiFrequency E β k ↔ k ∈ E.image β := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bettiFrequency_eq_zero_iff, Classical.not_not]

/-- The frequencies `φ_m(k)` over all observed Betti values partition the scale grid `E`. -/
theorem sum_bettiFrequency_eq_card {ι : Type*} (E : Finset ι) (β : ι → ℕ) :
    ∑ k ∈ E.image β, bettiFrequency E β k = E.card := by
  classical
  simp_rw [bettiFrequency_def]
  exact (Finset.card_eq_sum_card_image β E).symm

/-- On any nonempty finite scale grid `E`, the frequency function `φ_m` attains a global maximum
at an observed Betti count `k ∈ E.image β`. -/
theorem exists_persistentBetti_maximizer {ι : Type*} {E : Finset ι} (β : ι → ℕ)
    (hE : E.Nonempty) :
    ∃ k ∈ E.image β, ∀ m : ℕ, bettiFrequency E β m ≤ bettiFrequency E β k := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (E.image β) (bettiFrequency E β) (hE.image β)
  refine ⟨k, hk, fun m ↦ ?_⟩
  by_cases hm : m ∈ E.image β
  · exact hmax m hm
  · rw [bettiFrequency_eq_zero_iff.mpr hm]
    exact Nat.zero_le _

/-- When `β` takes a constant value `c` across a nonempty scale grid `E`, `c` is the unique global
maximizer of `bettiFrequency E β`. -/
theorem persistentBetti_eq_of_const {ι : Type*} {E : Finset ι} {β : ι → ℕ} (hE : E.Nonempty)
    {c : ℕ} (hconst : ∀ ε ∈ E, β ε = c) (m : ℕ) :
    (∀ n : ℕ, bettiFrequency E β n ≤ bettiFrequency E β m) ↔ m = c := by
  have hc_card : bettiFrequency E β c = E.card := by
    rw [bettiFrequency_def, Finset.filter_true_of_mem hconst]
  have hm_ne : ∀ k : ℕ, k ≠ c → bettiFrequency E β k = 0 := fun k hk ↦ by
    refine bettiFrequency_eq_zero_iff.mpr ?_
    rw [Finset.mem_image]
    rintro ⟨ε, hε, rfl⟩
    exact hk (hconst ε hε)
  constructor
  · intro hmax
    by_contra hne
    have hle := hmax c
    rw [hc_card, hm_ne m hne] at hle
    exact absurd hE.card_pos (not_lt_of_ge hle)
  · rintro rfl n
    by_cases hn : n = m
    · rw [hn]
    · rw [hm_ne n hn, hc_card]
      exact Nat.zero_le _

/-- Frequency `φ_m(k)` of Betti number `k` for a simplicial tower `T` over finite grid `E`. -/
noncomputable def towerBettiFrequency {r : ℝ} (T : SimplicialComplexTower.{v} r)
    (E : Finset {ε : ℝ // r ≤ ε}) (m k : ℕ) : ℕ :=
  bettiFrequency E (towerBetti T m) k

theorem towerBettiFrequency_def {r : ℝ} (T : SimplicialComplexTower.{v} r)
    (E : Finset {ε : ℝ // r ≤ ε}) (m k : ℕ) :
    towerBettiFrequency T E m k = bettiFrequency E (towerBetti T m) k := by rfl

/-- `k` is a persistent Betti mode `arg max φ_m` of `T` on grid `E` (attained and maximizing). -/
def IsPersistentBetti {r : ℝ} (T : SimplicialComplexTower.{v} r)
    (E : Finset {ε : ℝ // r ≤ ε}) (m k : ℕ) : Prop :=
  (∃ ε ∈ E, towerBetti T m ε = k) ∧
    ∀ n : ℕ, towerBettiFrequency T E m n ≤ towerBettiFrequency T E m k

theorem isPersistentBetti_def {r : ℝ} (T : SimplicialComplexTower.{v} r)
    (E : Finset {ε : ℝ // r ≤ ε}) (m k : ℕ) :
    IsPersistentBetti T E m k =
      ((∃ ε ∈ E, towerBetti T m ε = k) ∧
        ∀ n : ℕ, towerBettiFrequency T E m n ≤ towerBettiFrequency T E m k) := by rfl

theorem isPersistentBetti_iff_nonempty {r : ℝ} {T : SimplicialComplexTower.{v} r}
    {E : Finset {ε : ℝ // r ≤ ε}} {m k : ℕ} :
    IsPersistentBetti T E m k ↔
      E.Nonempty ∧ ∀ n : ℕ, towerBettiFrequency T E m n ≤ towerBettiFrequency T E m k := by
  refine ⟨fun ⟨⟨ε, hε, _⟩, hmax⟩ ↦ ⟨⟨ε, hε⟩, hmax⟩, fun ⟨⟨ε₀, hε₀⟩, hmax⟩ ↦ ⟨?_, hmax⟩⟩
  by_contra hnone
  push Not at hnone
  have hk0 : towerBettiFrequency T E m k = 0 := by
    rw [towerBettiFrequency_def, bettiFrequency_eq_zero_iff, Finset.mem_image]
    rintro ⟨ε, hε, rfl⟩
    exact hnone ε hε rfl
  have hpos : 0 < towerBettiFrequency T E m (towerBetti T m ε₀) := by
    rw [towerBettiFrequency_def, bettiFrequency_pos_iff]
    exact Finset.mem_image_of_mem _ hε₀
  exact absurd (hmax (towerBetti T m ε₀)) (by omega)

/-- Frequency `φ_m(k)` of Betti number `k` for `multiscaleMapper f T` over finite grid `E`. -/
noncomputable def multiscaleMapperBettiFrequency {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r)
    (E : Finset {ε : ℝ // r ≤ ε}) (m k : ℕ) : ℕ :=
  towerBettiFrequency (multiscaleMapper f T) E m k

theorem multiscaleMapperBettiFrequency_def {r : ℝ} {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (E : Finset {ε : ℝ // r ≤ ε})
    (m k : ℕ) :
    multiscaleMapperBettiFrequency f T E m k =
      towerBettiFrequency (multiscaleMapper f T) E m k := by rfl

/-- Persistent Betti mode predicate `β_m = arg max φ_m` for `multiscaleMapper f T`. -/
def IsPersistentMultiscaleBetti {r : ℝ} {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (E : Finset {ε : ℝ // r ≤ ε})
    (m k : ℕ) : Prop :=
  IsPersistentBetti (multiscaleMapper f T) E m k

theorem isPersistentMultiscaleBetti_def {r : ℝ} {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) (E : Finset {ε : ℝ // r ≤ ε})
    (m k : ℕ) :
    IsPersistentMultiscaleBetti f T E m k = IsPersistentBetti (multiscaleMapper f T) E m k := by rfl

theorem exists_persistentMultiscaleBetti_maximizer {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r)
    {E : Finset {ε : ℝ // r ≤ ε}} (hE : E.Nonempty) (m : ℕ) :
    ∃ k : ℕ, IsPersistentMultiscaleBetti f T E m k := by
  obtain ⟨k, hk, hmax⟩ := exists_persistentBetti_maximizer (towerBetti (multiscaleMapper f T) m) hE
  obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨_, ⟨ε, hε, rfl⟩, hmax⟩

theorem persistentMultiscaleBetti_eq_of_const {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r)
    {E : Finset {ε : ℝ // r ≤ ε}} (hE : E.Nonempty) {m c : ℕ}
    (hconst : ∀ ε ∈ E, multiscaleMapperBetti f T m ε = c) (k : ℕ) :
    IsPersistentMultiscaleBetti f T E m k ↔ k = c := by
  have hconst' : ∀ ε ∈ E, towerBetti (multiscaleMapper f T) m ε = c := fun ε hε ↦ by
    simpa [multiscaleMapperBetti_def] using hconst ε hε
  rw [isPersistentMultiscaleBetti_def, isPersistentBetti_iff_nonempty]
  simp_rw [towerBettiFrequency_def]
  refine ⟨fun ⟨_, hmax⟩ ↦ (persistentBetti_eq_of_const hE hconst' k).mp hmax, ?_⟩
  rintro rfl
  exact ⟨hE, (persistentBetti_eq_of_const hE hconst' k).mpr rfl⟩

/-- At most `E.card - (v.aliveScales E).card` grid scales can have `towerBetti T m ε = 0`. -/
theorem towerBettiFrequency_zero_le_card_sub_aliveScales {r : ℝ}
    {T : SimplicialComplexTower.{v} r} {m : ℕ} {E : Finset {ε : ℝ // r ≤ ε}}
    (v : TowerVoid T m) (hfin : ∀ ε ∈ E, (T.obj ε).complex.faces.Finite) :
    towerBettiFrequency T E m 0 ≤ E.card - (v.aliveScales E).card := by
  classical
  have halive_eq : (v.aliveScales E).card = (E.filter fun ε ↦ v.IsAliveAt ε).card := by
    rw [TowerVoid.aliveScales]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hsplit : (E.filter fun ε ↦ v.IsAliveAt ε).card +
      (E.filter fun ε ↦ ¬ v.IsAliveAt ε).card = E.card :=
    Finset.card_filter_add_card_filter_not (fun ε ↦ v.IsAliveAt ε)
  have hsub_le : (E.filter fun ε ↦ towerBetti T m ε = 0).card ≤
      (E.filter fun ε ↦ ¬ v.IsAliveAt ε).card := by
    refine Finset.card_le_card fun ε hε ↦ ?_
    rw [Finset.mem_filter] at hε ⊢
    refine ⟨hε.1, fun halive ↦ ?_⟩
    have h1 := v.one_le_towerBetti_of_isAliveAt halive (hfin ε hε.1)
    omega
  rw [towerBettiFrequency_def, bettiFrequency_def]
  omega

/-- Any Betti count `k` occurring strictly more often than the scales outside `v.aliveScales E`
must satisfy `1 ≤ k`. -/
theorem one_le_of_towerBettiFrequency_gt_card_sub_aliveScales {r : ℝ}
    {T : SimplicialComplexTower.{v} r} {m : ℕ} {E : Finset {ε : ℝ // r ≤ ε}}
    (v : TowerVoid T m) (hfin : ∀ ε ∈ E, (T.obj ε).complex.faces.Finite) {k : ℕ}
    (hgt : E.card - (v.aliveScales E).card < towerBettiFrequency T E m k) : 1 ≤ k := by
  classical
  have halive_eq : (v.aliveScales E).card = (E.filter fun ε ↦ v.IsAliveAt ε).card := by
    rw [TowerVoid.aliveScales]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hsplit : (E.filter fun ε ↦ v.IsAliveAt ε).card +
      (E.filter fun ε ↦ ¬ v.IsAliveAt ε).card = E.card :=
    Finset.card_filter_add_card_filter_not (fun ε ↦ v.IsAliveAt ε)
  have hlt : (E.filter fun ε ↦ ¬ v.IsAliveAt ε).card <
      (E.filter fun ε ↦ towerBetti T m ε = k).card := by
    rw [towerBettiFrequency_def, bettiFrequency_def] at hgt
    omega
  have hnot_sub : ¬ ((E.filter fun ε ↦ towerBetti T m ε = k) ⊆
      (E.filter fun ε ↦ ¬ v.IsAliveAt ε)) := fun hsub ↦
    Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨ε, hεk, hεnot⟩ := hnot_sub
  rw [Finset.mem_filter] at hεk hεnot
  have halive : v.IsAliveAt ε := Classical.not_not.mp fun hna ↦ hεnot ⟨hεk.1, hna⟩
  have h1 := v.one_le_towerBetti_of_isAliveAt halive (hfin ε hεk.1)
  omega

/-- If a persistent void `v` spans every scale of `E` within `[v.birth E hv, v.death E hv]`, then
every persistent Betti mode `k` on `E` satisfies `1 ≤ k`. -/
theorem one_le_of_isPersistentBetti_of_birth_death {r : ℝ}
    {T : SimplicialComplexTower.{v} r} {m : ℕ} {E : Finset {ε : ℝ // r ≤ ε}}
    (v : TowerVoid T m) (hv : v.scale ∈ E)
    (hspan : ∀ ε ∈ E, v.birth E hv ≤ ε.1 ∧ ε.1 ≤ v.death E hv)
    (hfin : ∀ ε ∈ E, (T.obj ε).complex.faces.Finite) {k : ℕ}
    (hpers : IsPersistentBetti T E m k) : 1 ≤ k := by
  obtain ⟨ε, hε, rfl⟩ := hpers.1
  have hmem := v.mem_aliveScales_of_birth_le_le_death hv hε (hspan ε hε).1 (hspan ε hε).2
  exact v.one_le_towerBetti_of_mem_aliveScales hmem (hfin ε hε)

/-- Multiscale Mapper specialization of `one_le_of_isPersistentBetti_of_birth_death`. -/
theorem one_le_of_isPersistentMultiscaleBetti_of_birth_death {r : ℝ} {X : Type u} {Z : Type w}
    [TopologicalSpace X] {f : X → Z} {T : CoverTower.{w, v} (Set.range f) r} {m : ℕ}
    {E : Finset {ε : ℝ // r ≤ ε}} (v : TowerVoid (multiscaleMapper f T) m) (hv : v.scale ∈ E)
    (hspan : ∀ ε ∈ E, v.birth E hv ≤ ε.1 ∧ ε.1 ≤ v.death E hv)
    (hfin : ∀ ε ∈ E, (mapper f (T.obj ε).sets).faces.Finite) {k : ℕ}
    (hpers : IsPersistentMultiscaleBetti f T E m k) : 1 ≤ k :=
  one_le_of_isPersistentBetti_of_birth_death v hv hspan
    (fun ε hε ↦ by rw [multiscaleMapper_complex_eq_mapper]; exact hfin ε hε) hpers

end PersistenceAndRefinement

/-! ### Non-vacuous birth-death and earlier-scale witness on a simplicial tower -/

section WitnessBirthDeathTower

open CategoryTheory

/-- A 3-stage 2-vertex simplicial complex family: empty (`⊥`) for `ε < 1`, two isolated vertices
for `1 ≤ ε < 2`, and the filled edge (`⊤`) for `2 ≤ ε`. -/
@[expose] noncomputable def witnessMergeComplex (ε : ℝ) : PreAbstractSimplicialComplex Bool :=
  if ε < 1 then ⊥
  else if ε < 2 then
    { faces := {σ : Finset Bool | σ.Nonempty ∧ σ.card ≤ 1}
      isRelLowerSet_faces := fun {_} ⟨hne, hcard⟩ ↦
        ⟨hne, fun _ hτ hτne ↦ ⟨hτne, (Finset.card_le_card hτ).trans hcard⟩⟩ }
  else ⊤

private theorem witnessMergeComplex_of_lt_one {ε : ℝ} (h : ε < 1) :
    witnessMergeComplex ε = ⊥ := by
  rw [witnessMergeComplex, ite_eq_left h]

private theorem witnessMergeComplex_of_one_le_lt_two {ε : ℝ} (h₁ : 1 ≤ ε) (h₂ : ε < 2) :
    witnessMergeComplex ε =
      { faces := {σ : Finset Bool | σ.Nonempty ∧ σ.card ≤ 1}
        isRelLowerSet_faces := fun {_} ⟨hne, hcard⟩ ↦
          ⟨hne, fun _ hτ hτne ↦ ⟨hτne, (Finset.card_le_card hτ).trans hcard⟩⟩ } := by
  rw [witnessMergeComplex, ite_eq_right (not_lt.mpr h₁), ite_eq_left h₂]

private theorem witnessMergeComplex_of_two_le {ε : ℝ} (h : 2 ≤ ε) :
    witnessMergeComplex ε = ⊤ := by
  have h1 : ¬ (ε < 1) := by linarith
  have h2 : ¬ (ε < 2) := not_lt.mpr h
  rw [witnessMergeComplex, ite_eq_right h1, ite_eq_right h2]

theorem witnessMergeComplex_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    witnessMergeComplex ε₁ ≤ witnessMergeComplex ε₂ := by
  intro σ hσ
  by_cases h1 : ε₁ < 1
  · rw [witnessMergeComplex_of_lt_one h1] at hσ
    exact False.elim hσ
  · by_cases h2 : ε₁ < 2
    · rw [witnessMergeComplex_of_one_le_lt_two (not_lt.mp h1) h2] at hσ
      by_cases h3 : ε₂ < 2
      · rw [witnessMergeComplex_of_one_le_lt_two (by linarith) h3]
        exact hσ
      · rw [witnessMergeComplex_of_two_le (not_lt.mp h3)]
        exact hσ.1
    · rw [witnessMergeComplex_of_two_le (not_lt.mp h2)] at hσ
      rw [witnessMergeComplex_of_two_le (by linarith)]
      exact hσ

/-- A 3-stage 2-vertex simplicial tower (`⊥` for `ε < 1`, two isolated vertices for `1 ≤ ε < 2`,
and the filled edge for `2 ≤ ε`). -/
@[expose] noncomputable def witnessMergeTower : SimplicialComplexTower.{0} 0 where
  obj ε := { Vertex := Bool, decEq := inferInstance, complex := witnessMergeComplex ε.1 }
  map h := PreAbstractSimplicialComplex.SimplicialMap.inclusion (witnessMergeComplex_mono h)
  map_id _ := DFunLike.ext _ _ fun _ ↦ by
    rw [SimplicialComplexHom.id_apply, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
  map_comp _ _ := DFunLike.ext _ _ fun _ ↦ by
    rw [SimplicialComplexHom.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply,
      PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply,
      PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]

private noncomputable def zmodTwoHomologyZeroMk {V : Type u} (K : PreAbstractSimplicialComplex V)
    (c : K.ZModTwoChain 0) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V 0).obj K :=
  K.zmodTwoChainComplex.isoHomologyι₀.inv (K.zmodTwoChainComplex.pOpcycles 0 c)

private theorem zmodTwoHomologyZeroMk_eq_zero_iff {V : Type u}
    (K : PreAbstractSimplicialComplex V) (c : K.ZModTwoChain 0) :
    zmodTwoHomologyZeroMk K c = 0 ↔ c ∈ LinearMap.range (K.zmodTwoBoundary 0) := by
  let S := K.zmodTwoChainComplex.sc 0
  let e := K.zmodTwoChainComplex.opcyclesIsoSc'
    ((ComplexShape.down ℕ).prev 0) 0 ((ComplexShape.down ℕ).next 0) rfl rfl
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  have hrange : LinearMap.range S.f.hom = LinearMap.range (K.zmodTwoBoundary 0) := by
    ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      have aux : ∀ (p : ℕ), p = 1 → ∀ y' : K.zmodTwoChainComplex.X p,
          (K.zmodTwoChainComplex.d p 0).hom y' ∈ LinearMap.range (K.zmodTwoBoundary 0) := by
        rintro _ rfl y'; exact ⟨y', rfl⟩
      exact aux _ hprev y
    · rintro ⟨z, rfl⟩
      have aux : ∀ (p : ℕ), p = 1 → ∃ y : K.zmodTwoChainComplex.X p,
          (K.zmodTwoChainComplex.d p 0).hom y = K.zmodTwoBoundary 0 z := by
        rintro _ rfl; exact ⟨z, rfl⟩
      exact aux _ hprev
  have heqv1 : zmodTwoHomologyZeroMk K c = 0 ↔ K.zmodTwoChainComplex.pOpcycles 0 c = 0 := by
    rw [zmodTwoHomologyZeroMk]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (K.zmodTwoChainComplex.isoHomologyι₀.inv ≫
          K.zmodTwoChainComplex.isoHomologyι₀.hom) (K.zmodTwoChainComplex.pOpcycles 0 c) = 0 := by
        rw [CategoryTheory.comp_apply]
        exact (congrArg (fun z ↦ K.zmodTwoChainComplex.isoHomologyι₀.hom z) h).trans
          (map_zero _)
      rwa [Iso.inv_hom_id, CategoryTheory.id_apply] at h1
    · exact (congrArg (fun z ↦ K.zmodTwoChainComplex.isoHomologyι₀.inv z) h).trans (map_zero _)
  have heqv2 : K.zmodTwoChainComplex.pOpcycles 0 c = 0 ↔
      e.hom (K.zmodTwoChainComplex.pOpcycles 0 c) = 0 := by
    refine ⟨fun h ↦ (congrArg (fun z ↦ e.hom z) h).trans (map_zero _), fun h ↦ ?_⟩
    have h1 : (e.hom ≫ e.inv) (K.zmodTwoChainComplex.pOpcycles 0 c) = 0 := by
      rw [CategoryTheory.comp_apply]
      exact (congrArg (fun z ↦ e.inv z) h).trans (map_zero _)
    rwa [Iso.hom_inv_id, CategoryTheory.id_apply] at h1
  let c' : S.X₂ := c
  have hp : e.hom (K.zmodTwoChainComplex.pOpcycles 0 c) = S.pOpcycles c' := by
    change (K.zmodTwoChainComplex.pOpcycles 0 ≫ e.hom) c = S.pOpcycles c'
    rw [HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom]
    rfl
  rw [heqv1, heqv2, hp]
  exact (ShortComplex.moduleCat_pOpcycles_eq_zero_iff S c').trans (by rw [hrange]; rfl)

private theorem simplicialMapZModTwoHomologyMap_zmodTwoHomologyZeroMk {α β : Type u}
    [DecidableEq β] {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) (c : K.ZModTwoChain 0) :
    simplicialMapZModTwoHomologyMap ξ 0 (zmodTwoHomologyZeroMk K c) =
      zmodTwoHomologyZeroMk L (simplicialMapZModTwoChainMap ξ 0 c) := by
  rw [simplicialMapZModTwoHomologyMap_def, zmodTwoHomologyZeroMk, zmodTwoHomologyZeroMk]
  have hnat : (K.zmodTwoChainComplex.pOpcycles 0 ≫ K.zmodTwoChainComplex.isoHomologyι₀.inv ≫
      HomologicalComplex.homologyMap (simplicialMapZModTwoChainComplexMap ξ) 0) c =
    ((simplicialMapZModTwoChainComplexMap ξ).f 0 ≫ L.zmodTwoChainComplex.pOpcycles 0 ≫
      L.zmodTwoChainComplex.isoHomologyι₀.inv) c := by
    rw [ChainComplex.isoHomologyι₀_inv_naturality, ← Category.assoc,
      HomologicalComplex.p_opcyclesMap, Category.assoc]
  simp only [simplicialMapZModTwoChainComplexMap_f] at hnat
  exact hnat

private theorem witnessOne_mem_false :
    ({false} : Finset Bool) ∈ witnessMergeComplex 1 := by
  rw [witnessMergeComplex_of_one_le_lt_two le_rfl (by norm_num)]
  exact ⟨Finset.singleton_nonempty false, by simp⟩

private theorem witnessOne_mem_true :
    ({true} : Finset Bool) ∈ witnessMergeComplex 1 := by
  rw [witnessMergeComplex_of_one_le_lt_two le_rfl (by norm_num)]
  exact ⟨Finset.singleton_nonempty true, by simp⟩

private noncomputable def witnessOneChain : (witnessMergeComplex 1).ZModTwoChain 0 :=
  Finsupp.single ⟨{false}, witnessOne_mem_false, Finset.card_singleton false⟩ 1 +
    Finsupp.single ⟨{true}, witnessOne_mem_true, Finset.card_singleton true⟩ 1

private theorem witnessOneCls_ne_zero :
    zmodTwoHomologyZeroMk (witnessMergeComplex 1) witnessOneChain ≠ 0 := by
  rw [ne_eq, zmodTwoHomologyZeroMk_eq_zero_iff]
  rintro ⟨z, hz⟩
  have h1 : IsEmpty ((witnessMergeComplex 1).Simplex 1) := by
    refine ⟨fun σ ↦ ?_⟩
    have hcard := σ.2.2
    have hle : σ.1.card ≤ 1 :=
      ((SetLike.ext_iff.mp (witnessMergeComplex_of_one_le_lt_two le_rfl (by norm_num)) σ.1).mp
        σ.2.1).2
    omega
  have hz0 : z = 0 := Subsingleton.elim z 0
  rw [hz0, map_zero] at hz
  have hfalse := congrArg (fun f : (witnessMergeComplex 1).ZModTwoChain 0 ↦
    f ⟨{false}, witnessOne_mem_false, Finset.card_singleton false⟩) hz
  simp [witnessOneChain] at hfalse

/-- The nontrivial `0`-homology class `[false] + [true]` at scale `1` in `witnessMergeTower`. -/
noncomputable def witnessOneHomologyCls :
    (towerHomologyFunctor witnessMergeTower 0).obj ⟨1, by norm_num⟩ :=
  zmodTwoHomologyZeroMk (witnessMergeComplex 1) witnessOneChain

private theorem witnessOneHomologyCls_def :
    witnessOneHomologyCls = zmodTwoHomologyZeroMk (witnessMergeComplex 1) witnessOneChain := by
  rfl

theorem witnessOneHomologyCls_ne_zero : witnessOneHomologyCls ≠ 0 := by
  rw [witnessOneHomologyCls_def]
  exact witnessOneCls_ne_zero

theorem witnessMergeTower_map_one_threeHalves :
    ((towerHomologyFunctor witnessMergeTower 0).map
        (homOfLE (Subtype.mk_le_mk.mpr (by norm_num) :
          (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨3 / 2, by norm_num⟩)))
      witnessOneHomologyCls ≠ 0 := by
  have hmap := simplicialMapZModTwoHomologyMap_zmodTwoHomologyZeroMk
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 3 / 2)))
    witnessOneChain
  rw [witnessOneHomologyCls_def]
  change simplicialMapZModTwoHomologyMap
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 3 / 2))) 0
      (zmodTwoHomologyZeroMk (witnessMergeComplex 1) witnessOneChain) ≠ 0
  rw [hmap, ne_eq, zmodTwoHomologyZeroMk_eq_zero_iff]
  rintro ⟨z, hz⟩
  have h1 : IsEmpty ((witnessMergeComplex (3 / 2)).Simplex 1) := by
    refine ⟨fun σ ↦ ?_⟩
    have hcard := σ.2.2
    have hle : σ.1.card ≤ 1 :=
      ((SetLike.ext_iff.mp
        (witnessMergeComplex_of_one_le_lt_two (by norm_num) (by norm_num)) σ.1).mp σ.2.1).2
    omega
  have hz0 : z = 0 := Subsingleton.elim z 0
  rw [hz0, map_zero] at hz
  have hne : (⟨{false}, witnessOne_mem_false, Finset.card_singleton false⟩ :
      (witnessMergeComplex 1).Simplex 0) ≠
      ⟨{true}, witnessOne_mem_true, Finset.card_singleton true⟩ := by
    intro h
    exact Bool.false_ne_true (Finset.singleton_injective (congrArg Subtype.val h))
  let vF : (witnessMergeComplex (3 / 2)).Simplex 0 :=
    PreAbstractSimplicialComplex.Simplex.mapOfLE
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 3 / 2))
      ⟨{false}, witnessOne_mem_false, Finset.card_singleton false⟩
  let vT : (witnessMergeComplex (3 / 2)).Simplex 0 :=
    PreAbstractSimplicialComplex.Simplex.mapOfLE
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 3 / 2))
      ⟨{true}, witnessOne_mem_true, Finset.card_singleton true⟩
  have hvFT : vF ≠ vT := fun h ↦
    hne (PreAbstractSimplicialComplex.Simplex.mapOfLE_injective _ h)
  have hsum : simplicialMapZModTwoChainMap (PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 3 / 2))) 0 witnessOneChain =
      Finsupp.single vF 1 + Finsupp.single vT 1 := by
    rw [simplicialMapZModTwoChainMap_inclusion]
    simp [witnessOneChain, vF, vT, map_add, PreAbstractSimplicialComplex.zmodTwoChainMap_single]
  rw [hsum] at hz
  have hfalse := congrArg (fun f : (witnessMergeComplex (3 / 2)).ZModTwoChain 0 ↦ f vF) hz
  simp [hvFT.symm] at hfalse

private theorem witnessMergeTower_map_threeHalves_two :
    ((towerHomologyFunctor witnessMergeTower 0).map
        (homOfLE (Subtype.mk_le_mk.mpr (by norm_num) :
          (⟨3 / 2, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨2, by norm_num⟩)))
      (((towerHomologyFunctor witnessMergeTower 0).map
        (homOfLE (Subtype.mk_le_mk.mpr (by norm_num) :
          (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨3 / 2, by norm_num⟩)))
        witnessOneHomologyCls) = 0 := by
  have h132 : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨3 / 2, by norm_num⟩ :=
    Subtype.mk_le_mk.mpr (by norm_num)
  have h322 : (⟨3 / 2, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨2, by norm_num⟩ :=
    Subtype.mk_le_mk.mpr (by norm_num)
  have h12 : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨2, by norm_num⟩ :=
    Subtype.mk_le_mk.mpr (by norm_num)
  have hcomp : homOfLE h132 ≫ homOfLE h322 = homOfLE h12 := rfl
  change ((towerHomologyFunctor witnessMergeTower 0).map (homOfLE h132) ≫
      (towerHomologyFunctor witnessMergeTower 0).map (homOfLE h322))
    witnessOneHomologyCls = 0
  rw [← (towerHomologyFunctor witnessMergeTower 0).map_comp, hcomp, witnessOneHomologyCls_def]
  have hmap := simplicialMapZModTwoHomologyMap_zmodTwoHomologyZeroMk
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 2)))
    witnessOneChain
  change simplicialMapZModTwoHomologyMap
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 2))) 0
      (zmodTwoHomologyZeroMk (witnessMergeComplex 1) witnessOneChain) = 0
  rw [hmap, zmodTwoHomologyZeroMk_eq_zero_iff]
  have he_mem : ({false, true} : Finset Bool) ∈ witnessMergeComplex 2 := by
    rw [witnessMergeComplex_of_two_le le_rfl]
    exact Finset.insert_nonempty false {true}
  let e : (witnessMergeComplex 2).Simplex 1 :=
    ⟨{false, true}, he_mem, Finset.card_pair Bool.false_ne_true⟩
  refine ⟨Finsupp.single e 1, ?_⟩
  rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul,
    PreAbstractSimplicialComplex.zmodTwoBoundaryCell_def]
  let sa : {x // x ∈ ({false, true} : Finset Bool)} :=
    ⟨false, Finset.mem_insert_self false {true}⟩
  let sb : {x // x ∈ ({false, true} : Finset Bool)} :=
    ⟨true, Finset.mem_insert_of_mem (Finset.mem_singleton_self true)⟩
  have hattach : ({false, true} : Finset Bool).attach = {sa, sb} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp hx).imp Subtype.ext
      (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
  have hsne : sa ≠ sb := fun h ↦ Bool.false_ne_true (congrArg Subtype.val h)
  let vF : (witnessMergeComplex 2).Simplex 0 :=
    PreAbstractSimplicialComplex.Simplex.mapOfLE
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 2))
      ⟨{false}, witnessOne_mem_false, Finset.card_singleton false⟩
  let vT : (witnessMergeComplex 2).Simplex 0 :=
    PreAbstractSimplicialComplex.Simplex.mapOfLE
      (witnessMergeComplex_mono (by norm_num : (1 : ℝ) ≤ 2))
      ⟨{true}, witnessOne_mem_true, Finset.card_singleton true⟩
  have hEa : PreAbstractSimplicialComplex.Simplex.eraseVertex e sa.2 = vT := by
    apply Subtype.ext; ext x
    simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, e, sa, vT,
      PreAbstractSimplicialComplex.Simplex.coe_mapOfLE, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact absurd rfl hx
      · rfl
    · rintro rfl
      exact ⟨Bool.false_ne_true.symm, Or.inr rfl⟩
  have hEb : PreAbstractSimplicialComplex.Simplex.eraseVertex e sb.2 = vF := by
    apply Subtype.ext; ext x
    simp only [PreAbstractSimplicialComplex.Simplex.coe_eraseVertex, e, sb, vF,
      PreAbstractSimplicialComplex.Simplex.coe_mapOfLE, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl
      exact ⟨Bool.false_ne_true, Or.inl rfl⟩
  have hsum : (∑ v ∈ ({false, true} : Finset Bool).attach,
      Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex e v.2) (1 : ZMod 2)) =
      Finsupp.single vF 1 + Finsupp.single vT 1 := by
    change (∑ v ∈ e.1.attach,
      Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex e v.2) (1 : ZMod 2)) = _
    have hattach' : e.1.attach = {sa, sb} := hattach
    rw [hattach', Finset.sum_pair hsne, hEa, hEb, add_comm]
  change (∑ v ∈ e.1.attach,
      Finsupp.single (PreAbstractSimplicialComplex.Simplex.eraseVertex e v.2) (1 : ZMod 2)) = _
  rw [hsum, simplicialMapZModTwoChainMap_inclusion]
  simp [witnessOneChain, vF, vT, map_add, PreAbstractSimplicialComplex.zmodTwoChainMap_single]

/-- Concrete void born at scale `1` in `witnessMergeTower`, merging and dying at scale `2`. -/
@[expose] noncomputable def witnessMergeVoid : TowerVoid witnessMergeTower 0 where
  scale := ⟨1, by norm_num⟩
  cls := witnessOneHomologyCls
  ne_zero := witnessOneHomologyCls_ne_zero

/-- The exact same persistent void observed later at scale `3 / 2` before it dies at scale `2`. -/
@[expose] noncomputable def witnessMergeVoidLate : TowerVoid witnessMergeTower 0 where
  scale := ⟨3 / 2, by norm_num⟩
  cls := ((towerHomologyFunctor witnessMergeTower 0).map
    (homOfLE (Subtype.mk_le_mk.mpr (by norm_num) :
      (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨3 / 2, by norm_num⟩)))
    witnessOneHomologyCls
  ne_zero := witnessMergeTower_map_one_threeHalves

theorem witnessMergeVoid_isBornAt : witnessMergeVoid.IsBornAt := by
  intro ε' hlt x hx
  have hlt1 : ε'.1 < 1 := hlt
  have hSub : Subsingleton ((towerHomologyFunctor witnessMergeTower 0).obj ε') := by
    rw [towerHomologyFunctor_obj]
    change Subsingleton
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor Bool 0).obj (witnessMergeComplex ε'.1))
    rw [witnessMergeComplex_of_lt_one hlt1]
    exact PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_bot Bool 0
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, map_zero] at hx
  exact witnessMergeVoid.ne_zero hx.symm

/-- Nonempty 4-point scale grid `{0, 1, 3 / 2, 2}` witnessing birth (`1`), grid death (`3 / 2`),
and vanishing at (`2`) of `witnessMergeVoid`. -/
noncomputable def witnessMergeGrid : Finset {ε : ℝ // 0 ≤ ε} :=
  {⟨0, le_rfl⟩, ⟨1, by norm_num⟩, ⟨3 / 2, by norm_num⟩, ⟨2, by norm_num⟩}

theorem witnessMergeGrid_def :
    witnessMergeGrid = {⟨0, le_rfl⟩, ⟨1, by norm_num⟩, ⟨3 / 2, by norm_num⟩, ⟨2, by norm_num⟩} := by
  rfl

theorem one_mem_witnessMergeGrid : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ∈ witnessMergeGrid := by
  rw [witnessMergeGrid_def]
  simp

theorem threeHalves_mem_witnessMergeGrid :
    (⟨3 / 2, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ∈ witnessMergeGrid := by
  rw [witnessMergeGrid_def]
  simp

theorem witnessMergeVoid_aliveScales :
    witnessMergeVoid.aliveScales witnessMergeGrid = {1, 3 / 2} := by
  ext x
  rw [TowerVoid.mem_aliveScales_iff]
  constructor
  · rintro ⟨ε, hε, halive, rfl⟩
    rw [witnessMergeGrid_def] at hε
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε
    rcases hε with rfl | rfl | rfl | rfl
    · exfalso
      have hlt : (⟨0, le_rfl⟩ : {ε : ℝ // 0 ≤ ε}) < witnessMergeVoid.scale :=
        Subtype.mk_lt_mk.mpr (by norm_num)
      obtain ⟨y, hy⟩ := (witnessMergeVoid.isAliveAt_iff_of_le hlt.le).mp halive
      exact witnessMergeVoid_isBornAt ⟨0, le_rfl⟩ hlt y hy
    · simp
    · simp
    · exfalso
      have h132 : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨3 / 2, by norm_num⟩ :=
        Subtype.mk_le_mk.mpr (by norm_num)
      have h322 : (⟨3 / 2, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨2, by norm_num⟩ :=
        Subtype.mk_le_mk.mpr (by norm_num)
      have hle : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨2, by norm_num⟩ :=
        Subtype.mk_le_mk.mpr (by norm_num)
      have hnz := (witnessMergeVoid.isAliveAt_iff_of_ge hle).mp halive
      have hcomp : homOfLE h132 ≫ homOfLE h322 = homOfLE hle := rfl
      apply hnz
      change ((towerHomologyFunctor witnessMergeTower 0).map (homOfLE hle))
        witnessOneHomologyCls = 0
      rw [← hcomp, (towerHomologyFunctor witnessMergeTower 0).map_comp]
      exact witnessMergeTower_map_threeHalves_two
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨1, by norm_num⟩, one_mem_witnessMergeGrid, witnessMergeVoid.isAliveAt_self, rfl⟩
    · refine ⟨⟨3 / 2, by norm_num⟩, threeHalves_mem_witnessMergeGrid, ?_, rfl⟩
      have hle : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ ⟨3 / 2, by norm_num⟩ :=
        Subtype.mk_le_mk.mpr (by norm_num)
      exact (witnessMergeVoid.isAliveAt_iff_of_ge hle).mpr witnessMergeTower_map_one_threeHalves

/-- Concrete non-vacuous birth-death witness: `witnessMergeVoid` has `birth = 1`, `death = 3 / 2`,
and strictly positive lifespan `1 / 2` (`birth < death`). -/
theorem witnessMergeVoid_birth_death_lifespan :
    witnessMergeVoid.birth witnessMergeGrid one_mem_witnessMergeGrid = 1 ∧
      witnessMergeVoid.death witnessMergeGrid one_mem_witnessMergeGrid = 3 / 2 ∧
      witnessMergeVoid.lifespan witnessMergeGrid one_mem_witnessMergeGrid = 1 / 2 ∧
      witnessMergeVoid.birth witnessMergeGrid one_mem_witnessMergeGrid <
        witnessMergeVoid.death witnessMergeGrid one_mem_witnessMergeGrid := by
  have h1 : witnessMergeVoid.birth witnessMergeGrid one_mem_witnessMergeGrid = 1 :=
    witnessMergeVoid.birth_eq_scale_of_isBornAt witnessMergeGrid one_mem_witnessMergeGrid
      witnessMergeVoid_isBornAt
  have hd : witnessMergeVoid.death witnessMergeGrid one_mem_witnessMergeGrid = 3 / 2 := by
    rw [TowerVoid.death_def witnessMergeGrid witnessMergeVoid one_mem_witnessMergeGrid,
      featureDeath_def]
    have hlt : ∀ y ∈ witnessMergeVoid.aliveScales witnessMergeGrid, y ≤ (3 / 2 : ℝ) := by
      intro y hy
      rw [witnessMergeVoid_aliveScales] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> norm_num
    have hmem : (3 / 2 : ℝ) ∈ witnessMergeVoid.aliveScales witnessMergeGrid := by
      rw [witnessMergeVoid_aliveScales]; simp
    exact le_antisymm (Finset.max'_le _ _ _ hlt) (Finset.le_max' _ _ hmem)
  have hl : witnessMergeVoid.lifespan witnessMergeGrid one_mem_witnessMergeGrid = 1 / 2 := by
    rw [TowerVoid.lifespan_def witnessMergeGrid witnessMergeVoid one_mem_witnessMergeGrid,
      featureLifespan_def]
    change witnessMergeVoid.death witnessMergeGrid one_mem_witnessMergeGrid -
      witnessMergeVoid.birth witnessMergeGrid one_mem_witnessMergeGrid = 1 / 2
    rw [h1, hd]; norm_num
  exact ⟨h1, hd, hl, by linarith⟩

/-- Observing the same persistent void at the later scale `3 / 2` still recovers its true
earlier birth scale `1 < 3 / 2` rather than echoing `3 / 2`. -/
theorem witnessMergeVoidLate_birth_lt_scale :
    witnessMergeVoidLate.birth witnessMergeGrid threeHalves_mem_witnessMergeGrid = 1 ∧
      witnessMergeVoidLate.birth witnessMergeGrid threeHalves_mem_witnessMergeGrid <
        witnessMergeVoidLate.scale.1 := by
  have hmem1 : (1 : ℝ) ∈ witnessMergeVoidLate.aliveScales witnessMergeGrid := by
    refine TowerVoid.mem_aliveScales_iff.mpr ⟨⟨1, by norm_num⟩, one_mem_witnessMergeGrid, ?_, rfl⟩
    have hle : (⟨1, by norm_num⟩ : {ε : ℝ // 0 ≤ ε}) ≤ witnessMergeVoidLate.scale :=
      Subtype.mk_le_mk.mpr (by norm_num)
    exact (witnessMergeVoidLate.isAliveAt_iff_of_le hle).mpr ⟨witnessOneHomologyCls, rfl⟩
  have hle1 : witnessMergeVoidLate.birth witnessMergeGrid threeHalves_mem_witnessMergeGrid ≤ 1 :=
    featureBirth_le _ _ hmem1
  have hge1 : 1 ≤ witnessMergeVoidLate.birth witnessMergeGrid threeHalves_mem_witnessMergeGrid := by
    have hne := witnessMergeVoidLate.aliveScales_nonempty threeHalves_mem_witnessMergeGrid
    obtain ⟨ε, hε, halive, hval⟩ := TowerVoid.mem_aliveScales_iff.mp (featureBirth_mem _ hne)
    rw [TowerVoid.birth_def witnessMergeGrid witnessMergeVoidLate threeHalves_mem_witnessMergeGrid,
      ← hval]
    rw [witnessMergeGrid_def] at hε
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε
    rcases hε with rfl | rfl | rfl | rfl
    · exfalso
      have hle0 : (⟨0, le_rfl⟩ : {ε : ℝ // 0 ≤ ε}) ≤ witnessMergeVoidLate.scale :=
        Subtype.mk_le_mk.mpr (by norm_num)
      obtain ⟨x, hx⟩ := (witnessMergeVoidLate.isAliveAt_iff_of_le hle0).mp halive
      have hSub : Subsingleton ((towerHomologyFunctor witnessMergeTower 0).obj ⟨0, le_rfl⟩) := by
        rw [towerHomologyFunctor_obj]
        change Subsingleton
          ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor Bool 0).obj (witnessMergeComplex 0))
        rw [witnessMergeComplex_of_lt_one (by norm_num)]
        exact PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_bot Bool 0
      rw [Subsingleton.elim x 0, map_zero] at hx
      exact witnessMergeVoidLate.ne_zero hx.symm
    · norm_num
    · norm_num
    · norm_num
  have h1 : witnessMergeVoidLate.birth witnessMergeGrid threeHalves_mem_witnessMergeGrid = 1 :=
    le_antisymm hle1 hge1
  refine ⟨h1, ?_⟩
  rw [h1]
  change (1 : ℝ) < 3 / 2
  norm_num

end WitnessBirthDeathTower

end Papers.arxiv_1903_02755
