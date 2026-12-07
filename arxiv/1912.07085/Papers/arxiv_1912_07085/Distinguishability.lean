module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gonda, Robert W. Spekkens, "Monotones
   in General Resource Theories", arXiv:1912.07085 (v3), https://arxiv.org/abs/1912.07085, DOI:
   https://doi.org/10.32408/compositionality-5-7. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1912_07085.ResourceTheory

/-!
# Translating Monotones Within a Resource Theory and From Distinguishability

Formalization of Sections 4.1 and 4.2.1–4.2.4 (`sections/Translating_Monotones.tex`, lines
1–825) of Gonda
and Spekkens, *Monotones in General Resource Theories* (`arXiv:1912.07085v3`):

1. **Root monotones and mediating maps within a resource theory (Section 4.1)**:
   - Enhancement (`Order.EnhSet RT.Res`) and degradation (`Order.DegSet RT.Res`) preorders on
     subsets of resources (Definitions 27, 28, 31, and 32), three-way equivalence with
     `freeImageSet` inclusion and `setConvGe` (Lemma 29, Corollary 30), and equivalence of
     degradation with `freePreimageSet` inclusion (Lemma 33, Corollary 34).
   - Extended-real supremum and infimum monotonicity (Example 35, Eqs. (59)–(60)), exact attainment
     criteria, total-preorder theorems, and counterexamples to the unguarded reverse implication.
   - Image monotonicity for partial order-preserving maps on upward/downward closed domains
     (Lemmas 36 and 37) and root monotone extensions `sSupOn` / `sInfOn` (Corollaries 38 and 39,
     Eqs. (62)–(63)).
   - Mediating maps `copyPow` (Example 40), `augSet` / `augResource` (Example 41), set-level
     `comb U` (Proposition 42), and set-level `degPreimageSet U` (Proposition 43).
2. **Resource theories of `k`-distinguishability and `k`-contractions (Section 4.2)**:
   - Deterministic combination `IsDeterministicComb`, induced commutative associative operation
     `detMul`, and existence/uniqueness of `detNeutral` when `Nonempty R`.
   - Unconstrained and constrained `k`-distinguishability resource theories on `Fin k → R`
     (Definition 46, Remark 47, Eq. (78)), contractions
     `IsContraction`, and `k`-contractions `IsKContraction`.
   - Monotones `r ↦ f ![r, Φ r]` from operations commuting with free resources (Section 4.2.2).
   - Coordinate projections `coordProj`, preimage maps `coordPreimage` and `coordPreimageOn`,
     product closure in constrained `k`-distinguishability (Lemma 52, Eq. (91)),
     and the generalized monotone construction from `k`-contractions (Theorem 53,
     recovering minimal distinguishability Eqs. (85) and (87)).

## Source correspondence

- `sections/Translating_Monotones.tex`:
  - Definitions 27–28, Lemma 29, Corollary 30:
    `enhGe_iff_freeImageSet_subset`, `enhGe_equiv_freeImageSet_and_setConvGe`,
    `enhSet_freeImageSet_monotone`
  - Definitions 31–32, Lemma 33, Corollary 34:
    `degGe_iff_freePreimageSet_subset`, `degSet_freePreimageSet_antitone`
  - Example 35 (Eqs. (59)–(60)): `ereal_sSup_monotone`, `ereal_sInf_monotone`,
    `ereal_enhGe_iff_sSup_le`, `ereal_degGe_iff_sInf_le`,
    `ereal_not_enhGe_of_sSup_eq_counterexample`
  - Lemmas 36–37, Corollaries 38–39 (Eqs. (62)–(63)): `partialImage_enhGe`, `partialImage_degGe`,
    `enhSet_monotone_sSupOn`, `degSet_monotone_sInfOn`, `function_extensions_sSupOn_mono`,
    `function_extensions_sInfOn_anti`
  - Examples 40–41, Propositions 42–43: `copyPow`,
    `copyPow_monotone`, `augSet`, `augResource`, `augSet_monotone`, `comb_enhSet_monotone`,
    `degPreimageSet`, `degSet_degPreimageSet_monotone`
  - Definition 46, Remark 47 (Eq. (78)): `IsDeterministicComb`,
    `detMul`, `detNeutral`, `unconstrainedDistinguishabilityRT`, `constrainedDistinguishabilityRT`,
    `IsKContraction`, `IsContraction`
  - Section 4.2.2 (Eq. (82)): `pairWithCommuting_convGe`,
    `resourceMonotone_of_contraction_commutes`
  - Lemma 52 (Eq. (91)), Theorem 53: `coordProj`, `coordPreimage`,
    `coordPreimageOn`, `isDownwardClosed_pi_constrained`, `isUpwardClosed_pi_constrained`,
    `resourceMonotone_sInf_coordPreimageOn`, `resourceMonotone_iInf_downwardClosed`

## Formalization Notes

In Example 35 (`sections/Translating_Monotones.tex`, lines 220–227, Eqs. (59)–(60)), the
reverse implication of `S ≥_enh T ↔ sup S ≥ sup T` (and dually `S ≥_deg T ↔ inf S ≥ inf T`) fails
when `S` does not attain its supremum (resp. `T` does not attain its infimum), witnessed here by
`ereal_not_enhGe_of_sSup_eq_counterexample` and `ereal_not_degGe_of_sInf_eq_counterexample`. The
forward monotonicity and exact attainment characterizations (`ereal_enhGe_iff_sSup_le`,
`ereal_degGe_iff_sInf_le`) hold unconditionally.
-/

public section

open Order Set

namespace Papers.arxiv_1912_07085

/-- Enhancement map `enh : T → S` on a preordered set (Definition 27),
sending each `t ∈ T` to an element `enh t ∈ S` with `t ≤ enh t`. -/
abbrev Enhancement {α : Type*} [LE α] (S T : Set α) : Type _ :=
  Order.Enhancement S T

/-- Degradation map `deg : S → T` on a preordered set (Definition 31),
sending each `s ∈ S` to an element `deg s ∈ T` with `deg s ≤ s`. -/
abbrev Degradation {α : Type*} [LE α] (S T : Set α) : Type _ :=
  Order.Degradation S T

/-! ### Example 35: Extended-Real Supremum and Infimum on Powerdomains -/

/-- Forward monotonicity of `sSup` on `EnhSet EReal` (Example 35). -/
theorem ereal_sSup_monotone : Monotone (fun S : EnhSet EReal ↦ sSup (toEnhSet.symm S)) :=
  fun _ _ h ↦ sSup_le_sSup_of_enhGe h

/-- Forward monotonicity of `sInf` on `DegSet EReal` (Example 35). -/
theorem ereal_sInf_monotone : Monotone (fun S : DegSet EReal ↦ sInf (toDegSet.symm S)) :=
  fun _ _ h ↦ sInf_le_sInf_of_degGe h

/-- Sharp characterization of `EnhGe` on `EReal` (Example 35):
`EnhGe S T` holds iff `sSup T ≤ sSup S` and `sSup S ∈ S` whenever `sSup S ∈ T`. -/
theorem ereal_enhGe_iff_sSup_le (S T : Set EReal) :
    EnhGe S T ↔ sSup T ≤ sSup S ∧ (sSup S ∈ T → sSup S ∈ S) where
  mp h := by
    refine ⟨sSup_le_sSup_of_enhGe h, fun hT ↦ ?_⟩
    obtain ⟨s, hs, hle⟩ := h hT
    exact le_antisymm (le_sSup hs) hle ▸ hs
  mpr := by
    rintro ⟨hle, hatt⟩ t ht
    have ht_le : t ≤ sSup S := (le_sSup ht).trans hle
    rcases lt_or_eq_of_le ht_le with hlt | hEq
    · obtain ⟨s, hs, hts⟩ := lt_sSup_iff.mp hlt
      exact ⟨s, hs, hts.le⟩
    · exact ⟨sSup S, hatt (hEq ▸ ht), hEq.le⟩

/-- When `S ⊆ EReal` attains its supremum, `EnhGe S T ↔ sSup T ≤ sSup S`
(Example 35). -/
theorem ereal_enhGe_iff_sSup_le_of_mem {S : Set EReal} (hS : sSup S ∈ S) (T : Set EReal) :
    EnhGe S T ↔ sSup T ≤ sSup S := by
  rw [ereal_enhGe_iff_sSup_le]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ hS⟩⟩

/-- Sharp characterization of `DegGe` on `EReal` (Example 35):
`DegGe S T` holds iff `sInf T ≤ sInf S` and `sInf T ∈ T` whenever `sInf T ∈ S`. -/
theorem ereal_degGe_iff_sInf_le (S T : Set EReal) :
    DegGe S T ↔ sInf T ≤ sInf S ∧ (sInf T ∈ S → sInf T ∈ T) where
  mp h := by
    refine ⟨sInf_le_sInf_of_degGe h, fun hS ↦ ?_⟩
    obtain ⟨t, ht, hle⟩ := h hS
    exact le_antisymm hle (sInf_le ht) ▸ ht
  mpr := by
    rintro ⟨hle, hatt⟩ s hs
    have hs_ge : sInf T ≤ s := hle.trans (sInf_le hs)
    rcases lt_or_eq_of_le hs_ge with hlt | hEq
    · obtain ⟨t, ht, hts⟩ := sInf_lt_iff.mp hlt
      exact ⟨t, ht, hts.le⟩
    · exact ⟨s, hEq ▸ hatt (hEq ▸ hs), le_rfl⟩

/-- When `T ⊆ EReal` attains its infimum, `DegGe S T ↔ sInf T ≤ sInf S`
(Example 35). -/
theorem ereal_degGe_iff_sInf_le_of_mem (S : Set EReal) {T : Set EReal} (hT : sInf T ∈ T) :
    DegGe S T ↔ sInf T ≤ sInf S := by
  rw [ereal_degGe_iff_sInf_le]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ hT⟩⟩

/-- Both `EnhGe` and `DegGe` are total relations on subsets of any linearly ordered type
(Example 35). -/
theorem linearOrder_enhGe_total {α : Type*} [LinearOrder α] (S T : Set α) :
    EnhGe S T ∨ EnhGe T S := by
  classical
  by_cases h : EnhGe S T
  · exact Or.inl h
  · rw [enhGe_def] at h
    push Not at h
    rcases h with ⟨t, ht, hlt⟩
    exact Or.inr fun s hs ↦ ⟨t, ht, (hlt s hs).le⟩

/-- Totality of `DegGe` on subsets of any linearly ordered type (Example 35). -/
theorem linearOrder_degGe_total {α : Type*} [LinearOrder α] (S T : Set α) :
    DegGe S T ∨ DegGe T S := by
  classical
  by_cases h : DegGe S T
  · exact Or.inl h
  · rw [degGe_def] at h
    push Not at h
    rcases h with ⟨s, hs, hlt⟩
    exact Or.inr fun t ht ↦ ⟨s, hs, (hlt t ht).le⟩

/-- Counterexample to the unguarded reverse implication in Example 35: `S = (0, 1)` and
`T = {1}` in `EReal` satisfy `sSup T ≤ sSup S` while `¬ EnhGe S T`. -/
theorem ereal_not_enhGe_of_sSup_eq_counterexample :
    sSup ({(1 : EReal)} : Set EReal) ≤ sSup (Ioo (0 : EReal) 1) ∧
      ¬ EnhGe (Ioo (0 : EReal) 1) {(1 : EReal)} := by
  refine ⟨?_, ?_⟩
  · rw [sSup_singleton]
    by_contra! hlt
    have hu_pos : ((2⁻¹ : ℝ) : EReal) ≤ sSup (Ioo (0 : EReal) 1) := by
      apply le_sSup
      exact ⟨EReal.coe_lt_coe_iff.mpr (by norm_num), EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
    generalize hu_eq : sSup (Ioo (0 : EReal) 1) = u at hlt hu_pos
    have hu_ne_bot : u ≠ ⊥ := by
      intro hbot
      rw [hbot] at hu_pos
      exact not_le_of_gt (EReal.bot_lt_coe _) hu_pos
    have hu_ne_top : u ≠ ⊤ := ne_top_of_lt hlt
    lift u to ℝ using ⟨hu_ne_top, hu_ne_bot⟩
    have hu_lt_one : u < 1 := EReal.coe_lt_coe_iff.mp hlt
    have hu_gt_zero : 0 < u :=
      lt_of_lt_of_le (by norm_num) (EReal.coe_le_coe_iff.mp hu_pos)
    let m : ℝ := (u + 1) / 2
    have hm_def : m = (u + 1) / 2 := rfl
    have hm_mem : (m : EReal) ∈ Ioo (0 : EReal) 1 :=
      ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hm_le : (m : EReal) ≤ (u : EReal) := hu_eq ▸ le_sSup hm_mem
    have : m ≤ u := EReal.coe_le_coe_iff.mp hm_le
    linarith
  · intro hEnh
    obtain ⟨s, hs, h1s⟩ := hEnh (mem_singleton (1 : EReal))
    exact not_lt_of_ge h1s hs.2

/-- Dual counterexample for `DegGe` in Example 35: `S = {0}` and `T = (0, 1)` in
`EReal` satisfy `sInf T ≤ sInf S` while `¬ DegGe S T`. -/
theorem ereal_not_degGe_of_sInf_eq_counterexample :
    sInf (Ioo (0 : EReal) 1) ≤ sInf ({(0 : EReal)} : Set EReal) ∧
      ¬ DegGe {(0 : EReal)} (Ioo (0 : EReal) 1) := by
  refine ⟨?_, ?_⟩
  · rw [sInf_singleton]
    by_contra! hgt
    have hv_lt_one : sInf (Ioo (0 : EReal) 1) ≤ ((2⁻¹ : ℝ) : EReal) := by
      apply sInf_le
      exact ⟨EReal.coe_lt_coe_iff.mpr (by norm_num), EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
    generalize hv_eq : sInf (Ioo (0 : EReal) 1) = v at hgt hv_lt_one
    have hv_ne_top : v ≠ ⊤ := by
      intro htop
      rw [htop] at hv_lt_one
      exact not_le_of_gt (EReal.coe_lt_top _) hv_lt_one
    have hv_ne_bot : v ≠ ⊥ := ne_bot_of_gt hgt
    lift v to ℝ using ⟨hv_ne_top, hv_ne_bot⟩
    have hv_pos : 0 < v := EReal.coe_lt_coe_iff.mp hgt
    have hv_half : v ≤ 2⁻¹ := EReal.coe_le_coe_iff.mp hv_lt_one
    let m : ℝ := v / 2
    have hm_def : m = v / 2 := rfl
    have hm_mem : (m : EReal) ∈ Ioo (0 : EReal) 1 :=
      ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hv_le : (v : EReal) ≤ (m : EReal) := hv_eq ▸ sInf_le hm_mem
    have : v ≤ m := EReal.coe_le_coe_iff.mp hv_le
    linarith
  · intro hDeg
    obtain ⟨t, ht, ht0⟩ := hDeg (mem_singleton (0 : EReal))
    exact not_lt_of_ge ht0 ht.1

/-- **Corollary 39 (`f_W-max`, Eq. (63))**: for any partial function `f : R → EReal` with domain
`W ⊆ R`, `sSupOn f W` is monotone wrt subset inclusion (`S ⊇ T → f_W-max(S) ≥ f_W-max(T)`). -/
theorem function_extensions_sSupOn_mono {R : Type*} (f : R → EReal) (W : Set R) :
    Monotone (sSupOn f W) :=
  fun _ _ hTS ↦ sSupOn_mono_set f W hTS

/-- **Corollary 39 (`f_W-min`, Eq. (63))**: for any partial function `f : R → EReal` with domain
`W ⊆ R`, `sInfOn f W` reverses subset inclusion (`S ⊆ T → f_W-min(S) ≥ f_W-min(T)`). -/
theorem function_extensions_sInfOn_anti {R : Type*} (f : R → EReal) (W : Set R) :
    Antitone (sInfOn f W) :=
  fun _ _ hST ↦ sInfOn_anti_set f W hST

/-! ### Tuple Carriers and Coordinate Preimage Maps (Sections 4.2.1, 4.2.3, 4.2.4) -/

/-- Set of constant `k`-tuples `R^{(k)}_cons = {(r, …, r) | r ∈ R}`
(Definition 46). -/
def constTuples (k : ℕ) (R : Type*) : Set (Fin k → R) :=
  {x : Fin k → R | ∃ r : R, ∀ i : Fin k, x i = r}

/-- Definitional unfolding of `constTuples`. -/
theorem constTuples_def (k : ℕ) (R : Type*) :
    constTuples k R = {x : Fin k → R | ∃ r : R, ∀ i : Fin k, x i = r} := by rfl

@[simp]
theorem mem_constTuples_iff {k : ℕ} {R : Type*} {x : Fin k → R} :
    x ∈ constTuples k R ↔ ∃ r : R, ∀ i : Fin k, x i = r := by rfl

/-- `i`-th coordinate projection `Π_i : R^{(k)} → R`
(Section 4.2.4). -/
def coordProj {R : Type*} (k : ℕ) (i : Fin k) (x : Fin k → R) : R := x i

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def {R : Type*} (k : ℕ) (i : Fin k) :
    coordProj (R := R) k i = fun x ↦ x i := by rfl

@[simp]
theorem coordProj_apply {R : Type*} (k : ℕ) (i : Fin k) (x : Fin k → R) :
    coordProj k i x = x i := by rfl

/-- Preimage map `ℰ = Π_i⁻¹ : R → 𝒫(R^{(k)})` sending `r` to `{x | x i = r}`. -/
def coordPreimage {R : Type*} (k : ℕ) (i : Fin k) (r : R) : Set (Fin k → R) :=
  {x : Fin k → R | x i = r}

/-- Definitional unfolding of `coordPreimage`. -/
theorem coordPreimage_def {R : Type*} (k : ℕ) (i : Fin k) (r : R) :
    coordPreimage k i r = {x : Fin k → R | x i = r} := by rfl

@[simp]
theorem mem_coordPreimage_iff {R : Type*} {k : ℕ} {i : Fin k} {r : R} {x : Fin k → R} :
    x ∈ coordPreimage k i r ↔ x i = r := by rfl

/-- Restricted preimage map `ℰ_W(r) = ℰ(r) ∩ W` (Eq. (90)). -/
def coordPreimageOn {R : Type*} (k : ℕ) (i : Fin k) (W : Set (Fin k → R)) (r : R) :
    Set (Fin k → R) :=
  coordPreimage k i r ∩ W

/-- Definitional unfolding of `coordPreimageOn`. -/
theorem coordPreimageOn_def {R : Type*} (k : ℕ) (i : Fin k) (W : Set (Fin k → R)) (r : R) :
    coordPreimageOn k i W r = coordPreimage k i r ∩ W := by rfl

@[simp]
theorem mem_coordPreimageOn_iff {R : Type*} {k : ℕ} {i : Fin k} {W : Set (Fin k → R)} {r : R}
    {x : Fin k → R} :
    x ∈ coordPreimageOn k i W r ↔ x i = r ∧ x ∈ W := by rfl

namespace UniversallyCombinableResourceTheory

/-! ### Section 4.1: Enhancement, Degradation, Root Monotones, and Mediating Maps -/

section WithinResourceTheory

variable {R Q : Type*} (RT : UniversallyCombinableResourceTheory R)
  (QT : UniversallyCombinableResourceTheory Q)

private lemma image_val_image_toRes (S : Set R) :
    Res.val '' (RT.toRes '' S) = S := by
  ext r
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact hs
  · intro hr
    exact ⟨RT.toRes r, ⟨r, hr, rfl⟩, rfl⟩

private lemma image_toRes_image_val (A : Set RT.Res) :
    RT.toRes '' (Res.val '' A) = A := by
  ext ⟨r⟩
  constructor
  · rintro ⟨_, ⟨⟨s⟩, hs, rfl⟩, h⟩
    cases h
    exact hs
  · intro hr
    exact ⟨r, ⟨⟨r⟩, hr, rfl⟩, rfl⟩

/-- Public characterization of `IsDownwardClosed` via `IsLowerSet` on `RT.Res`. -/
theorem isDownwardClosed_iff_isLowerSet (D : Set R) :
    RT.IsDownwardClosed D ↔ IsLowerSet (RT.toRes '' D) := by
  rw [RT.isDownwardClosed_iff_freeImageSet_eq]
  constructor
  · intro hEq
    have hCl : (lowerClosure (RT.toRes '' D) : Set RT.Res) = RT.toRes '' D := by
      rw [← RT.image_freeImageSet_eq_lowerClosure, hEq]
    exact lowerClosure_eq.mp hCl
  · intro hLow
    have hCl : RT.toRes '' RT.freeImageSet D = RT.toRes '' D := by
      rw [RT.image_freeImageSet_eq_lowerClosure]
      exact hLow.lowerClosure
    exact (image_eq_image RT.toRes.injective).mp hCl

/-- Public characterization of `IsUpwardClosed` via `IsUpperSet` on `RT.Res`. -/
theorem isUpwardClosed_iff_isUpperSet (U : Set R) :
    RT.IsUpwardClosed U ↔ IsUpperSet (RT.toRes '' U) := by
  rw [RT.isUpwardClosed_iff_freePreimageSet_eq]
  constructor
  · intro hEq
    have hCl : (upperClosure (RT.toRes '' U) : Set RT.Res) = RT.toRes '' U := by
      rw [← RT.image_freePreimageSet_eq_upperClosure, hEq]
    exact upperClosure_eq.mp hCl
  · intro hUpp
    have hCl : RT.toRes '' RT.freePreimageSet U = RT.toRes '' U := by
      rw [RT.image_freePreimageSet_eq_upperClosure]
      exact hUpp.upperClosure
    exact (image_eq_image RT.toRes.injective).mp hCl

/-- Membership in `RT.freePreimageSet S` (`↑(S)`). -/
theorem mem_freePreimageSet_iff {S : Set R} {x : R} :
    x ∈ RT.freePreimageSet S ↔ ∃ s ∈ S, RT.convGe x s := by
  have hmem : x ∈ RT.freePreimageSet S ↔ RT.toRes x ∈ RT.toRes '' RT.freePreimageSet S :=
    (mem_image_equiv (f := RT.toRes)).symm
  rw [hmem, RT.image_freePreimageSet_eq_upperClosure, SetLike.mem_coe, mem_upperClosure]
  constructor
  · rintro ⟨⟨s⟩, ⟨s', hs', hss'⟩, hxs⟩
    cases hss'
    exact ⟨s, hs', hxs⟩
  · rintro ⟨s, hs, hxs⟩
    exact ⟨RT.toRes s, ⟨s, hs, rfl⟩, hxs⟩

/-- Embedding subsets of `R` into `EnhSet RT.Res` (Definition 28). -/
def toEnhResSet (S : Set R) : EnhSet RT.Res :=
  toEnhSet (RT.toRes '' S)

@[simp]
theorem toEnhResSet_apply (S : Set R) : RT.toEnhResSet S = toEnhSet (RT.toRes '' S) := by
  rfl

theorem toEnhResSet_le_iff {S T : Set R} :
    RT.toEnhResSet T ≤ RT.toEnhResSet S ↔ EnhGe (RT.toRes '' S) (RT.toRes '' T) := by
  rfl

/-- Embedding subsets of `R` into `DegSet RT.Res` (Definition 32). -/
def toDegResSet (S : Set R) : DegSet RT.Res :=
  toDegSet (RT.toRes '' S)

@[simp]
theorem toDegResSet_apply (S : Set R) : RT.toDegResSet S = toDegSet (RT.toRes '' S) := by
  rfl

theorem toDegResSet_le_iff {S T : Set R} :
    RT.toDegResSet T ≤ RT.toDegResSet S ↔ DegGe (RT.toRes '' S) (RT.toRes '' T) := by
  rfl

theorem enhGe_singleton_iff (r s : R) :
    EnhGe (RT.toRes '' ({r} : Set R)) (RT.toRes '' ({s} : Set R)) ↔ RT.convGe r s := by
  rw [← RT.setConvGe_iff_enhGe, RT.setConvGe_singleton_iff]

theorem degGe_singleton_iff (r s : R) :
    DegGe (RT.toRes '' ({r} : Set R)) (RT.toRes '' ({s} : Set R)) ↔ RT.convGe r s := by
  simp [degGe_def]

/-- **Lemma 29 (part 1)**: `S ⪰_enh T` holds iff `↓(T) ⊆ ↓(S)`. -/
theorem enhGe_iff_freeImageSet_subset (S T : Set R) :
    EnhGe (RT.toRes '' S) (RT.toRes '' T) ↔ RT.freeImageSet T ⊆ RT.freeImageSet S := by
  rw [enhGe_iff_lowerClosure_le, ← LowerSet.coe_subset_coe,
    ← RT.image_freeImageSet_eq_lowerClosure, ← RT.image_freeImageSet_eq_lowerClosure]
  exact image_subset_image_iff RT.toRes.injective

/-- **Lemma 29 (3-way equivalence)**: equivalence of (i) `S ⪰_enh T`,
(ii) `↓(T) ⊆ ↓(S)`, and (iii) `S ⪰ T`. -/
theorem enhGe_equiv_freeImageSet_and_setConvGe (S T : Set R) :
    (EnhGe (RT.toRes '' S) (RT.toRes '' T) ↔ RT.freeImageSet T ⊆ RT.freeImageSet S) ∧
      (RT.freeImageSet T ⊆ RT.freeImageSet S ↔ RT.setConvGe S T) ∧
      (EnhGe (RT.toRes '' S) (RT.toRes '' T) ↔ RT.setConvGe S T) :=
  ⟨RT.enhGe_iff_freeImageSet_subset S T,
    (RT.enhGe_iff_freeImageSet_subset S T).symm.trans (RT.setConvGe_iff_enhGe S T).symm,
    (RT.setConvGe_iff_enhGe S T).symm⟩

/-- **Corollary 30**: `freeImageSet` (`↓`) is order-preserving from
`(EnhSet RT.Res, ≤)` to `(Set R, ⊆)` (i.e. `S ⪰_enh T → ↓(S) ⊇ ↓(T)`). -/
theorem enhSet_freeImageSet_monotone :
    Monotone (fun S : EnhSet RT.Res ↦ RT.freeImageSet (Res.val '' toEnhSet.symm S)) := by
  intro T S hTS
  apply (RT.enhGe_iff_freeImageSet_subset _ _).mp
  rwa [RT.image_toRes_image_val, RT.image_toRes_image_val]

/-- **Lemma 33**: `S ⪰_deg T` holds iff `↑(S) ⊆ ↑(T)`. -/
theorem degGe_iff_freePreimageSet_subset (S T : Set R) :
    DegGe (RT.toRes '' S) (RT.toRes '' T) ↔ RT.freePreimageSet S ⊆ RT.freePreimageSet T := by
  rw [degGe_iff_upperClosure_le, ← UpperSet.coe_subset_coe,
    ← RT.image_freePreimageSet_eq_upperClosure, ← RT.image_freePreimageSet_eq_upperClosure]
  exact image_subset_image_iff RT.toRes.injective

/-- **Corollary 34**: `freePreimageSet` (`↑`) sends `S ⪰_deg T`
(`T ≤ S` in `DegSet RT.Res`) to `↑(S) ⊆ ↑(T)` (`Antitone` into `(Set R, ⊆)`, equivalently
order-preserving into `(𝒫(R), ⊆)`). -/
theorem degSet_freePreimageSet_antitone :
    Antitone (fun S : DegSet RT.Res ↦ RT.freePreimageSet (Res.val '' toDegSet.symm S)) := by
  intro T S hTS
  apply (RT.degGe_iff_freePreimageSet_subset _ _).mp
  rwa [RT.image_toRes_image_val, RT.image_toRes_image_val]

/-- **Lemma 36**: a partial order-preserving function `f : R → Q`
defined on an upward closed domain `W ⊆ R` induces an order-preserving image map wrt enhancement
preorders. -/
theorem partialImage_enhGe {W : Set R} (hW : RT.IsUpwardClosed W) {f : R → Q}
    (hf : ∀ ⦃r s : R⦄, r ∈ W → s ∈ W → RT.convGe r s → QT.convGe (f r) (f s)) {S T : Set R}
    (hST : EnhGe (RT.toRes '' S) (RT.toRes '' T)) :
    EnhGe (QT.toRes '' (f '' (S ∩ W))) (QT.toRes '' (f '' (T ∩ W))) := by
  have hWUpp : IsUpperSet (RT.toRes '' W) := (RT.isUpwardClosed_iff_isUpperSet W).mp hW
  rintro _ ⟨_, ⟨t, ⟨htT, htW⟩, rfl⟩, rfl⟩
  obtain ⟨⟨s⟩, hsS, hts⟩ := hST (mem_image_of_mem _ htT)
  have hsS' : s ∈ S := by simpa using hsS
  have hsW : s ∈ W := by
    rcases hWUpp hts (mem_image_of_mem _ htW) with ⟨s', hs', hss'⟩
    cases hss'
    exact hs'
  refine ⟨QT.toRes (f s), mem_image_of_mem _ ⟨s, ⟨hsS', hsW⟩, rfl⟩, ?_⟩
  exact hf hsW htW hts

/-- Bundled `Monotone` version of Lemma 36 from `EnhSet RT.Res` to
`EnhSet QT.Res`. -/
theorem enhSet_partialImage_monotone {W : Set R} (hW : RT.IsUpwardClosed W) {f : R → Q}
    (hf : ∀ ⦃r s : R⦄, r ∈ W → s ∈ W → RT.convGe r s → QT.convGe (f r) (f s)) :
    Monotone (fun S : EnhSet RT.Res ↦
      QT.toEnhResSet (f '' ((Res.val '' toEnhSet.symm S) ∩ W))) := by
  intro T S hTS
  rw [toEnhResSet_le_iff]
  apply RT.partialImage_enhGe QT hW hf
  rwa [RT.image_toRes_image_val, RT.image_toRes_image_val]

/-- **Lemma 37**: a partial order-preserving function `h : R → Q`
defined on a downward closed domain `Y ⊆ R` induces an order-preserving image map wrt degradation
preorders. -/
theorem partialImage_degGe {Y : Set R} (hY : RT.IsDownwardClosed Y) {h : R → Q}
    (hh : ∀ ⦃r s : R⦄, r ∈ Y → s ∈ Y → RT.convGe r s → QT.convGe (h r) (h s)) {S T : Set R}
    (hST : DegGe (RT.toRes '' S) (RT.toRes '' T)) :
    DegGe (QT.toRes '' (h '' (S ∩ Y))) (QT.toRes '' (h '' (T ∩ Y))) := by
  have hYLow : IsLowerSet (RT.toRes '' Y) := (RT.isDownwardClosed_iff_isLowerSet Y).mp hY
  rintro _ ⟨_, ⟨s, ⟨hsS, hsY⟩, rfl⟩, rfl⟩
  obtain ⟨⟨t⟩, htT, hts⟩ := hST (mem_image_of_mem _ hsS)
  have htT' : t ∈ T := by simpa using htT
  have htY : t ∈ Y := by
    rcases hYLow hts (mem_image_of_mem _ hsY) with ⟨t', ht', htt'⟩
    cases htt'
    exact ht'
  refine ⟨QT.toRes (h t), mem_image_of_mem _ ⟨t, ⟨htT', htY⟩, rfl⟩, ?_⟩
  exact hh hsY htY hts

/-- Bundled `Monotone` version of Lemma 37 from `DegSet RT.Res` to
`DegSet QT.Res`. -/
theorem degSet_partialImage_monotone {Y : Set R} (hY : RT.IsDownwardClosed Y) {h : R → Q}
    (hh : ∀ ⦃r s : R⦄, r ∈ Y → s ∈ Y → RT.convGe r s → QT.convGe (h r) (h s)) :
    Monotone (fun S : DegSet RT.Res ↦
      QT.toDegResSet (h '' ((Res.val '' toDegSet.symm S) ∩ Y))) := by
  intro T S hTS
  rw [toDegResSet_le_iff]
  apply RT.partialImage_degGe QT hY hh
  rwa [RT.image_toRes_image_val, RT.image_toRes_image_val]

/-- **Corollary 38 (enhancement case, Eq. (62))**: for a
partial monotone `f` on an upward closed subset `W ⊆ R`, `f_W-max` (`sSupOn f W`) is monotone on
`EnhSet RT.Res`. -/
theorem enhSet_monotone_sSupOn {W : Set R} (hW : RT.IsUpwardClosed W) {f : R → EReal}
    (hf : ∀ ⦃r s : R⦄, r ∈ W → s ∈ W → RT.convGe r s → f s ≤ f r) :
    Monotone (fun S : EnhSet RT.Res ↦ sSupOn f W (Res.val '' toEnhSet.symm S)) := by
  have hWUpp : IsUpperSet (RT.toRes '' W) := (RT.isUpwardClosed_iff_isUpperSet W).mp hW
  have hfMono : MonotoneOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W) := fun ⟨s⟩ hs ⟨r⟩ hr hsr ↦
    hf (by simpa using hr) (by simpa using hs) hsr
  have hEq : ∀ A : Set RT.Res,
      sSupOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W) A = sSupOn f W (Res.val '' A) := by
    intro A; rw [sSupOn_def, sSupOn_def]; congr 1; ext v; simp only [mem_image, mem_inter_iff]
    constructor
    · rintro ⟨⟨x⟩, ⟨hxA, hxW⟩, rfl⟩; exact ⟨x, ⟨⟨⟨x⟩, hxA, rfl⟩, by simpa using hxW⟩, rfl⟩
    · rintro ⟨x, ⟨⟨⟨x'⟩, hxA, rfl⟩, hxW⟩, rfl⟩; exact ⟨⟨x'⟩, ⟨hxA, mem_image_of_mem _ hxW⟩, rfl⟩
  intro T S hTS; dsimp only; rw [← hEq, ← hEq]
  exact EnhSet.monotone_sSupOn hWUpp hfMono hTS

/-- **Corollary 38 (degradation case, Eq. (62))**: for a
partial monotone `h` on a downward closed subset `Y ⊆ R`, `h_Y-min` (`sInfOn h Y`) is monotone on
`DegSet RT.Res`. -/
theorem degSet_monotone_sInfOn {Y : Set R} (hY : RT.IsDownwardClosed Y) {h : R → EReal}
    (hh : ∀ ⦃r s : R⦄, r ∈ Y → s ∈ Y → RT.convGe r s → h s ≤ h r) :
    Monotone (fun S : DegSet RT.Res ↦ sInfOn h Y (Res.val '' toDegSet.symm S)) := by
  have hYLow : IsLowerSet (RT.toRes '' Y) := (RT.isDownwardClosed_iff_isLowerSet Y).mp hY
  have hhMono : MonotoneOn (fun x : RT.Res ↦ h x.val) (RT.toRes '' Y) := fun ⟨s⟩ hs ⟨r⟩ hr hsr ↦
    hh (by simpa using hr) (by simpa using hs) hsr
  have hEq : ∀ A : Set RT.Res,
      sInfOn (fun x : RT.Res ↦ h x.val) (RT.toRes '' Y) A = sInfOn h Y (Res.val '' A) := by
    intro A; rw [sInfOn_def, sInfOn_def]; congr 1; ext v; simp only [mem_image, mem_inter_iff]
    constructor
    · rintro ⟨⟨x⟩, ⟨hxA, hxY⟩, rfl⟩; exact ⟨x, ⟨⟨⟨x⟩, hxA, rfl⟩, by simpa using hxY⟩, rfl⟩
    · rintro ⟨x, ⟨⟨⟨x'⟩, hxA, rfl⟩, hxY⟩, rfl⟩; exact ⟨⟨x'⟩, ⟨hxA, mem_image_of_mem _ hxY⟩, rfl⟩
  intro T S hTS; dsimp only; rw [← hEq, ← hEq]
  exact DegSet.monotone_sInfOn hYLow hhMono hTS

/-- Sub-resource-theory of `RT` with `free := RT.neutral`, inducing the trivial/discrete conversion
preorder `r ⪰ s ↔ r = s` (Corollary 39). -/
def withTrivialFree : UniversallyCombinableResourceTheory R where
  free := RT.neutral
  comb := RT.comb
  neutral := RT.neutral
  neutral_subset_free := Subset.rfl
  comb_comm := RT.comb_comm
  comb_assoc := RT.comb_assoc
  neutral_comb := RT.neutral_comb
  free_comb_free_subset := (RT.neutral_comb RT.neutral).le
  comb_eq_biUnion := RT.comb_eq_biUnion

@[simp] theorem withTrivialFree_free : RT.withTrivialFree.free = RT.neutral := by rfl
@[simp] theorem withTrivialFree_comb : RT.withTrivialFree.comb = RT.comb := by rfl
@[simp] theorem withTrivialFree_neutral : RT.withTrivialFree.neutral = RT.neutral := by rfl

@[simp]
theorem withTrivialFree_convGe_iff (r s : R) :
    RT.withTrivialFree.convGe r s ↔ r = s := by
  rw [convGe_def, withTrivialFree_comb, withTrivialFree_free, RT.neutral_comb, mem_singleton_iff,
    eq_comm]

/-- In `RT.withTrivialFree`, the enhancement preorder reduces to superset inclusion `T ⊆ S`
(Corollary 39). -/
@[simp]
theorem withTrivialFree_enhGe_iff (S T : Set R) :
    EnhGe (RT.withTrivialFree.toRes '' S) (RT.withTrivialFree.toRes '' T) ↔ T ⊆ S := by
  rw [enhGe_def]
  constructor
  · intro h t ht
    obtain ⟨⟨s⟩, hs, hts⟩ := h (mem_image_of_mem _ ht)
    exact (by simpa using hts : s = t) ▸ by simpa using hs
  · rintro hTS _ ⟨t, ht, rfl⟩
    exact ⟨RT.withTrivialFree.toRes t, mem_image_of_mem _ (hTS ht), le_rfl⟩

/-- In `RT.withTrivialFree`, the degradation preorder reduces to subset inclusion `S ⊆ T`
(Corollary 39). -/
@[simp]
theorem withTrivialFree_degGe_iff (S T : Set R) :
    DegGe (RT.withTrivialFree.toRes '' S) (RT.withTrivialFree.toRes '' T) ↔ S ⊆ T := by
  rw [degGe_def]
  constructor
  · intro h s hs
    obtain ⟨⟨t⟩, ht, hts⟩ := h (mem_image_of_mem _ hs)
    exact (by simpa using hts : s = t).symm ▸ by simpa using ht
  · rintro hST _ ⟨s, hs, rfl⟩
    exact ⟨RT.withTrivialFree.toRes s, mem_image_of_mem _ (hST hs), le_rfl⟩

/-- `n`-fold universal combination `Copy_n(r) = r^{⊠ n}` (Example 40). -/
def copyPow : ℕ → R → Set R
  | 0, _ => RT.neutral
  | n + 1, r => RT.comb (copyPow n r) {r}

@[simp] theorem copyPow_zero (r : R) : RT.copyPow 0 r = RT.neutral := by rfl

@[simp]
theorem copyPow_succ (n : ℕ) (r : R) :
    RT.copyPow (n + 1) r = RT.comb (RT.copyPow n r) {r} := by rfl

theorem copyPow_one (r : R) : RT.copyPow 1 r = {r} := by
  rw [copyPow_succ, copyPow_zero, RT.neutral_comb]

theorem copyPow_two (r : R) : RT.copyPow 2 r = RT.comb {r} {r} := by
  rw [copyPow_succ, copyPow_one]

/-- **Example 40**: `copyPow n` preserves resource convertibility. -/
theorem copyPow_setConvGe (n : ℕ) {r s : R} (hrs : RT.convGe r s) :
    RT.setConvGe (RT.copyPow n r) (RT.copyPow n s) := by
  induction n with
  | zero => rw [copyPow_zero, copyPow_zero]; exact RT.setConvGe_refl RT.neutral
  | succ n ih =>
    rw [copyPow_succ, copyPow_succ]
    exact RT.setConvGe_trans (RT.comb_setConvGe_right ih {r})
      (RT.comb_setConvGe_left (RT.copyPow n s) ((RT.setConvGe_singleton_iff r s).mpr hrs))

/-- **Example 40**: `copyPow n` is order-preserving `(R, ⪰) → EnhSet RT.Res`. -/
theorem copyPow_monotone (n : ℕ) :
    Monotone (fun x : RT.Res ↦ RT.toEnhResSet (RT.copyPow n x.val)) := fun _ _ hrs ↦ by
  rw [toEnhResSet_le_iff]
  exact (RT.setConvGe_iff_enhGe _ _).mp (RT.copyPow_setConvGe n hrs)

/-- Augmentation of `r` by a catalyst set `C ⊆ R` (`Aug_C(r) = C ⊠ {r}`,
Example 41). -/
def augSet (C : Set R) (r : R) : Set R := RT.comb C {r}

theorem augSet_def (C : Set R) : RT.augSet C = fun r ↦ RT.comb C {r} := by rfl
@[simp] theorem augSet_apply (C : Set R) (r : R) : RT.augSet C r = RT.comb C {r} := by rfl

/-- Augmentation of `r` by a single catalyst `c ∈ R` (`Aug_c(r) = {c} ⊠ {r}`,
Example 41). -/
def augResource (c r : R) : Set R := RT.comb {c} {r}

theorem augResource_def (c : R) : RT.augResource c = fun r ↦ RT.comb {c} {r} := by rfl
@[simp] theorem augResource_apply (c r : R) : RT.augResource c r = RT.comb {c} {r} := by rfl

/-- **Example 41**: `augSet C` is order-preserving into `EnhSet RT.Res`. -/
theorem augSet_monotone (C : Set R) :
    Monotone (fun x : RT.Res ↦ RT.toEnhResSet (RT.augSet C x.val)) := fun _ _ hrs ↦ by
  rw [toEnhResSet_le_iff, augSet_apply, augSet_apply]
  exact (RT.setConvGe_iff_enhGe _ _).mp
    (RT.comb_setConvGe_left C ((RT.setConvGe_singleton_iff _ _).mpr hrs))

/-- **Example 41**: `augResource c` is order-preserving into `EnhSet RT.Res`. -/
theorem augResource_monotone (c : R) :
    Monotone (fun x : RT.Res ↦ RT.toEnhResSet (RT.augResource c x.val)) := fun _ _ hxy ↦ by
  simpa using RT.augSet_monotone {c} hxy

/-- **Proposition 42**: for any `U ⊆ R`, the `U`-image map `S ↦ U ⊠ S` is order-preserving on
`EnhSet RT.Res`. -/
theorem comb_enhSet_monotone (U : Set R) :
    Monotone (fun S : EnhSet RT.Res ↦ RT.toEnhResSet (RT.comb U (Res.val '' toEnhSet.symm S))) := by
  intro T S hTS
  rw [toEnhResSet_le_iff, ← RT.setConvGe_iff_enhGe]
  apply RT.comb_setConvGe_left U
  rwa [RT.setConvGe_iff_enhGe, RT.image_toRes_image_val, RT.image_toRes_image_val]

/-- Target monotone `f_W-max ∘ ↓_U` obtained via the enhancement mediating map
(Eq. (67)). -/
theorem resourceMonotone_sSupOn_augSet (U : Set R) {W : Set R} (hW : RT.IsUpwardClosed W)
    {f : R → EReal} (hf : ∀ ⦃r s : R⦄, r ∈ W → s ∈ W → RT.convGe r s → f s ≤ f r) :
    RT.ResourceMonotone (fun r ↦ sSupOn f W (RT.augSet U r)) := by
  rw [RT.resourceMonotone_iff_monotone]
  intro ⟨s⟩ ⟨r⟩ hrs
  have hVal := RT.enhSet_monotone_sSupOn hW hf (RT.augSet_monotone U hrs)
  simpa [RT.image_val_image_toRes] using hVal

/-- Set-level `U`-preimage map `↑_U(S) = ⋃ s ∈ S, {x | s ∈ U ⊠ {x}}` (Definition 22, Proposition
43). -/
def degPreimageSet (U S : Set R) : Set R := {x : R | ∃ s ∈ S, s ∈ RT.comb U {x}}

theorem degPreimageSet_def (U S : Set R) :
    RT.degPreimageSet U S = {x : R | ∃ s ∈ S, s ∈ RT.comb U {x}} := by rfl

@[simp]
theorem mem_degPreimageSet_iff {U S : Set R} {x : R} :
    x ∈ RT.degPreimageSet U S ↔ ∃ s ∈ S, s ∈ RT.comb U {x} := by rfl

theorem degPreimageSet_mono (U : Set R) {S T : Set R} (hST : S ⊆ T) :
    RT.degPreimageSet U S ⊆ RT.degPreimageSet U T := by
  intro x hx
  rw [RT.mem_degPreimageSet_iff] at hx ⊢
  rcases hx with ⟨s, hs, hxs⟩
  exact ⟨s, hST hs, hxs⟩

theorem degPreimageSet_comp (V W S : Set R) :
    RT.degPreimageSet V (RT.degPreimageSet W S) = RT.degPreimageSet (RT.comb W V) S := by
  ext x
  simp only [mem_degPreimageSet_iff]
  constructor
  · rintro ⟨y, ⟨s, hs, hsy⟩, hyx⟩
    refine ⟨s, hs, ?_⟩
    rw [RT.comb_assoc]
    exact RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hyx) hsy
  · rintro ⟨s, hs, hsx⟩
    rw [RT.comb_assoc, RT.mem_comb_iff] at hsx
    rcases hsx with ⟨w, hw, y, hy, hswy⟩
    exact ⟨y, ⟨s, hs, RT.comb_mono (singleton_subset_iff.mpr hw) Subset.rfl hswy⟩, hy⟩

theorem degPreimageSet_comm (V W S : Set R) :
    RT.degPreimageSet V (RT.degPreimageSet W S) = RT.degPreimageSet W (RT.degPreimageSet V S) := by
  rw [RT.degPreimageSet_comp, RT.degPreimageSet_comp, RT.comb_comm]

@[simp]
theorem degPreimageSet_free (S : Set R) :
    RT.degPreimageSet RT.free S = RT.freePreimageSet S := by
  ext x
  rw [RT.mem_degPreimageSet_iff, RT.mem_freePreimageSet_iff]
  simp [RT.convGe_def]

/-- **Proposition 43**: for any `U ⊆ R`, the `U`-preimage map `↑_U` is order-preserving on
`DegSet RT.Res`. -/
theorem degSet_degPreimageSet_monotone (U : Set R) :
    Monotone (fun S : DegSet RT.Res ↦
      RT.toDegResSet (RT.degPreimageSet U (Res.val '' toDegSet.symm S))) := by
  intro T S hTS
  rw [toDegResSet_le_iff, RT.degGe_iff_freePreimageSet_subset]
  have hSub : RT.freePreimageSet (Res.val '' toDegSet.symm S) ⊆
      RT.freePreimageSet (Res.val '' toDegSet.symm T) := by
    rw [← RT.degGe_iff_freePreimageSet_subset, RT.image_toRes_image_val, RT.image_toRes_image_val]
    exact hTS
  rw [← RT.degPreimageSet_free, RT.degPreimageSet_comm, RT.degPreimageSet_free,
    ← RT.degPreimageSet_free (RT.degPreimageSet U _), RT.degPreimageSet_comm,
    RT.degPreimageSet_free]
  exact RT.degPreimageSet_mono U hSub

/-- Target monotone `f_W-min ∘ ↑_U` obtained via the degradation mediating map
(`sections/Translating_Monotones.tex`, lines 426–432, Eq. (72)). -/
theorem resourceMonotone_sInfOn_degPreimage (U : Set R) {W : Set R} (hW : RT.IsDownwardClosed W)
    {f : R → EReal} (hf : ∀ ⦃r s : R⦄, r ∈ W → s ∈ W → RT.convGe r s → f s ≤ f r) :
    RT.ResourceMonotone (fun r ↦ sInfOn f W (RT.degPreimageSet U {r})) := by
  rw [RT.resourceMonotone_iff_monotone]
  intro ⟨s⟩ ⟨r⟩ hrs
  have hSing : RT.toDegResSet {s} ≤ RT.toDegResSet {r} := by
    rw [toDegResSet_le_iff]
    exact (RT.degGe_singleton_iff r s).mpr hrs
  have hMed := RT.degSet_degPreimageSet_monotone U hSing
  have hVal := RT.degSet_monotone_sInfOn hW hf hMed
  simpa [RT.image_val_image_toRes] using hVal

end WithinResourceTheory

/-! ### Section 4.2: Resource Theories of `k`-Distinguishability and `k`-Contractions -/

section Distinguishability

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

/-- Deterministic resource combination: every pair of singletons combines to a singleton
(Definition 46). -/
def IsDeterministicComb : Prop :=
  ∀ r s : R, ∃ c : R, RT.comb {r} {s} = {c}

theorem isDeterministicComb_def :
    RT.IsDeterministicComb ↔ ∀ r s : R, ∃ c : R, RT.comb {r} {s} = {c} := by
  rfl

/-- Deterministic binary combination operation `r ⊠ s : R` extracted from `IsDeterministicComb`. -/
noncomputable def detMul (hDet : RT.IsDeterministicComb) (r s : R) : R :=
  (hDet r s).choose

@[simp]
theorem comb_singleton_eq_detMul (hDet : RT.IsDeterministicComb) (r s : R) :
    RT.comb {r} {s} = {RT.detMul hDet r s} :=
  (hDet r s).choose_spec

theorem mem_comb_singleton_iff_eq_detMul (hDet : RT.IsDeterministicComb) {r s x : R} :
    x ∈ RT.comb {r} {s} ↔ x = RT.detMul hDet r s := by
  rw [RT.comb_singleton_eq_detMul hDet, mem_singleton_iff]

theorem detMul_comm (hDet : RT.IsDeterministicComb) (r s : R) :
    RT.detMul hDet r s = RT.detMul hDet s r := by
  apply singleton_eq_singleton_iff.mp
  rw [← RT.comb_singleton_eq_detMul hDet, ← RT.comb_singleton_eq_detMul hDet, RT.comb_comm]

theorem detMul_assoc (hDet : RT.IsDeterministicComb) (r s t : R) :
    RT.detMul hDet (RT.detMul hDet r s) t = RT.detMul hDet r (RT.detMul hDet s t) := by
  apply singleton_eq_singleton_iff.mp
  rw [← RT.comb_singleton_eq_detMul hDet, ← RT.comb_singleton_eq_detMul hDet r s, RT.comb_assoc,
    RT.comb_singleton_eq_detMul hDet s t, RT.comb_singleton_eq_detMul hDet]

theorem convGe_iff_exists_free_detMul (hDet : RT.IsDeterministicComb) (r s : R) :
    RT.convGe r s ↔ ∃ t ∈ RT.free, RT.detMul hDet t r = s := by
  rw [RT.convGe_def, RT.mem_comb_iff]
  simp [RT.comb_singleton_eq_detMul hDet, eq_comm]

/-- Whenever `Nonempty R` and `RT.IsDeterministicComb`, there is a unique element `e : R` such that
`RT.neutral = {e}` (and `e ∈ RT.free`). -/
theorem existsUnique_neutral_singleton [hR : Nonempty R] (hDet : RT.IsDeterministicComb) :
    ∃! e : R, RT.neutral = {e} := by
  obtain ⟨r₀⟩ := hR
  have hr₀ : r₀ ∈ RT.comb RT.neutral {r₀} := by
    rw [RT.neutral_comb]
    exact mem_singleton r₀
  rw [RT.mem_comb_iff] at hr₀
  rcases hr₀ with ⟨e, he, _, _, _⟩
  have hSub_eq : ∀ e' ∈ RT.neutral, e' = e := by
    intro e' he'
    have h₁ : RT.detMul hDet e' e = e := by
      have hsub : ({RT.detMul hDet e' e} : Set R) ⊆ {e} := calc
        ({RT.detMul hDet e' e} : Set R) = RT.comb {e'} {e} :=
          (RT.comb_singleton_eq_detMul hDet e' e).symm
        _ ⊆ RT.comb RT.neutral {e} := RT.comb_mono (singleton_subset_iff.mpr he') Subset.rfl
        _ = {e} := RT.neutral_comb {e}
      exact singleton_subset_iff.mp hsub
    have h₂ : RT.detMul hDet e e' = e' := by
      have hsub : ({RT.detMul hDet e e'} : Set R) ⊆ {e'} := calc
        ({RT.detMul hDet e e'} : Set R) = RT.comb {e} {e'} :=
          (RT.comb_singleton_eq_detMul hDet e e').symm
        _ ⊆ RT.comb RT.neutral {e'} := RT.comb_mono (singleton_subset_iff.mpr he) Subset.rfl
        _ = {e'} := RT.neutral_comb {e'}
      exact singleton_subset_iff.mp hsub
    rw [← h₂, RT.detMul_comm hDet e e', h₁]
  have hNeutral : RT.neutral = {e} := by
    ext x
    exact ⟨fun hx ↦ mem_singleton_iff.mpr (hSub_eq x hx), fun hx ↦ mem_singleton_iff.mp hx ▸ he⟩
  refine ⟨e, hNeutral, fun e' he' ↦ ?_⟩
  exact singleton_eq_singleton_iff.mp (he'.symm.trans hNeutral)

/-- Unique neutral element `e : R` of a nonempty deterministic resource theory. -/
noncomputable def detNeutral [Nonempty R] (hDet : RT.IsDeterministicComb) : R :=
  (RT.existsUnique_neutral_singleton hDet).exists.choose

theorem neutral_eq_singleton_detNeutral [Nonempty R] (hDet : RT.IsDeterministicComb) :
    RT.neutral = {RT.detNeutral hDet} :=
  (RT.existsUnique_neutral_singleton hDet).exists.choose_spec

theorem detNeutral_mem_neutral [Nonempty R] (hDet : RT.IsDeterministicComb) :
    RT.detNeutral hDet ∈ RT.neutral := by
  rw [RT.neutral_eq_singleton_detNeutral hDet]
  exact mem_singleton _

theorem detNeutral_mem_free [Nonempty R] (hDet : RT.IsDeterministicComb) :
    RT.detNeutral hDet ∈ RT.free :=
  RT.neutral_subset_free (RT.detNeutral_mem_neutral hDet)

@[simp]
theorem detMul_detNeutral_left [Nonempty R] (hDet : RT.IsDeterministicComb) (r : R) :
    RT.detMul hDet (RT.detNeutral hDet) r = r := by
  apply singleton_eq_singleton_iff.mp
  rw [← RT.comb_singleton_eq_detMul hDet, ← RT.neutral_eq_singleton_detNeutral hDet,
    RT.neutral_comb]

@[simp]
theorem detMul_detNeutral_right [Nonempty R] (hDet : RT.IsDeterministicComb) (r : R) :
    RT.detMul hDet r (RT.detNeutral hDet) = r := by
  rw [RT.detMul_comm hDet, RT.detMul_detNeutral_left hDet]

/-- Set of constant free `k`-tuples `R^{(k)}_{cons,free} = {(r, …, r) | r ∈ R_free}`
(Remark 47, Eq. (78)). -/
def constFreeTuples (k : ℕ) : Set (Fin k → R) :=
  {x : Fin k → R | ∃ r ∈ RT.free, ∀ i : Fin k, x i = r}

theorem constFreeTuples_def (k : ℕ) :
    RT.constFreeTuples k = {x : Fin k → R | ∃ r ∈ RT.free, ∀ i : Fin k, x i = r} := by
  rfl

@[simp]
theorem mem_constFreeTuples_iff {k : ℕ} {x : Fin k → R} :
    x ∈ RT.constFreeTuples k ↔ ∃ r ∈ RT.free, ∀ i : Fin k, x i = r := by
  rfl

/-- Remark 47 (Eq. (78)): `R^{(k)}_{cons,free} = R^{(k)}_cons ∩ R_free^k`
whenever `0 < k`. -/
theorem constFreeTuples_eq_inter (k : ℕ) (hk : 0 < k) :
    RT.constFreeTuples k = constTuples k R ∩ {x : Fin k → R | ∀ i : Fin k, x i ∈ RT.free} := by
  ext x
  simp only [mem_constFreeTuples_iff, mem_inter_iff, mem_constTuples_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hx⟩
    exact ⟨⟨r, hx⟩, fun i ↦ (hx i).symm ▸ hr⟩
  · rintro ⟨⟨r, hx⟩, hfree⟩
    exact ⟨r, hx ⟨0, hk⟩ ▸ hfree ⟨0, hk⟩, hx⟩

private def tupleComb (hDet : RT.IsDeterministicComb) (k : ℕ)
    (S T : Set (Fin k → R)) : Set (Fin k → R) :=
  {z : Fin k → R | ∃ x ∈ S, ∃ y ∈ T, ∀ i : Fin k, z i = RT.detMul hDet (x i) (y i)}

private def tupleNeutral (k : ℕ) : Set (Fin k → R) :=
  {x : Fin k → R | ∀ i : Fin k, x i ∈ RT.neutral}

private lemma tupleComb_comm (hDet : RT.IsDeterministicComb) (k : ℕ) (S T : Set (Fin k → R)) :
    RT.tupleComb hDet k S T = RT.tupleComb hDet k T S := by
  ext z
  simp only [tupleComb, mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨y, hy, x, hx, fun i ↦ by rw [hz i, RT.detMul_comm]⟩,
    fun ⟨y, hy, x, hx, hz⟩ ↦ ⟨x, hx, y, hy, fun i ↦ by rw [hz i, RT.detMul_comm]⟩⟩

private lemma tupleComb_assoc (hDet : RT.IsDeterministicComb) (k : ℕ)
    (S T U : Set (Fin k → R)) :
    RT.tupleComb hDet k (RT.tupleComb hDet k S T) U =
      RT.tupleComb hDet k S (RT.tupleComb hDet k T U) := by
  ext w
  simp only [tupleComb, mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨x, hx, y, hy, huxy⟩, z, hz, hw⟩
    refine ⟨x, hx, fun i ↦ RT.detMul hDet (y i) (z i), ⟨y, hy, z, hz, fun _ ↦ rfl⟩, fun i ↦ ?_⟩
    rw [hw i, huxy i, RT.detMul_assoc]
  · rintro ⟨x, hx, v, ⟨y, hy, z, hz, hvyz⟩, hw⟩
    refine ⟨fun i ↦ RT.detMul hDet (x i) (y i), ⟨x, hx, y, hy, fun _ ↦ rfl⟩, z, hz, fun i ↦ ?_⟩
    rw [hw i, hvyz i, ← RT.detMul_assoc]

private lemma tupleComb_eq_biUnion (hDet : RT.IsDeterministicComb) (k : ℕ)
    (S T : Set (Fin k → R)) :
    RT.tupleComb hDet k S T = ⋃ x ∈ S, ⋃ y ∈ T, RT.tupleComb hDet k {x} {y} := by
  ext z
  simp [tupleComb]

private lemma ext_rt {α : Type*} {RT₁ RT₂ : UniversallyCombinableResourceTheory α}
    (hFree : RT₁.free = RT₂.free) (hComb : RT₁.comb = RT₂.comb)
    (hNeut : RT₁.neutral = RT₂.neutral) : RT₁ = RT₂ := by
  cases RT₁; cases RT₂
  dsimp at hFree hComb hNeut
  subst hFree hComb hNeut
  rfl

/-- **Definition 46**: unconstrained `k`-distinguishability resource theory
`(R^{(k)}_cons, R^{(k)}, ⊠)` for `0 < k`. -/
def unconstrainedDistinguishabilityRT (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k) :
    UniversallyCombinableResourceTheory (Fin k → R) where
  free := constTuples k R
  comb := RT.tupleComb hDet k
  neutral := RT.tupleNeutral k
  neutral_subset_free x hx := by
    let _ : Nonempty R := ⟨x ⟨0, hk⟩⟩
    refine ⟨RT.detNeutral hDet, fun i ↦ ?_⟩
    have hi : x i ∈ RT.neutral := hx i
    rwa [RT.neutral_eq_singleton_detNeutral hDet, mem_singleton_iff] at hi
  comb_comm := RT.tupleComb_comm hDet k
  comb_assoc := RT.tupleComb_assoc hDet k
  neutral_comb S := by
    ext s
    simp only [tupleComb, tupleNeutral, mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, y, hy, hs⟩
      let _ : Nonempty R := ⟨y ⟨0, hk⟩⟩
      have hEq : s = y := funext fun i ↦ by
        have hei : e i = RT.detNeutral hDet := by
          have := he i
          rwa [RT.neutral_eq_singleton_detNeutral hDet, mem_singleton_iff] at this
        rw [hs i, hei, RT.detMul_detNeutral_left]
      exact hEq ▸ hy
    · intro hs
      let _ : Nonempty R := ⟨s ⟨0, hk⟩⟩
      refine ⟨fun _ ↦ RT.detNeutral hDet, fun _ ↦ RT.detNeutral_mem_neutral hDet, s, hs,
        fun i ↦ (RT.detMul_detNeutral_left hDet (s i)).symm⟩
  free_comb_free_subset := by
    rintro z ⟨x, ⟨r₁, hx⟩, y, ⟨r₂, hy⟩, hz⟩
    exact ⟨RT.detMul hDet r₁ r₂, fun i ↦ by rw [hz i, hx i, hy i]⟩
  comb_eq_biUnion := RT.tupleComb_eq_biUnion hDet k

/-- Unconstrained `k`-distinguishability resource theory for all `k : ℕ` (including `k = 0`) when
`Nonempty R`. -/
noncomputable def unconstrainedDistinguishabilityRTOfNonempty [Nonempty R]
    (hDet : RT.IsDeterministicComb) (k : ℕ) :
    UniversallyCombinableResourceTheory (Fin k → R) where
  free := constTuples k R
  comb := RT.tupleComb hDet k
  neutral := {fun _ ↦ RT.detNeutral hDet}
  neutral_subset_free := singleton_subset_iff.mpr ⟨RT.detNeutral hDet, fun _ ↦ rfl⟩
  comb_comm := RT.tupleComb_comm hDet k
  comb_assoc := RT.tupleComb_assoc hDet k
  neutral_comb S := by
    ext s
    simp only [tupleComb, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hs⟩ ↦ ?_,
      fun hs ↦ ⟨s, hs, fun i ↦ (RT.detMul_detNeutral_left hDet (s i)).symm⟩⟩
    have hEq : s = y := funext fun i ↦ by rw [hs i, RT.detMul_detNeutral_left]
    exact hEq ▸ hy
  free_comb_free_subset := by
    rintro z ⟨x, ⟨r₁, hx⟩, y, ⟨r₂, hy⟩, hz⟩
    exact ⟨RT.detMul hDet r₁ r₂, fun i ↦ by rw [hz i, hx i, hy i]⟩
  comb_eq_biUnion := RT.tupleComb_eq_biUnion hDet k

private lemma constFreeTuples_comb_subset (hDet : RT.IsDeterministicComb) (k : ℕ) :
    RT.tupleComb hDet k (RT.constFreeTuples k) (RT.constFreeTuples k) ⊆ RT.constFreeTuples k := by
  rintro z ⟨x, ⟨r₁, hr₁, hx⟩, y, ⟨r₂, hr₂, hy⟩, hz⟩
  have hmul : RT.detMul hDet r₁ r₂ ∈ RT.free := singleton_subset_iff.mp <| by
    rw [← RT.comb_singleton_eq_detMul hDet]
    exact RT.comb_subset_free (singleton_subset_iff.mpr hr₁) (singleton_subset_iff.mpr hr₂)
  exact ⟨RT.detMul hDet r₁ r₂, hmul, fun i ↦ by rw [hz i, hx i, hy i]⟩

/-- **Remark 47 (Eq. (78))**: constrained `k`-distinguishability resource theory
`(R^{(k)}_{cons,free}, R^{(k)}, ⊠)` for `0 < k`. -/
def constrainedDistinguishabilityRT (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k) :
    UniversallyCombinableResourceTheory (Fin k → R) where
  free := RT.constFreeTuples k
  comb := RT.tupleComb hDet k
  neutral := RT.tupleNeutral k
  neutral_subset_free x hx := by
    let _ : Nonempty R := ⟨x ⟨0, hk⟩⟩
    refine ⟨RT.detNeutral hDet, RT.detNeutral_mem_free hDet, fun i ↦ ?_⟩
    have hi : x i ∈ RT.neutral := hx i
    rwa [RT.neutral_eq_singleton_detNeutral hDet, mem_singleton_iff] at hi
  comb_comm := RT.tupleComb_comm hDet k
  comb_assoc := RT.tupleComb_assoc hDet k
  neutral_comb := (RT.unconstrainedDistinguishabilityRT hDet k hk).neutral_comb
  free_comb_free_subset := RT.constFreeTuples_comb_subset hDet k
  comb_eq_biUnion := RT.tupleComb_eq_biUnion hDet k

/-- Constrained `k`-distinguishability resource theory for all `k : ℕ` when `Nonempty R`. -/
noncomputable def constrainedDistinguishabilityRTOfNonempty [Nonempty R]
    (hDet : RT.IsDeterministicComb) (k : ℕ) :
    UniversallyCombinableResourceTheory (Fin k → R) where
  free := RT.constFreeTuples k
  comb := RT.tupleComb hDet k
  neutral := {fun _ ↦ RT.detNeutral hDet}
  neutral_subset_free :=
    singleton_subset_iff.mpr ⟨RT.detNeutral hDet, RT.detNeutral_mem_free hDet, fun _ ↦ rfl⟩
  comb_comm := RT.tupleComb_comm hDet k
  comb_assoc := RT.tupleComb_assoc hDet k
  neutral_comb := (RT.unconstrainedDistinguishabilityRTOfNonempty hDet k).neutral_comb
  free_comb_free_subset := RT.constFreeTuples_comb_subset hDet k
  comb_eq_biUnion := RT.tupleComb_eq_biUnion hDet k

@[simp]
theorem unconstrainedDistinguishabilityRT_free (hDet : RT.IsDeterministicComb) (k : ℕ)
    (hk : 0 < k) :
    (RT.unconstrainedDistinguishabilityRT hDet k hk).free = constTuples k R := by rfl

@[simp]
theorem constrainedDistinguishabilityRT_free (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k) :
    (RT.constrainedDistinguishabilityRT hDet k hk).free = RT.constFreeTuples k := by rfl

@[simp]
theorem unconstrainedDistinguishabilityRT_comb_singleton (hDet : RT.IsDeterministicComb) (k : ℕ)
    (hk : 0 < k) (p q : Fin k → R) :
    (RT.unconstrainedDistinguishabilityRT hDet k hk).comb {p} {q} =
      {fun j ↦ RT.detMul hDet (p j) (q j)} := by
  ext z
  rw [mem_singleton_iff, funext_iff]
  change (∃ x ∈ ({p} : Set (Fin k → R)), ∃ y ∈ ({q} : Set (Fin k → R)),
    ∀ i : Fin k, z i = RT.detMul hDet (x i) (y i)) ↔ _
  simp only [mem_singleton_iff, exists_eq_left]

@[simp]
theorem constrainedDistinguishabilityRT_comb_singleton (hDet : RT.IsDeterministicComb) (k : ℕ)
    (hk : 0 < k) (p q : Fin k → R) :
    (RT.constrainedDistinguishabilityRT hDet k hk).comb {p} {q} =
      {fun j ↦ RT.detMul hDet (p j) (q j)} :=
  RT.unconstrainedDistinguishabilityRT_comb_singleton hDet k hk p q

@[simp]
theorem unconstrainedDistinguishabilityRT_neutral_of_nonempty [Nonempty R]
    (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k) :
    (RT.unconstrainedDistinguishabilityRT hDet k hk).neutral = {fun _ ↦ RT.detNeutral hDet} := by
  ext x
  change (∀ i : Fin k, x i ∈ RT.neutral) ↔ x = fun _ ↦ RT.detNeutral hDet
  rw [RT.neutral_eq_singleton_detNeutral hDet, funext_iff]
  simp

@[simp]
theorem constrainedDistinguishabilityRT_neutral_of_nonempty [Nonempty R]
    (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k) :
    (RT.constrainedDistinguishabilityRT hDet k hk).neutral = {fun _ ↦ RT.detNeutral hDet} :=
  RT.unconstrainedDistinguishabilityRT_neutral_of_nonempty hDet k hk

/-- Conversion characterization in `unconstrainedDistinguishabilityRT`. -/
theorem unconstrainedDistinguishabilityRT_convGe_iff (hDet : RT.IsDeterministicComb) (k : ℕ)
    (hk : 0 < k) (x y : Fin k → R) :
    (RT.unconstrainedDistinguishabilityRT hDet k hk).convGe x y ↔
      ∃ u : R, ∀ i : Fin k, y i = RT.detMul hDet u (x i) := by
  rw [convGe_def]
  change (∃ c ∈ constTuples k R, ∃ x' ∈ ({x} : Set (Fin k → R)),
    ∀ i : Fin k, y i = RT.detMul hDet (c i) (x' i)) ↔ _
  simp only [mem_constTuples_iff, mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨c, ⟨u, hc⟩, hy⟩ ↦ ⟨u, fun i ↦ by rw [hy i, hc i]⟩,
    fun ⟨u, hy⟩ ↦ ⟨fun _ ↦ u, ⟨u, fun _ ↦ rfl⟩, hy⟩⟩

/-- Conversion characterization in `constrainedDistinguishabilityRT`. -/
theorem constrainedDistinguishabilityRT_convGe_iff (hDet : RT.IsDeterministicComb) (k : ℕ)
    (hk : 0 < k) (x y : Fin k → R) :
    (RT.constrainedDistinguishabilityRT hDet k hk).convGe x y ↔
      ∃ u ∈ RT.free, ∀ i : Fin k, y i = RT.detMul hDet u (x i) := by
  rw [convGe_def]
  change (∃ c ∈ RT.constFreeTuples k, ∃ x' ∈ ({x} : Set (Fin k → R)),
    ∀ i : Fin k, y i = RT.detMul hDet (c i) (x' i)) ↔ _
  simp only [mem_constFreeTuples_iff, mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨c, ⟨u, hu, hc⟩, hy⟩ ↦ ⟨u, hu, fun i ↦ by rw [hy i, hc i]⟩,
    fun ⟨u, hu, hy⟩ ↦ ⟨fun _ ↦ u, ⟨u, hu, fun _ ↦ rfl⟩, hy⟩⟩

/-- When `RT.free = univ`, constrained and unconstrained `k`-distinguishability coincide
(Remark 47, Eq. (78)). -/
theorem constrainedDistinguishabilityRT_eq_unconstrained_of_free_univ
    (hDet : RT.IsDeterministicComb) (hFree : RT.free = univ) (k : ℕ) (hk : 0 < k) :
    RT.constrainedDistinguishabilityRT hDet k hk =
      RT.unconstrainedDistinguishabilityRT hDet k hk := by
  refine ext_rt ?_ rfl rfl
  ext x
  simp [hFree]

/-- A `k`-contraction is a resource monotone in unconstrained `k`-distinguishability
(Definition 46). -/
def IsKContraction (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (f : (Fin k → R) → EReal) : Prop :=
  (RT.unconstrainedDistinguishabilityRT hDet k hk).ResourceMonotone f

theorem isKContraction_def (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (f : (Fin k → R) → EReal) :
    RT.IsKContraction hDet k hk f ↔
      (RT.unconstrainedDistinguishabilityRT hDet k hk).ResourceMonotone f := by rfl

/-- Explicit data-processing characterization of `IsKContraction`. -/
theorem isKContraction_iff (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (f : (Fin k → R) → EReal) :
    RT.IsKContraction hDet k hk f ↔
      ∀ (x : Fin k → R) (u : R), f (fun i ↦ RT.detMul hDet u (x i)) ≤ f x := by
  rw [RT.isKContraction_def, resourceMonotone_iff_monotone]
  constructor
  · intro hf x u
    have hle : (RT.unconstrainedDistinguishabilityRT hDet k hk).toRes
        (fun i ↦ RT.detMul hDet u (x i)) ≤
        (RT.unconstrainedDistinguishabilityRT hDet k hk).toRes x := by
      rw [toRes_apply, toRes_apply, res_le_iff, RT.unconstrainedDistinguishabilityRT_convGe_iff]
      exact ⟨u, fun _ ↦ rfl⟩
    exact hf hle
  · rintro hf ⟨y⟩ ⟨x⟩ hxy
    rw [res_le_iff, RT.unconstrainedDistinguishabilityRT_convGe_iff hDet k hk] at hxy
    rcases hxy with ⟨u, hu⟩
    have hy : y = fun i ↦ RT.detMul hDet u (x i) := funext hu
    dsimp only; rw [hy]; exact hf x u

/-- A contraction (`2`-contraction) is a resource monotone in unconstrained `2`-distinguishability
(Definition 46). -/
def IsContraction (hDet : RT.IsDeterministicComb) (f : (Fin 2 → R) → EReal) : Prop :=
  RT.IsKContraction hDet 2 (by decide) f

theorem isContraction_def (hDet : RT.IsDeterministicComb) (f : (Fin 2 → R) → EReal) :
    RT.IsContraction hDet f ↔ RT.IsKContraction hDet 2 (by decide) f := by rfl

/-- Explicit pair data-processing inequality for `IsContraction`
(Eq. (73)). -/
theorem isContraction_iff (hDet : RT.IsDeterministicComb) (f : (Fin 2 → R) → EReal) :
    RT.IsContraction hDet f ↔
      ∀ r s u : R, f ![RT.detMul hDet u r, RT.detMul hDet u s] ≤ f ![r, s] := by
  rw [RT.isContraction_def, RT.isKContraction_iff hDet 2 (by decide)]
  constructor
  · intro hf r s u
    have hEq : (fun i : Fin 2 ↦ RT.detMul hDet u (![r, s] i)) =
        ![RT.detMul hDet u r, RT.detMul hDet u s] := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    simpa [hEq] using hf ![r, s] u
  · intro hf x u
    have hx : x = ![x 0, x 1] := by funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    have hux : (fun i : Fin 2 ↦ RT.detMul hDet u (x i)) =
        ![RT.detMul hDet u (x 0), RT.detMul hDet u (x 1)] := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
    rw [hux, hx]; exact hf (x 0) (x 1) u

/-- Every `k`-contraction is also a monotone on `constrainedDistinguishabilityRT`. -/
theorem IsKContraction.resourceMonotone_constrained {hDet : RT.IsDeterministicComb} {k : ℕ}
    {hk : 0 < k} {f : (Fin k → R) → EReal} (hf : RT.IsKContraction hDet k hk f) :
    (RT.constrainedDistinguishabilityRT hDet k hk).ResourceMonotone f := by
  rw [resourceMonotone_iff_monotone]
  rintro ⟨y⟩ ⟨x⟩ hxy
  rw [res_le_iff, RT.constrainedDistinguishabilityRT_convGe_iff hDet k hk] at hxy
  rcases hxy with ⟨u, _, hu⟩
  have hy : y = fun i ↦ RT.detMul hDet u (x i) := funext hu
  dsimp only; rw [hy]; exact ((RT.isKContraction_iff hDet k hk f).mp hf) x u

/-! ### Section 4.2.2: Monotones From Functions Commuting With Free Operations -/

/-- If `Φ : R → R` commutes with free resources (`Φ(t ⊠ r) = t ⊠ Φ(r)` for `t ∈ R_free`), then
`r ↦ ![r, Φ r]` is order-preserving into `unconstrainedDistinguishabilityRT` (`k = 2`). -/
theorem pairWithCommuting_convGe (hDet : RT.IsDeterministicComb) {Φ : R → R}
    (hΦ : ∀ t ∈ RT.free, ∀ r : R, Φ (RT.detMul hDet t r) = RT.detMul hDet t (Φ r)) {r s : R}
    (hrs : RT.convGe r s) :
    (RT.unconstrainedDistinguishabilityRT hDet 2 (by decide)).convGe ![r, Φ r] ![s, Φ s] := by
  obtain ⟨t, ht, rfl⟩ := (RT.convGe_iff_exists_free_detMul hDet r s).mp hrs
  rw [RT.unconstrainedDistinguishabilityRT_convGe_iff hDet 2 (by decide)]
  exact ⟨t, fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => rfl | 1, _ => hΦ t ht r⟩

/-- Bundled `Monotone` version of `r ↦ ![r, Φ r]`
(Section 4.2.2, Eq. (82)). -/
theorem pairWithCommuting_monotone (hDet : RT.IsDeterministicComb) {Φ : R → R}
    (hΦ : ∀ t ∈ RT.free, ∀ r : R, Φ (RT.detMul hDet t r) = RT.detMul hDet t (Φ r)) :
    Monotone (fun x : RT.Res ↦
      (RT.unconstrainedDistinguishabilityRT hDet 2 (by decide)).toRes ![x.val, Φ x.val]) :=
  fun _ _ hrs ↦ RT.pairWithCommuting_convGe hDet hΦ hrs

/-- For any `2`-contraction `f` and any `Φ : R → R` commuting with free elements,
`r ↦ f ![r, Φ r]` is a resource monotone (Section 4.2.2, Eq. (82)). -/
theorem resourceMonotone_of_contraction_commutes (hDet : RT.IsDeterministicComb)
    {f : (Fin 2 → R) → EReal} (hf : RT.IsContraction hDet f) {Φ : R → R}
    (hΦ : ∀ t ∈ RT.free, ∀ r : R, Φ (RT.detMul hDet t r) = RT.detMul hDet t (Φ r)) :
    RT.ResourceMonotone (fun r : R ↦ f ![r, Φ r]) := by
  let RT₂ := RT.unconstrainedDistinguishabilityRT hDet 2 (by decide)
  rw [RT.resourceMonotone_iff_monotone]
  rintro ⟨s⟩ ⟨r⟩ hrs
  have hMono := (RT₂.resourceMonotone_iff_monotone f).mp ((RT.isContraction_def hDet f).mp hf)
  exact hMono (RT.pairWithCommuting_monotone hDet hΦ hrs)

/-- Two-map generalization (Example 45): if both `Φ₁` and `Φ₂`
commute with free elements, `r ↦ f ![Φ₁ r, Φ₂ r]` is a resource monotone. -/
theorem resourceMonotone_of_contraction_two_commuting (hDet : RT.IsDeterministicComb)
    {f : (Fin 2 → R) → EReal} (hf : RT.IsContraction hDet f) {Φ₁ Φ₂ : R → R}
    (hΦ₁ : ∀ t ∈ RT.free, ∀ r : R, Φ₁ (RT.detMul hDet t r) = RT.detMul hDet t (Φ₁ r))
    (hΦ₂ : ∀ t ∈ RT.free, ∀ r : R, Φ₂ (RT.detMul hDet t r) = RT.detMul hDet t (Φ₂ r)) :
    RT.ResourceMonotone (fun r : R ↦ f ![Φ₁ r, Φ₂ r]) := by
  rw [RT.resourceMonotone_iff_monotone]
  rintro ⟨s⟩ ⟨r⟩ hrs; dsimp only
  obtain ⟨t, ht, rfl⟩ := (RT.convGe_iff_exists_free_detMul hDet r s).mp hrs
  rw [hΦ₁ t ht r, hΦ₂ t ht r]
  exact ((RT.isContraction_iff hDet f).mp hf) (Φ₁ r) (Φ₂ r) t

/-! ### Sections 4.2.3 & 4.2.4: Minimal Distinguishability and `k`-Contractions -/

/-- `coordPreimage k i` (`ℰ = Π_i⁻¹`) is order-preserving `(R, ⪰) → DegSet` for constrained
`k`-distinguishability (Section 4.2.4). -/
theorem coordPreimage_degGe_constrained (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (i : Fin k) {r s : R} (hrs : RT.convGe r s) :
    DegGe ((RT.constrainedDistinguishabilityRT hDet k hk).toRes '' coordPreimage k i r)
      ((RT.constrainedDistinguishabilityRT hDet k hk).toRes '' coordPreimage k i s) := by
  obtain ⟨t, ht, htr⟩ := (RT.convGe_iff_exists_free_detMul hDet r s).mp hrs
  rintro _ ⟨x, hx, rfl⟩
  let y : Fin k → R := fun j ↦ RT.detMul hDet t (x j)
  have hy_mem : y ∈ coordPreimage k i s := by
    rw [mem_coordPreimage_iff]; change RT.detMul hDet t (x i) = s
    rw [mem_coordPreimage_iff.mp hx, htr]
  refine ⟨(RT.constrainedDistinguishabilityRT hDet k hk).toRes y,
    mem_image_of_mem _ hy_mem, ?_⟩
  rw [toRes_apply, toRes_apply, res_le_iff, RT.constrainedDistinguishabilityRT_convGe_iff]
  exact ⟨t, ht, fun _ ↦ rfl⟩

/-- `coordPreimage k i` (`ℰ = Π_i⁻¹`) is also order-preserving `(R, ⪰) → DegSet` for unconstrained
`k`-distinguishability. -/
theorem coordPreimage_degGe_unconstrained (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (i : Fin k) {r s : R} (hrs : RT.convGe r s) :
    DegGe ((RT.unconstrainedDistinguishabilityRT hDet k hk).toRes '' coordPreimage k i r)
      ((RT.unconstrainedDistinguishabilityRT hDet k hk).toRes '' coordPreimage k i s) := by
  obtain ⟨t, _, htr⟩ := (RT.convGe_iff_exists_free_detMul hDet r s).mp hrs
  rintro _ ⟨x, hx, rfl⟩
  let y : Fin k → R := fun j ↦ RT.detMul hDet t (x j)
  have hy_mem : y ∈ coordPreimage k i s := by
    rw [mem_coordPreimage_iff]; change RT.detMul hDet t (x i) = s
    rw [mem_coordPreimage_iff.mp hx, htr]
  refine ⟨(RT.unconstrainedDistinguishabilityRT hDet k hk).toRes y,
    mem_image_of_mem _ hy_mem, ?_⟩
  rw [toRes_apply, toRes_apply, res_le_iff, RT.unconstrainedDistinguishabilityRT_convGe_iff]
  exact ⟨t, fun _ ↦ rfl⟩

/-- Restricted preimage `coordPreimageOn k i W_dc` (`ℰ_{W_dc}`, Eq. (90)) is
order-preserving `(R, ⪰) → DegSet` whenever `W_dc` is downward closed in constrained
`k`-distinguishability. -/
theorem coordPreimageOn_degGe_constrained (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    (i : Fin k) {W_dc : Set (Fin k → R)}
    (hW : (RT.constrainedDistinguishabilityRT hDet k hk).IsDownwardClosed W_dc) {r s : R}
    (hrs : RT.convGe r s) :
    DegGe ((RT.constrainedDistinguishabilityRT hDet k hk).toRes '' coordPreimageOn k i W_dc r)
      ((RT.constrainedDistinguishabilityRT hDet k hk).toRes '' coordPreimageOn k i W_dc s) := by
  let RTc := RT.constrainedDistinguishabilityRT hDet k hk
  have hWLow : IsLowerSet (RTc.toRes '' W_dc) := (RTc.isDownwardClosed_iff_isLowerSet W_dc).mp hW
  obtain ⟨t, ht, htr⟩ := (RT.convGe_iff_exists_free_detMul hDet r s).mp hrs
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_coordPreimageOn_iff] at hx
  let y : Fin k → R := fun j ↦ RT.detMul hDet t (x j)
  have hle : RTc.toRes y ≤ RTc.toRes x := by
    rw [toRes_apply, toRes_apply, res_le_iff, RT.constrainedDistinguishabilityRT_convGe_iff]
    exact ⟨t, ht, fun _ ↦ rfl⟩
  have hyW : y ∈ W_dc := by
    rcases hWLow hle (mem_image_of_mem _ hx.2) with ⟨z, hz, hzy⟩; cases hzy; exact hz
  have hy_mem : y ∈ coordPreimageOn k i W_dc s := by
    rw [mem_coordPreimageOn_iff]; refine ⟨?_, hyW⟩
    change RT.detMul hDet t (x i) = s; rw [hx.1, htr]
  exact ⟨RTc.toRes y, mem_image_of_mem _ hy_mem, hle⟩

/-- **Lemma 52 (downward closed part, Eq. (91))**: if each `S i ⊆ R` is downward closed in `RT`,
then `{x : Fin k → R | ∀ i, x i ∈ S i}` is downward closed in
`RT.constrainedDistinguishabilityRT hDet k hk`. -/
theorem isDownwardClosed_pi_constrained (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    {S : Fin k → Set R} (hS : ∀ i : Fin k, RT.IsDownwardClosed (S i)) :
    (RT.constrainedDistinguishabilityRT hDet k hk).IsDownwardClosed
      {x : Fin k → R | ∀ i : Fin k, x i ∈ S i} := by
  rw [isDownwardClosed_iff_isLowerSet]
  rintro ⟨x⟩ ⟨y⟩ hle ⟨x', hx, hxx⟩; cases hxx
  rw [res_le_iff, RT.constrainedDistinguishabilityRT_convGe_iff] at hle
  rcases hle with ⟨u, hu, huy⟩
  refine ⟨y, fun i ↦ ?_, rfl⟩
  have hLow : IsLowerSet (RT.toRes '' S i) := (RT.isDownwardClosed_iff_isLowerSet (S i)).mp (hS i)
  have hlei : RT.toRes (y i) ≤ RT.toRes (x i) := by
    rw [toRes_apply, toRes_apply, res_le_iff, RT.convGe_iff_exists_free_detMul hDet]
    exact ⟨u, hu, (huy i).symm⟩
  rcases hLow hlei (mem_image_of_mem _ (hx i)) with ⟨z, hz, hzy⟩; cases hzy; exact hz

/-- **Lemma 52 (upward closed part, Eq. (91))**: if each `S i ⊆ R` is upward closed in `RT`,
then `{x : Fin k → R | ∀ i, x i ∈ S i}` is upward closed in
`RT.constrainedDistinguishabilityRT hDet k hk`. -/
theorem isUpwardClosed_pi_constrained (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    {S : Fin k → Set R} (hS : ∀ i : Fin k, RT.IsUpwardClosed (S i)) :
    (RT.constrainedDistinguishabilityRT hDet k hk).IsUpwardClosed
      {x : Fin k → R | ∀ i : Fin k, x i ∈ S i} := by
  rw [isUpwardClosed_iff_isUpperSet]
  rintro ⟨x⟩ ⟨y⟩ hle ⟨x', hx, hxx⟩; cases hxx
  rw [res_le_iff, RT.constrainedDistinguishabilityRT_convGe_iff] at hle
  rcases hle with ⟨u, hu, hux⟩
  refine ⟨y, fun i ↦ ?_, rfl⟩
  have hUpp : IsUpperSet (RT.toRes '' S i) := (RT.isUpwardClosed_iff_isUpperSet (S i)).mp (hS i)
  have hlei : RT.toRes (x i) ≤ RT.toRes (y i) := by
    rw [toRes_apply, toRes_apply, res_le_iff, RT.convGe_iff_exists_free_detMul hDet]
    exact ⟨u, hu, (hux i).symm⟩
  rcases hUpp hlei (mem_image_of_mem _ (hx i)) with ⟨z, hz, hzy⟩; cases hzy; exact hz

/-- Remark after Lemma 52 (`sections/Translating_Monotones.tex`, lines 804–806): whenever `2 ≤
k` and `RT.free`
contains two distinct elements, `RT.constFreeTuples k` is downward closed in constrained
`k`-distinguishability yet not of Cartesian product form. -/
theorem constFreeTuples_not_eq_pi {k : ℕ} (hk : 2 ≤ k) {r₁ r₂ : R} (hr₁ : r₁ ∈ RT.free)
    (hr₂ : r₂ ∈ RT.free) (hne : r₁ ≠ r₂) :
    ¬ ∃ S : Fin k → Set R, RT.constFreeTuples k = {x : Fin k → R | ∀ i : Fin k, x i ∈ S i} := by
  rintro ⟨S, hEq⟩
  have h₁ : (fun _ : Fin k ↦ r₁) ∈ {x : Fin k → R | ∀ i : Fin k, x i ∈ S i} := by
    rw [← hEq, mem_constFreeTuples_iff]; exact ⟨r₁, hr₁, fun _ ↦ rfl⟩
  have h₂ : (fun _ : Fin k ↦ r₂) ∈ {x : Fin k → R | ∀ i : Fin k, x i ∈ S i} := by
    rw [← hEq, mem_constFreeTuples_iff]; exact ⟨r₂, hr₂, fun _ ↦ rfl⟩
  let z : Fin k → R := fun i ↦ if i.val = 0 then r₁ else r₂
  have hz_pi : z ∈ {x : Fin k → R | ∀ i : Fin k, x i ∈ S i} := fun i ↦ by
    dsimp [z]; split_ifs with h0
    · exact h₁ i
    · exact h₂ i
  rw [← hEq, mem_constFreeTuples_iff] at hz_pi
  rcases hz_pi with ⟨r, _, hzr⟩
  exact hne (by simpa [z] using (hzr ⟨0, by omega⟩).trans (hzr ⟨1, by omega⟩).symm)

/-- **Theorem 53 (general coordinate `i : Fin k`)**: for any `k`-contraction `f` and any
`W_dc ⊆ R^{(k)}` downward closed in `RT.constrainedDistinguishabilityRT hDet k hk`,
`r ↦ sInf (f '' coordPreimageOn k i W_dc r)` is a resource monotone on `RT`. -/
theorem resourceMonotone_sInf_coordPreimageOn_index (hDet : RT.IsDeterministicComb) (k : ℕ)
    (hk : 0 < k) (i : Fin k) {f : (Fin k → R) → EReal} (hf : RT.IsKContraction hDet k hk f)
    {W_dc : Set (Fin k → R)}
    (hW : (RT.constrainedDistinguishabilityRT hDet k hk).IsDownwardClosed W_dc) :
    RT.ResourceMonotone (fun r : R ↦ sInf (f '' coordPreimageOn k i W_dc r)) := by
  let RTc := RT.constrainedDistinguishabilityRT hDet k hk
  have hfCon := (RTc.resourceMonotone_iff_monotone f).mp hf.resourceMonotone_constrained
  have hRoot := RTc.degSet_monotone_sInfOn hW (fun ⦃r s⦄ _ _ hxy ↦ @hfCon ⟨s⟩ ⟨r⟩ hxy)
  rw [RT.resourceMonotone_iff_monotone]
  rintro ⟨s⟩ ⟨r⟩ hrs
  have hMed : RTc.toDegResSet (coordPreimage k i s) ≤ RTc.toDegResSet (coordPreimage k i r) := by
    rw [toDegResSet_le_iff]; exact RT.coordPreimage_degGe_constrained hDet k hk i hrs
  have hVal := hRoot hMed
  simpa [RTc.image_val_image_toRes, sInfOn_def, coordPreimageOn_def] using hVal

/-- **Theorem 53**: for any `k`-contraction `f : (Fin k → R) → EReal`
and any subset `W_dc : Set (Fin k → R)` downward closed in
`RT.constrainedDistinguishabilityRT hDet k hk`,
`fun r : R ↦ sInf (f '' coordPreimageOn k ⟨0, hk⟩ W_dc r)` is a resource monotone on `RT`. -/
theorem resourceMonotone_sInf_coordPreimageOn (hDet : RT.IsDeterministicComb) (k : ℕ) (hk : 0 < k)
    {f : (Fin k → R) → EReal} (hf : RT.IsKContraction hDet k hk f) {W_dc : Set (Fin k → R)}
    (hW : (RT.constrainedDistinguishabilityRT hDet k hk).IsDownwardClosed W_dc) :
    RT.ResourceMonotone (fun r : R ↦ sInf (f '' coordPreimageOn k ⟨0, hk⟩ W_dc r)) :=
  RT.resourceMonotone_sInf_coordPreimageOn_index hDet k hk ⟨0, hk⟩ hf hW

/-- **Minimal distinguishability to a downward closed set (Eq. (87))**: for any
`2`-contraction `f` and any downward closed subset `R_dc ⊆ R`, `r ↦ ⨅ s ∈ R_dc, f ![r, s]` is a
resource monotone on `RT`. -/
theorem resourceMonotone_iInf_downwardClosed (hDet : RT.IsDeterministicComb)
    {f : (Fin 2 → R) → EReal} (hf : RT.IsContraction hDet f) {R_dc : Set R}
    (hD : RT.IsDownwardClosed R_dc) :
    RT.ResourceMonotone (fun r : R ↦ ⨅ s ∈ R_dc, f ![r, s]) := by
  have hUniv : RT.IsDownwardClosed (univ : Set R) := by
    rw [RT.isDownwardClosed_iff_isLowerSet]
    exact fun _ _ _ _ ↦ ⟨_, trivial, rfl⟩
  let S : Fin 2 → Set R := ![univ, R_dc]
  have hS : ∀ i : Fin 2, RT.IsDownwardClosed (S i) := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hUniv
    | 1, _ => exact hD
  have hW := RT.isDownwardClosed_pi_constrained hDet 2 (by decide) hS
  have hMono := RT.resourceMonotone_sInf_coordPreimageOn hDet 2 (by decide) hf hW
  have hEq : (fun r : R ↦ ⨅ s ∈ R_dc, f ![r, s]) =
      fun r : R ↦ sInf (f '' coordPreimageOn 2 ⟨0, by decide⟩ {x | ∀ i, x i ∈ S i} r) := by
    funext r
    rw [sInf_image]
    apply le_antisymm
    · refine le_iInf₂ fun x hx ↦ ?_
      rw [mem_coordPreimageOn_iff] at hx
      have hx1 : x 1 ∈ R_dc := hx.2 1
      have hxEq : x = ![r, x 1] := by
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => exact hx.1
        | 1, _ => rfl
      rw [hxEq]
      exact iInf₂_le (x 1) hx1
    · refine le_iInf₂ fun s hs ↦ ?_
      have hmem : ![r, s] ∈ coordPreimageOn 2 ⟨0, by decide⟩ {x | ∀ i, x i ∈ S i} r := by
        rw [mem_coordPreimageOn_iff]
        refine ⟨rfl, fun ⟨i, hi⟩ ↦ ?_⟩
        match i, hi with
        | 0, _ => exact trivial
        | 1, _ => exact hs
      exact iInf₂_le ![r, s] hmem
  rwa [hEq]

/-- **Minimal distinguishability from the free set (Eq. (85))**:
for any `2`-contraction `f`, `r ↦ ⨅ s ∈ RT.free, f ![r, s]` is a resource monotone on `RT`. -/
theorem resourceMonotone_iInf_free (hDet : RT.IsDeterministicComb) {f : (Fin 2 → R) → EReal}
    (hf : RT.IsContraction hDet f) :
    RT.ResourceMonotone (fun r : R ↦ ⨅ s ∈ RT.free, f ![r, s]) := by
  have hFreeDC : RT.IsDownwardClosed RT.free :=
    (RT.isDownwardClosed_iff_comb_free_eq RT.free).mpr RT.comb_free_eq_self
  exact RT.resourceMonotone_iInf_downwardClosed hDet hf hFreeDC

end Distinguishability

end UniversallyCombinableResourceTheory

/-! ### Non-Vacuity Witness on Additive Natural Numbers -/

/-- Additive natural numbers with `0` as the sole free element, witnessing `IsDeterministicComb`
and non-trivial `2`-contraction monotones. -/
private def natAddZeroRT : UniversallyCombinableResourceTheory ℕ where
  free := {0}
  comb S T := {n : ℕ | ∃ a ∈ S, ∃ b ∈ T, a + b = n}
  neutral := {0}
  neutral_subset_free := Subset.rfl
  comb_comm S T := by
    ext n
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by omega⟩,
      fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, by omega⟩⟩
  comb_assoc S T U := by
    ext n
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, by omega⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, by omega⟩
  neutral_comb S := by
    ext n
    simp
  free_comb_free_subset := by
    rintro n ⟨a, rfl, b, rfl, rfl⟩
    exact rfl
  comb_eq_biUnion S T := by
    ext n
    simp [eq_comm]

/-- Non-vacuity witness: `natAddZeroRT` is deterministic (`detNeutral = 0`), and `x ↦ |x₀ - x₁|`
is a `2`-contraction. -/
example : ∃ hDet : natAddZeroRT.IsDeterministicComb,
    natAddZeroRT.detNeutral hDet = 0 ∧
      natAddZeroRT.IsContraction hDet (fun x ↦ ((Int.natAbs ((x 0 : ℤ) - x 1) : ℕ) : EReal)) := by
  have hDet : natAddZeroRT.IsDeterministicComb :=
    fun a b ↦ ⟨a + b, by ext n; simp [natAddZeroRT, eq_comm]⟩
  refine ⟨hDet, ?_, ?_⟩
  · have hN := natAddZeroRT.neutral_eq_singleton_detNeutral hDet
    exact (singleton_eq_singleton_iff.mp hN).symm
  · rw [natAddZeroRT.isContraction_iff hDet]
    intro r s u
    have hmul : ∀ a b : ℕ, natAddZeroRT.detMul hDet a b = a + b := by
      intro a b
      apply singleton_eq_singleton_iff.mp
      rw [← natAddZeroRT.comb_singleton_eq_detMul hDet]
      ext n
      simp [natAddZeroRT, eq_comm]
    simp [hmul]

end Papers.arxiv_1912_07085
