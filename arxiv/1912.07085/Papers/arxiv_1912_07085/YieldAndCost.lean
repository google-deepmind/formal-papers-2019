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

public import Papers.arxiv_1912_07085.ResourceTheory

/-!
# Generalized Resource Yield and Generalized Resource Cost

Formalization of Section 3 (`sections/Yield_and_cost.tex`) of Gonda and Spekkens,
*Monotones in General Resource Theories* (`arXiv:1912.07085v3`), under standard Lean axioms:

1. **Full-domain yield and cost (`fMax`, `fMin`, `yield`, `cost`)**: root optimization functionals
   on `LowerSet RT.Res` and `UpperSet RT.Res`, their monotonicity, and pullbacks along `freeImage`
   and `freePreimage` yielding resource monotones with unpacked supremum and infimum formulas.
2. **Subset-restricted yield and cost (`fMaxOn`, `fMinOn`, `yieldOn`, `costOn`)**: optimizations
   restricted to a subset `W ⊆ R` via `Order.sSupOn` and `Order.sInfOn` (`⊥` and `⊤` on empty
   intersection) and their induced resource monotones.
3. **Relative image/preimage maps and generalized yield and cost (`relImage`, `relPreimage`,
   `genYield`, `genCost`)**: `D`-image (`↓_D`) and `D`-preimage (`↑_D`) maps, set extensions and
   composition laws `↓_S ∘ ↓_T = ↓_{S ⊠ T}` and `↑_S ∘ ↑_T = ↑_{T ⊠ S}`, order-preservation for
   downward closed `D`, generalized yield and cost monotones, and downward closure and enlarged
   resource-theory structure on `S ⊠ R_free`.

## Main declarations

- `UniversallyCombinableResourceTheory.fMax`, `UniversallyCombinableResourceTheory.fMin`,
  `UniversallyCombinableResourceTheory.yield`, `UniversallyCombinableResourceTheory.cost`,
  `UniversallyCombinableResourceTheory.yield_resourceMonotone`,
  `UniversallyCombinableResourceTheory.cost_resourceMonotone`
- `UniversallyCombinableResourceTheory.fMaxOn`, `UniversallyCombinableResourceTheory.fMinOn`,
  `UniversallyCombinableResourceTheory.yieldOn`, `UniversallyCombinableResourceTheory.costOn`,
  `UniversallyCombinableResourceTheory.yieldOn_resourceMonotone`,
  `UniversallyCombinableResourceTheory.costOn_resourceMonotone`
- `UniversallyCombinableResourceTheory.relImage`, `UniversallyCombinableResourceTheory.relPreimage`,
  `UniversallyCombinableResourceTheory.relImageSet`,
  `UniversallyCombinableResourceTheory.relPreimageSet`,
  `UniversallyCombinableResourceTheory.relImageSet_comp`,
  `UniversallyCombinableResourceTheory.relPreimageSet_comp`
- `UniversallyCombinableResourceTheory.relImageLowerSet`,
  `UniversallyCombinableResourceTheory.relPreimageUpperSet`,
  `UniversallyCombinableResourceTheory.genYield`, `UniversallyCombinableResourceTheory.genCost`,
  `UniversallyCombinableResourceTheory.genYield_resourceMonotone`,
  `UniversallyCombinableResourceTheory.genCost_resourceMonotone`
- `UniversallyCombinableResourceTheory.isDownwardClosed_comb_free`,
  `UniversallyCombinableResourceTheory.combFreeResourceTheory`,
  `UniversallyCombinableResourceTheory.IsFreeSubtheory`

## Source correspondence

- `sections/Yield_and_cost.tex`:
  - Section 3 and Section 3.1 (Eqs. (26)–(27)): `fMax`, `fMin`,
    `fMax_monotone`, `fMin_monotone`, `yield`, `cost`, `yield_eq_sSup_comb`, `cost_eq_sInf_comb`,
    `yield_resourceMonotone`, `cost_resourceMonotone`
  - Section 3.2 (Eqs. (28)–(31)):
    `fMaxOn`, `fMinOn`, `fMaxOn_eq_sSup`, `fMinOn_eq_sInf`, `fMaxOn_empty_inter`,
    `fMinOn_empty_inter`, `yieldOn`, `costOn`, `yieldOn_eq_sSup_comb_inter`,
    `costOn_eq_sInf_comb_inter`, `yieldOn_resourceMonotone`, `costOn_resourceMonotone`
  - Section 3.3 and Definition 22 (Eqs. (38)–(40)): `relImage`, `relPreimage`,
    `relImageSet`, `relPreimageSet`, `relImageSet_eq_comb`, `relImage_free_eq`,
    `relPreimage_free_eq`
  - Lemma 23 (Eqs. (41)–(42)): `relImageSet_comp`, `relPreimageSet_comp`
  - Lemma 24 (Eqs. (45)–(47)): `isDownwardClosed_relImage`,
    `isUpwardClosed_relPreimage`, `relImageLowerSet`, `relPreimageUpperSet`,
    `relImageLowerSet_convGe`, `relPreimageUpperSet_convGe`, `relImageLowerSet_monotone`,
    `relPreimageUpperSet_monotone`
  - Theorem 25 (Eqs. (48)–(50)) and Example 26: `genYield`, `genCost`, `genYield_resourceMonotone`,
    `genCost_resourceMonotone`, `genYield_eq_sSup`, `genCost_eq_sInf`, `genYield_free_eq`,
    `genCost_free_eq`, `isDownwardClosed_comb_free`, `combFreeResourceTheory`, `IsFreeSubtheory`,
    `isFreeSubtheory_combFreeResourceTheory`
-/

public section

open Order Set

namespace Papers.arxiv_1912_07085

namespace UniversallyCombinableResourceTheory

/-! ### Yield and Cost Given a Function Defined on All Resources -/

section FullDomain

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

/-- Direct image of `RT.freePreimage r` in `R` equals `{s : R | r ∈ R_free ⊠ {s}}`. -/
lemma image_val_freePreimage (r : R) :
    Res.val '' (RT.freePreimage r : Set RT.Res) = {s : R | r ∈ RT.comb RT.free {s}} := by
  ext s
  simp only [mem_image, SetLike.mem_coe, mem_freePreimage_iff, convGe_def, mem_ofPred_eq]
  exact ⟨fun ⟨⟨_⟩, hx, h⟩ ↦ h ▸ hx, fun hs ↦ ⟨⟨s⟩, hs, rfl⟩⟩

/-- Root maximization functional `f-max : LowerSet RT.Res → EReal` sending a downward closed set `D`
to `sSup (f '' D)`. -/
noncomputable def fMax (f : R → EReal) (D : LowerSet RT.Res) : EReal :=
  sSup (f '' (Res.val '' (D : Set RT.Res)))

/-- Root minimization functional `f-min : UpperSet RT.Res → EReal` sending an upward closed set `U`
to `sInf (f '' U)`. -/
noncomputable def fMin (f : R → EReal) (U : UpperSet RT.Res) : EReal :=
  sInf (f '' (Res.val '' (U : Set RT.Res)))

lemma fMax_def (f : R → EReal) (D : LowerSet RT.Res) :
    RT.fMax f D = sSup (f '' (Res.val '' (D : Set RT.Res))) := by rfl

lemma fMin_def (f : R → EReal) (U : UpperSet RT.Res) :
    RT.fMin f U = sInf (f '' (Res.val '' (U : Set RT.Res))) := by rfl

/-- `fMax f` is order-preserving from `LowerSet RT.Res` (ordered by inclusion) to `EReal`. -/
theorem fMax_monotone (f : R → EReal) : Monotone (RT.fMax f) :=
  fun _ _ h ↦ sSup_le_sSup (image_mono (image_mono h))

/-- `fMin f` is order-preserving from `UpperSet RT.Res` (ordered by reverse inclusion) to
`EReal`. -/
theorem fMin_monotone (f : R → EReal) : Monotone (RT.fMin f) :=
  fun _ _ h ↦ sInf_le_sInf (image_mono (image_mono h))

/-- Resource `f`-yield `f-yield(r) = f-max(↓(r))`, the supremum of `f` over resources freely
obtainable from `r`. -/
noncomputable def yield (f : R → EReal) (r : R) : EReal :=
  RT.fMax f (RT.freeImage r)

/-- Resource `f`-cost `f-cost(r) = f-min(↑(r))`, the infimum of `f` over resources from which `r`
can be freely obtained. -/
noncomputable def cost (f : R → EReal) (r : R) : EReal :=
  RT.fMin f (RT.freePreimage r)

lemma yield_def (f : R → EReal) (r : R) : RT.yield f r = RT.fMax f (RT.freeImage r) := by rfl

lemma cost_def (f : R → EReal) (r : R) : RT.cost f r = RT.fMin f (RT.freePreimage r) := by rfl

/-- Unpacked formula for `yield` over `↓(r)`: `f-yield(r) = sSup {f(s) | s ∈ ↓(r)}`. -/
theorem yield_eq_sSup_freeImage (f : R → EReal) (r : R) :
    RT.yield f r = sSup (f '' (Res.val '' (RT.freeImage r : Set RT.Res))) := by rfl

/-- Unpacked formula for `yield` via universal combination:
`f-yield(r) = sSup {f(s) | s ∈ R_free ⊠ {r}}`. -/
theorem yield_eq_sSup_comb (f : R → EReal) (r : R) :
    RT.yield f r = sSup (f '' RT.comb RT.free {r}) := by
  rw [yield_eq_sSup_freeImage, RT.image_val_freeImage]

/-- Unpacked formula for `cost` over `↑(r)`: `f-cost(r) = sInf {f(s) | s ∈ ↑(r)}`. -/
theorem cost_eq_sInf_freePreimage (f : R → EReal) (r : R) :
    RT.cost f r = sInf (f '' (Res.val '' (RT.freePreimage r : Set RT.Res))) := by rfl

/-- Unpacked formula for `cost` via universal combination:
`f-cost(r) = sInf {f(s) | r ∈ R_free ⊠ {s}}`. -/
theorem cost_eq_sInf_comb (f : R → EReal) (r : R) :
    RT.cost f r = sInf (f '' {s : R | r ∈ RT.comb RT.free {s}}) := by
  rw [cost_eq_sInf_freePreimage, RT.image_val_freePreimage]

/-- For any function `f : R → EReal`, `RT.yield f` is a resource monotone. -/
theorem yield_resourceMonotone (f : R → EReal) : RT.ResourceMonotone (RT.yield f) :=
  RT.broadScheme_pullback (fun _ _ hrs ↦ RT.freeImage_monotone hrs) (RT.fMax_monotone f)

/-- For any function `f : R → EReal`, `RT.cost f` is a resource monotone. -/
theorem cost_resourceMonotone (f : R → EReal) : RT.ResourceMonotone (RT.cost f) :=
  RT.broadScheme_pullback (fun _ _ hrs ↦ RT.freePreimage_monotone hrs) (RT.fMin_monotone f)

/-- The `f`-yield of `r` is bounded below by `f r`. -/
theorem le_yield_self (f : R → EReal) (r : R) : f r ≤ RT.yield f r := by
  rw [RT.yield_eq_sSup_comb]
  exact le_sSup (mem_image_of_mem f ((RT.convGe_def r r).mp (RT.convGe_refl r)))

/-- The `f`-cost of `r` is bounded above by `f r`. -/
theorem cost_le_self (f : R → EReal) (r : R) : RT.cost f r ≤ f r := by
  rw [RT.cost_eq_sInf_comb]
  exact sInf_le (mem_image_of_mem f ((RT.convGe_def r r).mp (RT.convGe_refl r)))

end FullDomain

/-! ### Yield and Cost Given a Function Defined on a Subset of Resources -/

section SubsetDomain

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

private lemma image_val_toRes_inter (S W : Set R) :
    (fun x : RT.Res ↦ x.val) '' ((RT.toRes '' S) ∩ (RT.toRes '' W)) = S ∩ W := by
  rw [← image_inter RT.toRes.injective, image_image]
  ext r; simp

/-- Domain-restricted maximization functional `f_W-max(S) = sSup (f '' (S ∩ W))` defined via
`Order.sSupOn` on `RT.Res`. -/
noncomputable def fMaxOn (f : R → EReal) (W S : Set R) : EReal :=
  Order.sSupOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W) (RT.toRes '' S)

/-- Domain-restricted minimization functional `f_W-min(S) = sInf (f '' (S ∩ W))` defined via
`Order.sInfOn` on `RT.Res`. -/
noncomputable def fMinOn (f : R → EReal) (W S : Set R) : EReal :=
  Order.sInfOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W) (RT.toRes '' S)

lemma fMaxOn_def (f : R → EReal) (W S : Set R) :
    RT.fMaxOn f W S = Order.sSupOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W) (RT.toRes '' S) := by
  rfl

lemma fMinOn_def (f : R → EReal) (W S : Set R) :
    RT.fMinOn f W S = Order.sInfOn (fun x : RT.Res ↦ f x.val) (RT.toRes '' W) (RT.toRes '' S) := by
  rfl

/-- `RT.fMaxOn f W S` equals `sSup (f '' (S ∩ W))`. -/
theorem fMaxOn_eq_sSup (f : R → EReal) (W S : Set R) :
    RT.fMaxOn f W S = sSup (f '' (S ∩ W)) := by
  rw [fMaxOn_def, Order.sSupOn_def, ← image_val_toRes_inter RT S W, image_image]

/-- `RT.fMinOn f W S` equals `sInf (f '' (S ∩ W))`. -/
theorem fMinOn_eq_sInf (f : R → EReal) (W S : Set R) :
    RT.fMinOn f W S = sInf (f '' (S ∩ W)) := by
  rw [fMinOn_def, Order.sInfOn_def, ← image_val_toRes_inter RT S W, image_image]

/-- When `S ∩ W = ∅`, `RT.fMaxOn f W S` takes the extended-real value `⊥` (`-∞`). -/
theorem fMaxOn_empty_inter {f : R → EReal} {W S : Set R} (h : S ∩ W = ∅) :
    RT.fMaxOn f W S = ⊥ := by
  rw [RT.fMaxOn_eq_sSup, h, image_empty, sSup_empty]

/-- When `S ∩ W = ∅`, `RT.fMinOn f W S` takes the extended-real value `⊤` (`+∞`). -/
theorem fMinOn_empty_inter {f : R → EReal} {W S : Set R} (h : S ∩ W = ∅) :
    RT.fMinOn f W S = ⊤ := by
  rw [RT.fMinOn_eq_sInf, h, image_empty, sInf_empty]

@[simp]
theorem fMaxOn_univ (f : R → EReal) (S : Set R) : RT.fMaxOn f univ S = sSup (f '' S) := by
  rw [RT.fMaxOn_eq_sSup, inter_univ]

@[simp]
theorem fMinOn_univ (f : R → EReal) (S : Set R) : RT.fMinOn f univ S = sInf (f '' S) := by
  rw [RT.fMinOn_eq_sInf, inter_univ]

lemma fMaxOn_mono (f : R → EReal) (W : Set R) {S T : Set R} (h : S ⊆ T) :
    RT.fMaxOn f W S ≤ RT.fMaxOn f W T := by
  rw [RT.fMaxOn_eq_sSup, RT.fMaxOn_eq_sSup]
  exact sSup_le_sSup (image_mono (inter_subset_inter_left W h))

lemma fMinOn_anti (f : R → EReal) (W : Set R) {S T : Set R} (h : S ⊆ T) :
    RT.fMinOn f W T ≤ RT.fMinOn f W S := by
  rw [RT.fMinOn_eq_sInf, RT.fMinOn_eq_sInf]
  exact sInf_le_sInf (image_mono (inter_subset_inter_left W h))

/-- Restricted maximization `D mapsto f_W-max(D)` is order-preserving on `LowerSet RT.Res`. -/
theorem fMaxOn_lowerSet_monotone (f : R → EReal) (W : Set R) :
    Monotone (fun D : LowerSet RT.Res ↦ RT.fMaxOn f W (Res.val '' (D : Set RT.Res))) :=
  fun _ _ h ↦ RT.fMaxOn_mono f W (image_mono h)

/-- Restricted minimization `U mapsto f_W-min(U)` is order-preserving on `UpperSet RT.Res` (ordered
by reverse inclusion). -/
theorem fMinOn_upperSet_monotone (f : R → EReal) (W : Set R) :
    Monotone (fun U : UpperSet RT.Res ↦ RT.fMinOn f W (Res.val '' (U : Set RT.Res))) :=
  fun _ _ h ↦ RT.fMinOn_anti f W (image_mono h)

/-- Subset-restricted yield `f_W-yield(r) = f_W-max(↓(r))` relative to a domain `W ⊆ R`. -/
noncomputable def yieldOn (f : R → EReal) (W : Set R) (r : R) : EReal :=
  RT.fMaxOn f W (Res.val '' (RT.freeImage r : Set RT.Res))

/-- Subset-restricted cost `f_W-cost(r) = f_W-min(↑(r))` relative to a domain `W ⊆ R`. -/
noncomputable def costOn (f : R → EReal) (W : Set R) (r : R) : EReal :=
  RT.fMinOn f W (Res.val '' (RT.freePreimage r : Set RT.Res))

lemma yieldOn_def (f : R → EReal) (W : Set R) (r : R) :
    RT.yieldOn f W r = RT.fMaxOn f W (Res.val '' (RT.freeImage r : Set RT.Res)) := by rfl

lemma costOn_def (f : R → EReal) (W : Set R) (r : R) :
    RT.costOn f W r = RT.fMinOn f W (Res.val '' (RT.freePreimage r : Set RT.Res)) := by rfl

/-- Unpacked formula for `yieldOn` over `↓(r) ∩ W`:
`f_W-yield(r) = sSup {f(s) | s ∈ ↓(r) ∩ W}`. -/
theorem yieldOn_eq_sSup_freeImage_inter (f : R → EReal) (W : Set R) (r : R) :
    RT.yieldOn f W r = sSup (f '' ((Res.val '' (RT.freeImage r : Set RT.Res)) ∩ W)) :=
  RT.fMaxOn_eq_sSup f W _

/-- Unpacked formula for `yieldOn` via universal combination:
`f_W-yield(r) = sSup {f(s) | s ∈ (R_free ⊠ {r}) ∩ W}`. -/
theorem yieldOn_eq_sSup_comb_inter (f : R → EReal) (W : Set R) (r : R) :
    RT.yieldOn f W r = sSup (f '' (RT.comb RT.free {r} ∩ W)) := by
  rw [RT.yieldOn_eq_sSup_freeImage_inter, RT.image_val_freeImage]

/-- Unpacked formula for `costOn` over `↑(r) ∩ W`:
`f_W-cost(r) = sInf {f(s) | s ∈ ↑(r) ∩ W}`. -/
theorem costOn_eq_sInf_freePreimage_inter (f : R → EReal) (W : Set R) (r : R) :
    RT.costOn f W r = sInf (f '' ((Res.val '' (RT.freePreimage r : Set RT.Res)) ∩ W)) :=
  RT.fMinOn_eq_sInf f W _

/-- Unpacked formula for `costOn` via universal combination:
`f_W-cost(r) = sInf {f(s) | r ∈ R_free ⊠ {s} ∧ s ∈ W}`. -/
theorem costOn_eq_sInf_comb_inter (f : R → EReal) (W : Set R) (r : R) :
    RT.costOn f W r = sInf (f '' ({s : R | r ∈ RT.comb RT.free {s}} ∩ W)) := by
  rw [RT.costOn_eq_sInf_freePreimage_inter, RT.image_val_freePreimage]

@[simp]
theorem yieldOn_univ (f : R → EReal) : RT.yieldOn f univ = RT.yield f := by
  ext r; rw [yieldOn_def, RT.fMaxOn_univ, yield_eq_sSup_freeImage]

@[simp]
theorem costOn_univ (f : R → EReal) : RT.costOn f univ = RT.cost f := by
  ext r; rw [costOn_def, RT.fMinOn_univ, cost_eq_sInf_freePreimage]

/-- For any function `f : R → EReal` and subset `W ⊆ R`, `RT.yieldOn f W` is a resource
monotone. -/
theorem yieldOn_resourceMonotone (f : R → EReal) (W : Set R) :
    RT.ResourceMonotone (RT.yieldOn f W) :=
  RT.broadScheme_pullback (fun _ _ hrs ↦ RT.freeImage_monotone hrs)
    (RT.fMaxOn_lowerSet_monotone f W)

/-- For any function `f : R → EReal` and subset `W ⊆ R`, `RT.costOn f W` is a resource monotone. -/
theorem costOn_resourceMonotone (f : R → EReal) (W : Set R) :
    RT.ResourceMonotone (RT.costOn f W) :=
  RT.broadScheme_pullback (fun _ _ hrs ↦ RT.freePreimage_monotone hrs)
    (RT.fMinOn_upperSet_monotone f W)

/-- If `r ∈ W`, then `f r ≤ RT.yieldOn f W r`. -/
theorem le_yieldOn_self (f : R → EReal) {W : Set R} {r : R} (hr : r ∈ W) :
    f r ≤ RT.yieldOn f W r := by
  rw [RT.yieldOn_eq_sSup_comb_inter]
  exact le_sSup (mem_image_of_mem f ⟨(RT.convGe_def r r).mp (RT.convGe_refl r), hr⟩)

/-- If `r ∈ W`, then `RT.costOn f W r ≤ f r`. -/
theorem costOn_le_self (f : R → EReal) {W : Set R} {r : R} (hr : r ∈ W) :
    RT.costOn f W r ≤ f r := by
  rw [RT.costOn_eq_sInf_comb_inter]
  exact sInf_le (mem_image_of_mem f ⟨(RT.convGe_def r r).mp (RT.convGe_refl r), hr⟩)

end SubsetDomain

/-! ### Yield and Cost Relative to a Downward Closed Set -/

section RelativeToSet

variable {R : Type*} (RT : UniversallyCombinableResourceTheory R)

/-- The `D`-image map `↓_D(r) = D ⊠ {r}` (Definition 22), consisting of all resources obtainable by
combining an element of `D` with `r`. -/
def relImage (D : Set R) (r : R) : Set R :=
  RT.comb D {r}

/-- The `D`-preimage map `↑_D(r) = {s : R | r ∈ D ⊠ {s}}` (Definition 22), consisting of all
resources `s` that can be combined with an element of `D` to produce `r`. -/
def relPreimage (D : Set R) (r : R) : Set R :=
  {s : R | r ∈ RT.comb D {s}}

lemma relImage_def (D : Set R) (r : R) : RT.relImage D r = RT.comb D {r} := by rfl

lemma relPreimage_def (D : Set R) (r : R) : RT.relPreimage D r = {s : R | r ∈ RT.comb D {s}} := by
  rfl

@[simp]
lemma mem_relImage_iff (D : Set R) (r s : R) : s ∈ RT.relImage D r ↔ s ∈ RT.comb D {r} := by rfl

@[simp]
lemma mem_relPreimage_iff (D : Set R) (r s : R) : s ∈ RT.relPreimage D r ↔ r ∈ RT.comb D {s} := by
  rfl

/-- Extension of `↓_D` to subsets by union compatibility: `↓_D(S) = ⋃ s ∈ S, ↓_D(s)`. -/
def relImageSet (D S : Set R) : Set R :=
  ⋃ s ∈ S, RT.relImage D s

/-- Extension of `↑_D` to subsets by union compatibility: `↑_D(S) = ⋃ s ∈ S, ↑_D(s)`. -/
def relPreimageSet (D S : Set R) : Set R :=
  ⋃ s ∈ S, RT.relPreimage D s

lemma relImageSet_def (D S : Set R) : RT.relImageSet D S = ⋃ s ∈ S, RT.relImage D s := by rfl

lemma relPreimageSet_def (D S : Set R) : RT.relPreimageSet D S = ⋃ s ∈ S, RT.relPreimage D s := by
  rfl

@[simp]
lemma mem_relPreimageSet_iff (D S : Set R) (v : R) :
    v ∈ RT.relPreimageSet D S ↔ ∃ u ∈ S, u ∈ RT.comb D {v} := by
  simp [relPreimageSet_def]

@[simp]
lemma relImageSet_singleton (D : Set R) (r : R) : RT.relImageSet D {r} = RT.relImage D r := by
  simp [relImageSet_def]

@[simp]
lemma relPreimageSet_singleton (D : Set R) (r : R) :
    RT.relPreimageSet D {r} = RT.relPreimage D r := by
  simp [relPreimageSet_def]

/-- Set extension `↓_D(S)` coincides with universal combination `D ⊠ S`. -/
theorem relImageSet_eq_comb (D S : Set R) : RT.relImageSet D S = RT.comb D S := by
  ext x
  rw [relImageSet_def, RT.mem_comb_iff]
  simp only [mem_iUnion, mem_relImage_iff, exists_prop]
  exact ⟨fun ⟨s, hs, hxs⟩ ↦ RT.mem_comb_iff.mp
      (RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hs) hxs),
    fun ⟨d, hd, s, hs, hx⟩ ↦ ⟨s, hs, RT.mem_comb_iff.mpr ⟨d, hd, s, mem_singleton s, hx⟩⟩⟩

/-- When `D = RT.free`, `↓_{R_free}(r)` coincides with the underlying set of `RT.freeImage r`. -/
theorem relImage_free_eq (r : R) :
    RT.relImage RT.free r = Res.val '' (RT.freeImage r : Set RT.Res) :=
  (RT.image_val_freeImage r).symm

/-- When `D = RT.free`, `↑_{R_free}(r)` coincides with the underlying set of `RT.freePreimage r`. -/
theorem relPreimage_free_eq (r : R) :
    RT.relPreimage RT.free r = Res.val '' (RT.freePreimage r : Set RT.Res) :=
  (RT.image_val_freePreimage r).symm

/-- When `D = RT.free`, `relImageSet` coincides with `freeImageSet`. -/
theorem relImageSet_free_eq (S : Set R) : RT.relImageSet RT.free S = RT.freeImageSet S := by
  rw [RT.relImageSet_eq_comb, RT.freeImageSet_eq_comb_free]

/-- When `D = RT.free`, `relPreimageSet` coincides with `freePreimageSet`. -/
theorem relPreimageSet_free_eq (S : Set R) :
    RT.relPreimageSet RT.free S = RT.freePreimageSet S := by
  apply image_injective.mpr RT.toRes.injective
  rw [RT.image_freePreimageSet_eq_upperClosure]
  ext ⟨x⟩
  simp only [mem_image, toRes_apply, Res.mk.injEq, exists_eq_right, mem_relPreimageSet_iff,
    SetLike.mem_coe, mem_upperClosure, res_le_iff, convGe_def]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨⟨u⟩, ⟨u, hu, rfl⟩, hux⟩,
    fun ⟨⟨_⟩, ⟨_, hu, rfl⟩, hux⟩ ↦ ⟨_, hu, hux⟩⟩

lemma relImage_mono_left {D₁ D₂ : Set R} (hD : D₁ ⊆ D₂) (r : R) :
    RT.relImage D₁ r ⊆ RT.relImage D₂ r :=
  RT.comb_mono hD Subset.rfl

lemma relPreimage_mono_left {D₁ D₂ : Set R} (hD : D₁ ⊆ D₂) (r : R) :
    RT.relPreimage D₁ r ⊆ RT.relPreimage D₂ r :=
  fun _ hs ↦ RT.comb_mono hD Subset.rfl hs

lemma relImageSet_mono (D : Set R) {S T : Set R} (h : S ⊆ T) :
    RT.relImageSet D S ⊆ RT.relImageSet D T := by
  rw [RT.relImageSet_eq_comb, RT.relImageSet_eq_comb]
  exact RT.comb_mono Subset.rfl h

lemma relPreimageSet_mono (D : Set R) {S T : Set R} (h : S ⊆ T) :
    RT.relPreimageSet D S ⊆ RT.relPreimageSet D T :=
  fun _ hv ↦ let ⟨u, hu, huv⟩ := (RT.mem_relPreimageSet_iff D S _).mp hv
    (RT.mem_relPreimageSet_iff D T _).mpr ⟨u, h hu, huv⟩

/-- Pointwise composition law for relative image maps: `↓_S(↓_T(U)) = ↓_{S ⊠ T}(U)`. -/
theorem relImageSet_relImageSet (S T U : Set R) :
    RT.relImageSet S (RT.relImageSet T U) = RT.relImageSet (RT.comb S T) U := by
  rw [RT.relImageSet_eq_comb, RT.relImageSet_eq_comb, RT.relImageSet_eq_comb, RT.comb_assoc]

/-- **Composition of relative image maps** (Lemma 23): `↓_S ∘ ↓_T = ↓_{S ⊠ T}`. -/
theorem relImageSet_comp (S T : Set R) :
    RT.relImageSet S ∘ RT.relImageSet T = RT.relImageSet (RT.comb S T) := by
  ext U x; exact Set.ext_iff.mp (RT.relImageSet_relImageSet S T U) x

/-- Pointwise composition law for relative preimage maps: `↑_S(↑_T(U)) = ↑_{T ⊠ S}(U)`. -/
theorem relPreimageSet_relPreimageSet (S T U : Set R) :
    RT.relPreimageSet S (RT.relPreimageSet T U) = RT.relPreimageSet (RT.comb T S) U := by
  ext v
  simp only [mem_relPreimageSet_iff]
  constructor
  · rintro ⟨w, ⟨u, hu, huw⟩, hwv⟩
    exact ⟨u, hu, RT.comb_assoc T S {v} ▸
      RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hwv) huw⟩
  · rintro ⟨u, hu, huv⟩
    rw [RT.comb_assoc, RT.mem_comb_iff] at huv
    rcases huv with ⟨t, ht, w, hw, hutw⟩
    exact ⟨w, ⟨u, hu, RT.mem_comb_iff.mpr ⟨t, ht, w, mem_singleton w, hutw⟩⟩, hw⟩

/-- **Composition of relative preimage maps** (Lemma 23): `↑_S ∘ ↑_T = ↑_{T ⊠ S}`. -/
theorem relPreimageSet_comp (S T : Set R) :
    RT.relPreimageSet S ∘ RT.relPreimageSet T = RT.relPreimageSet (RT.comb T S) := by
  ext U v; exact Set.ext_iff.mp (RT.relPreimageSet_relPreimageSet S T U) v

/-- Right absorption of `RT.free` by a downward closed set: `D ⊠ R_free = D`. -/
lemma comb_free_right_of_isDownwardClosed {D : Set R} (hD : RT.IsDownwardClosed D) :
    RT.comb D RT.free = D := by
  rw [RT.comb_comm, (RT.isDownwardClosed_iff_comb_free_eq D).mp hD]

/-- If `D` is downward closed, then `↓_D(r)` is downward closed for every `r : R`. -/
theorem isDownwardClosed_relImage {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) :
    RT.IsDownwardClosed (RT.relImage D r) := by
  rw [RT.isDownwardClosed_iff_comb_free_eq, relImage_def, ← RT.comb_assoc,
    (RT.isDownwardClosed_iff_comb_free_eq D).mp hD]

/-- If `D` is downward closed, then `↑_D(r)` is upward closed for every `r : R`. -/
theorem isUpwardClosed_relPreimage {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) :
    RT.IsUpwardClosed (RT.relPreimage D r) := by
  rw [RT.isUpwardClosed_iff_freePreimageSet_eq, ← RT.relPreimageSet_free_eq,
    ← RT.relPreimageSet_singleton D r, RT.relPreimageSet_relPreimageSet,
    RT.comb_free_right_of_isDownwardClosed hD]

private lemma isLowerSet_toRes_of_isDownwardClosed {D : Set R} (hD : RT.IsDownwardClosed D) :
    IsLowerSet (RT.toRes '' D) := by
  have hEq : RT.toRes '' D = (lowerClosure (RT.toRes '' D) : Set RT.Res) := by
    rw [← RT.image_freeImageSet_eq_lowerClosure,
      (RT.isDownwardClosed_iff_freeImageSet_eq D).mp hD]
  exact hEq ▸ (lowerClosure (RT.toRes '' D)).lower

private lemma isUpperSet_toRes_of_isUpwardClosed {U : Set R} (hU : RT.IsUpwardClosed U) :
    IsUpperSet (RT.toRes '' U) := by
  have hEq : RT.toRes '' U = (upperClosure (RT.toRes '' U) : Set RT.Res) := by
    rw [← RT.image_freePreimageSet_eq_upperClosure,
      (RT.isUpwardClosed_iff_freePreimageSet_eq U).mp hU]
  exact hEq ▸ (upperClosure (RT.toRes '' U)).upper

/-- Membership stability of `↓_D(r)` under free resource conversion when `D` is downward closed. -/
lemma mem_relImage_of_convGe {D : Set R} (hD : RT.IsDownwardClosed D) {r x y : R}
    (hx : x ∈ RT.relImage D r) (hxy : RT.convGe x y) : y ∈ RT.relImage D r := by
  rw [← (RT.isDownwardClosed_iff_comb_free_eq _).mp (RT.isDownwardClosed_relImage hD r)]
  exact RT.comb_mono Subset.rfl (singleton_subset_iff.mpr hx) ((RT.convGe_def x y).mp hxy)

/-- Membership stability of `↑_D(r)` under upward free conversion when `D` is downward closed. -/
lemma mem_relPreimage_of_convGe {D : Set R} (hD : RT.IsDownwardClosed D) {r x y : R}
    (hy : y ∈ RT.relPreimage D r) (hxy : RT.convGe x y) : x ∈ RT.relPreimage D r := by
  have hEq : RT.relPreimageSet RT.free (RT.relPreimage D r) = RT.relPreimage D r := by
    rw [RT.relPreimageSet_free_eq]
    exact (RT.isUpwardClosed_iff_freePreimageSet_eq _).mp (RT.isUpwardClosed_relPreimage hD r)
  rw [← hEq, mem_relPreimageSet_iff]
  exact ⟨y, hy, (RT.convGe_def x y).mp hxy⟩

/-- Bundled `D`-image map `↓_D : R → LowerSet RT.Res` for a downward closed subset `D ⊆ R`. -/
def relImageLowerSet {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) : LowerSet RT.Res where
  carrier := RT.toRes '' RT.relImage D r
  lower' := isLowerSet_toRes_of_isDownwardClosed RT (RT.isDownwardClosed_relImage hD r)

/-- Bundled `D`-preimage map `↑_D : R → UpperSet RT.Res` for a downward closed subset `D ⊆ R`. -/
def relPreimageUpperSet {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) : UpperSet RT.Res where
  carrier := RT.toRes '' RT.relPreimage D r
  upper' := isUpperSet_toRes_of_isUpwardClosed RT (RT.isUpwardClosed_relPreimage hD r)

@[simp]
lemma coe_relImageLowerSet {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) :
    (RT.relImageLowerSet hD r : Set RT.Res) = RT.toRes '' RT.relImage D r := by rfl

@[simp]
lemma coe_relPreimageUpperSet {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) :
    (RT.relPreimageUpperSet hD r : Set RT.Res) = RT.toRes '' RT.relPreimage D r := by rfl

@[simp]
lemma mem_relImageLowerSet_iff {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) (x : RT.Res) :
    x ∈ RT.relImageLowerSet hD r ↔ x.val ∈ RT.relImage D r := by
  change x ∈ RT.toRes '' RT.relImage D r ↔ x.val ∈ RT.relImage D r
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.val, hx, rfl⟩⟩

@[simp]
lemma mem_relPreimageUpperSet_iff {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) (x : RT.Res) :
    x ∈ RT.relPreimageUpperSet hD r ↔ x.val ∈ RT.relPreimage D r := by
  change x ∈ RT.toRes '' RT.relPreimage D r ↔ x.val ∈ RT.relPreimage D r
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.val, hx, rfl⟩⟩

lemma image_val_relImageLowerSet {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) :
    Res.val '' (RT.relImageLowerSet hD r : Set RT.Res) = RT.relImage D r := by
  ext s
  simp only [mem_image, SetLike.mem_coe, mem_relImageLowerSet_iff]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hs ↦ ⟨⟨s⟩, hs, rfl⟩⟩

lemma image_val_relPreimageUpperSet {D : Set R} (hD : RT.IsDownwardClosed D) (r : R) :
    Res.val '' (RT.relPreimageUpperSet hD r : Set RT.Res) = RT.relPreimage D r := by
  ext s
  simp only [mem_image, SetLike.mem_coe, mem_relPreimageUpperSet_iff]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hs ↦ ⟨⟨s⟩, hs, rfl⟩⟩

/-- If `D` is downward closed and `r ⪰ s`, then `↓_D(s) ⊆ ↓_D(r)`. -/
theorem relImage_subset_of_convGe {D : Set R} (hD : RT.IsDownwardClosed D) {r s : R}
    (hrs : RT.convGe r s) : RT.relImage D s ⊆ RT.relImage D r := by
  have hs : {s} ⊆ RT.relImageSet RT.free {r} := by
    rw [relImageSet_singleton, RT.relImage_free_eq, RT.image_val_freeImage, singleton_subset_iff]
    exact (RT.convGe_def r s).mp hrs
  calc
    RT.relImage D s = RT.relImageSet D {s} := (RT.relImageSet_singleton D s).symm
    _ ⊆ RT.relImageSet D (RT.relImageSet RT.free {r}) := RT.relImageSet_mono D hs
    _ = RT.relImageSet (RT.comb D RT.free) {r} := RT.relImageSet_relImageSet D RT.free {r}
    _ = RT.relImage D r := by
      rw [RT.comb_free_right_of_isDownwardClosed hD, RT.relImageSet_singleton]

/-- If `D` is downward closed and `r ⪰ s`, then `↑_D(r) ⊆ ↑_D(s)`. -/
theorem relPreimage_subset_of_convGe {D : Set R} (hD : RT.IsDownwardClosed D) {r s : R}
    (hrs : RT.convGe r s) : RT.relPreimage D r ⊆ RT.relPreimage D s := by
  have hr : {r} ⊆ RT.relPreimageSet RT.free {s} := by
    rw [relPreimageSet_singleton, RT.relPreimage_free_eq, RT.image_val_freePreimage,
      singleton_subset_iff]
    exact (RT.convGe_def r s).mp hrs
  calc
    RT.relPreimage D r = RT.relPreimageSet D {r} := (RT.relPreimageSet_singleton D r).symm
    _ ⊆ RT.relPreimageSet D (RT.relPreimageSet RT.free {s}) := RT.relPreimageSet_mono D hr
    _ = RT.relPreimageSet (RT.comb RT.free D) {s} := RT.relPreimageSet_relPreimageSet D RT.free {s}
    _ = RT.relPreimage D s := by
      rw [(RT.isDownwardClosed_iff_comb_free_eq D).mp hD, RT.relPreimageSet_singleton]

/-- **Order-preservation of `↓_D`**: when `D` is downward closed, `r ⪰ s` implies
`RT.relImageLowerSet hD s ≤ RT.relImageLowerSet hD r`. -/
theorem relImageLowerSet_convGe {D : Set R} (hD : RT.IsDownwardClosed D) {r s : R}
    (hrs : RT.convGe r s) : RT.relImageLowerSet hD s ≤ RT.relImageLowerSet hD r :=
  image_mono (RT.relImage_subset_of_convGe hD hrs)

/-- **Order-preservation of `↑_D`**: when `D` is downward closed, `r ⪰ s` implies
`RT.relPreimageUpperSet hD s ≤ RT.relPreimageUpperSet hD r` (where `UpperSet` is ordered by reverse
inclusion). -/
theorem relPreimageUpperSet_convGe {D : Set R} (hD : RT.IsDownwardClosed D) {r s : R}
    (hrs : RT.convGe r s) : RT.relPreimageUpperSet hD s ≤ RT.relPreimageUpperSet hD r :=
  image_mono (RT.relPreimage_subset_of_convGe hD hrs)

/-- Bundled `D`-image map `↓_D : RT.Res → LowerSet RT.Res` is `Monotone` when `D` is downward
closed (Lemma 24). -/
theorem relImageLowerSet_monotone {D : Set R} (hD : RT.IsDownwardClosed D) :
    Monotone (fun x : RT.Res ↦ RT.relImageLowerSet hD x.val) :=
  fun _ _ hsr ↦ RT.relImageLowerSet_convGe hD hsr

/-- Bundled `D`-preimage map `↑_D : RT.Res → UpperSet RT.Res` is `Monotone` when `D` is downward
closed (Lemma 24). -/
theorem relPreimageUpperSet_monotone {D : Set R} (hD : RT.IsDownwardClosed D) :
    Monotone (fun x : RT.Res ↦ RT.relPreimageUpperSet hD x.val) :=
  fun _ _ hsr ↦ RT.relPreimageUpperSet_convGe hD hsr

/-! ### Generalized Yield and Cost Monotones -/

/-- Generalized `f_W`-yield relative to `D`: `f_W-yield_D(r) = f_W-max(↓_D(r))`. -/
noncomputable def genYield (f : R → EReal) (W D : Set R) (r : R) : EReal :=
  RT.fMaxOn f W (RT.relImage D r)

/-- Generalized `f_W`-cost relative to `D`: `f_W-cost_D(r) = f_W-min(↑_D(r))`. -/
noncomputable def genCost (f : R → EReal) (W D : Set R) (r : R) : EReal :=
  RT.fMinOn f W (RT.relPreimage D r)

lemma genYield_def (f : R → EReal) (W D : Set R) (r : R) :
    RT.genYield f W D r = RT.fMaxOn f W (RT.relImage D r) := by rfl

lemma genCost_def (f : R → EReal) (W D : Set R) (r : R) :
    RT.genCost f W D r = RT.fMinOn f W (RT.relPreimage D r) := by rfl

/-- **Generalized yield monotone** (Theorem 25):
for any downward closed subset `D ⊆ R`, domain `W ⊆ R`, and function `f : R → EReal`,
`RT.genYield f W D` is a resource monotone. -/
theorem genYield_resourceMonotone (f : R → EReal) (W : Set R) {D : Set R}
    (hD : RT.IsDownwardClosed D) : RT.ResourceMonotone (RT.genYield f W D) := by
  have hEq : RT.genYield f W D =
      (fun L : LowerSet RT.Res ↦ RT.fMaxOn f W (Res.val '' (L : Set RT.Res))) ∘
        RT.relImageLowerSet hD := by
    ext r; simp only [Function.comp_apply, RT.image_val_relImageLowerSet hD r, genYield_def]
  rw [hEq]
  exact RT.broadScheme_pullback (fun _ _ hrs ↦ RT.relImageLowerSet_convGe hD hrs)
    (RT.fMaxOn_lowerSet_monotone f W)

/-- **Generalized cost monotone** (Theorem 25):
for any downward closed subset `D ⊆ R`, domain `W ⊆ R`, and function `f : R → EReal`,
`RT.genCost f W D` is a resource monotone. -/
theorem genCost_resourceMonotone (f : R → EReal) (W : Set R) {D : Set R}
    (hD : RT.IsDownwardClosed D) : RT.ResourceMonotone (RT.genCost f W D) := by
  have hEq : RT.genCost f W D =
      (fun U : UpperSet RT.Res ↦ RT.fMinOn f W (Res.val '' (U : Set RT.Res))) ∘
        RT.relPreimageUpperSet hD := by
    ext r; simp only [Function.comp_apply, RT.image_val_relPreimageUpperSet hD r, genCost_def]
  rw [hEq]
  exact RT.broadScheme_pullback (fun _ _ hrs ↦ RT.relPreimageUpperSet_convGe hD hrs)
    (RT.fMinOn_upperSet_monotone f W)

/-- Unpacked supremum formula for generalized yield (Eq. (49)):
`f_W-yield_D(r) = sSup {f(w) | w ∈ (D ⊠ {r}) ∩ W}`. -/
theorem genYield_eq_sSup (f : R → EReal) (W D : Set R) (r : R) :
    RT.genYield f W D r = sSup (f '' (RT.comb D {r} ∩ W)) :=
  RT.fMaxOn_eq_sSup f W (RT.comb D {r})

/-- Unpacked infimum formula for generalized cost (Eq. (50)):
`f_W-cost_D(r) = sInf {f(w) | r ∈ D ⊠ {w} ∧ w ∈ W}`. -/
theorem genCost_eq_sInf (f : R → EReal) (W D : Set R) (r : R) :
    RT.genCost f W D r = sInf (f '' ({w : R | r ∈ RT.comb D {w}} ∩ W)) :=
  RT.fMinOn_eq_sInf f W {w : R | r ∈ RT.comb D {w}}

/-- When `D = RT.free`, `RT.genYield f W RT.free` coincides with `RT.yieldOn f W`. -/
@[simp]
theorem genYield_free_eq (f : R → EReal) (W : Set R) :
    RT.genYield f W RT.free = RT.yieldOn f W := by
  ext r; rw [genYield_def, RT.relImage_free_eq, yieldOn_def]

/-- When `D = RT.free`, `RT.genCost f W RT.free` coincides with `RT.costOn f W`. -/
@[simp]
theorem genCost_free_eq (f : R → EReal) (W : Set R) :
    RT.genCost f W RT.free = RT.costOn f W := by
  ext r; rw [genCost_def, RT.relPreimage_free_eq, costOn_def]

/-- When `↓_D(r) ∩ W = ∅`, `RT.genYield f W D r = ⊥` (`-∞`). -/
theorem genYield_empty_inter {f : R → EReal} {W D : Set R} {r : R}
    (h : RT.relImage D r ∩ W = ∅) : RT.genYield f W D r = ⊥ :=
  RT.fMaxOn_empty_inter h

/-- When `↑_D(r) ∩ W = ∅`, `RT.genCost f W D r = ⊤` (`+∞`). -/
theorem genCost_empty_inter {f : R → EReal} {W D : Set R} {r : R}
    (h : RT.relPreimage D r ∩ W = ∅) : RT.genCost f W D r = ⊤ :=
  RT.fMinOn_empty_inter h

lemma le_genYield_of_mem {f : R → EReal} {W D : Set R} {r w : R}
    (hwD : w ∈ RT.relImage D r) (hwW : w ∈ W) : f w ≤ RT.genYield f W D r := by
  rw [genYield_def, RT.fMaxOn_eq_sSup]
  exact le_sSup (mem_image_of_mem f ⟨hwD, hwW⟩)

lemma genCost_le_of_mem {f : R → EReal} {W D : Set R} {r w : R}
    (hwD : w ∈ RT.relPreimage D r) (hwW : w ∈ W) : RT.genCost f W D r ≤ f w := by
  rw [genCost_def, RT.fMinOn_eq_sInf]
  exact sInf_le (mem_image_of_mem f ⟨hwD, hwW⟩)

/-- For any resource `r : R`, `R_free ⊠ {r}` is downward closed and contains `r`. -/
theorem isDownwardClosed_comb_free_singleton (r : R) :
    RT.IsDownwardClosed (RT.comb RT.free {r}) ∧ r ∈ RT.comb RT.free {r} :=
  ⟨(RT.exists_comb_free_iff_isDownwardClosed _).mpr ⟨{r}, rfl⟩,
    (RT.convGe_def r r).mp (RT.convGe_refl r)⟩

/-! ### Downward Closure of `S ⊠ R_free` and Enlarged Resource Theories -/

/-- For any subset of resources `S ⊆ R`, `S ⊠ R_free` is downward closed. -/
theorem isDownwardClosed_comb_free (S : Set R) :
    RT.IsDownwardClosed (RT.comb S RT.free) :=
  (RT.exists_comb_free_iff_isDownwardClosed _).mpr ⟨S, RT.comb_comm S RT.free⟩

/-- Generalized yield relative to `S ⊠ R_free` is a resource monotone for every subset `S ⊆ R`. -/
theorem genYield_comb_free_resourceMonotone (f : R → EReal) (W S : Set R) :
    RT.ResourceMonotone (RT.genYield f W (RT.comb S RT.free)) :=
  RT.genYield_resourceMonotone f W (RT.isDownwardClosed_comb_free S)

/-- Generalized cost relative to `S ⊠ R_free` is a resource monotone for every subset `S ⊆ R`. -/
theorem genCost_comb_free_resourceMonotone (f : R → EReal) (W S : Set R) :
    RT.ResourceMonotone (RT.genCost f W (RT.comb S RT.free)) :=
  RT.genCost_resourceMonotone f W (RT.isDownwardClosed_comb_free S)

/-- A resource theory `RT` is a free subtheory of `RT'` on the same carrier `R` when they share the
same combination operation and neutral set and `RT.free ⊆ RT'.free`. -/
def IsFreeSubtheory (RT RT' : UniversallyCombinableResourceTheory R) : Prop :=
  RT.comb = RT'.comb ∧ RT.neutral = RT'.neutral ∧ RT.free ⊆ RT'.free

lemma isFreeSubtheory_def (RT RT' : UniversallyCombinableResourceTheory R) :
    RT.IsFreeSubtheory RT' ↔ RT.comb = RT'.comb ∧ RT.neutral = RT'.neutral ∧ RT.free ⊆ RT'.free :=
  by rfl

/-- Free convertibility in a subtheory implies free convertibility in the enlarged theory. -/
theorem IsFreeSubtheory.convGe_mono {RT RT' : UniversallyCombinableResourceTheory R}
    (hSub : RT.IsFreeSubtheory RT') {r s : R} (hrs : RT.convGe r s) : RT'.convGe r s := by
  rcases hSub with ⟨hComb, _, hFree⟩
  rw [convGe_def, ← hComb]
  exact RT.comb_mono hFree Subset.rfl ((RT.convGe_def r s).mp hrs)

/-- If `RT.neutral ⊆ S`, then `RT.free ⊆ S ⊠ R_free`. -/
theorem free_subset_comb_free_of_neutral_subset {S : Set R} (hS : RT.neutral ⊆ S) :
    RT.free ⊆ RT.comb S RT.free :=
  calc
    RT.free = RT.comb RT.neutral RT.free := (RT.neutral_comb RT.free).symm
    _ ⊆ RT.comb S RT.free := RT.comb_mono hS Subset.rfl

/-- When `S ⊠ R_free` contains `RT.neutral` and is closed under `RT.comb`, `(S ⊠ R_free, R, ⊠)`
forms a `UniversallyCombinableResourceTheory R`. -/
def combFreeResourceTheory (S : Set R) (hNeutral : RT.neutral ⊆ RT.comb S RT.free)
    (hClosed : RT.comb (RT.comb S RT.free) (RT.comb S RT.free) ⊆ RT.comb S RT.free) :
    UniversallyCombinableResourceTheory R where
  free := RT.comb S RT.free
  comb := RT.comb
  neutral := RT.neutral
  neutral_subset_free := hNeutral
  comb_comm := RT.comb_comm
  comb_assoc := RT.comb_assoc
  neutral_comb := RT.neutral_comb
  free_comb_free_subset := hClosed
  comb_eq_biUnion := RT.comb_eq_biUnion

/-- If `RT.neutral ⊆ S` and `S ⊠ R_free` is closed under `RT.comb`, then `RT` is a free subtheory
of `(S ⊠ R_free, R, ⊠)`. -/
theorem isFreeSubtheory_combFreeResourceTheory {S : Set R} (hS : RT.neutral ⊆ S)
    (hClosed : RT.comb (RT.comb S RT.free) (RT.comb S RT.free) ⊆ RT.comb S RT.free) :
    RT.IsFreeSubtheory
      (RT.combFreeResourceTheory S
        (RT.neutral_subset_free.trans (RT.free_subset_comb_free_of_neutral_subset hS)) hClosed) :=
  ⟨rfl, rfl, RT.free_subset_comb_free_of_neutral_subset hS⟩

/-- Subset-restricted yield in `(S ⊠ R_free, R, ⊠)` coincides with generalized yield relative to
`S ⊠ R_free` in `RT`. -/
theorem combFreeResourceTheory_yieldOn_eq_genYield (f : R → EReal) (W S : Set R)
    (hNeutral : RT.neutral ⊆ RT.comb S RT.free)
    (hClosed : RT.comb (RT.comb S RT.free) (RT.comb S RT.free) ⊆ RT.comb S RT.free) :
    (RT.combFreeResourceTheory S hNeutral hClosed).yieldOn f W =
      RT.genYield f W (RT.comb S RT.free) := by
  ext r; rw [yieldOn_eq_sSup_comb_inter, genYield_eq_sSup]; rfl

/-- Subset-restricted cost in `(S ⊠ R_free, R, ⊠)` coincides with generalized cost relative to
`S ⊠ R_free` in `RT`. -/
theorem combFreeResourceTheory_costOn_eq_genCost (f : R → EReal) (W S : Set R)
    (hNeutral : RT.neutral ⊆ RT.comb S RT.free)
    (hClosed : RT.comb (RT.comb S RT.free) (RT.comb S RT.free) ⊆ RT.comb S RT.free) :
    (RT.combFreeResourceTheory S hNeutral hClosed).costOn f W =
      RT.genCost f W (RT.comb S RT.free) := by
  ext r; rw [costOn_eq_sInf_comb_inter, genCost_eq_sInf]; rfl

end RelativeToSet

end UniversallyCombinableResourceTheory

/-! ### Concrete Non-Vacuity Witness -/

private def mulTrivialRT : UniversallyCombinableResourceTheory ℕ where
  free := {1}
  comb S T := {x : ℕ | ∃ s ∈ S, ∃ t ∈ T, s * t = x}
  neutral := {1}
  neutral_subset_free := Subset.rfl
  comb_comm S T := by
    ext x
    exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨t, ht, s, hs, mul_comm t s ▸ h⟩,
      fun ⟨t, ht, s, hs, h⟩ ↦ ⟨s, hs, t, ht, mul_comm s t ▸ h⟩⟩
  comb_assoc S T U := by
    ext x
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
      exact ⟨s, hs, t * u, ⟨t, ht, u, hu, rfl⟩, (mul_assoc s t u).symm⟩
    · rintro ⟨s, hs, _, ⟨t, ht, u, hu, rfl⟩, rfl⟩
      exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, u, hu, mul_assoc s t u⟩
  neutral_comb S := by ext x; simp
  free_comb_free_subset := by rintro x ⟨_, rfl, _, rfl, rfl⟩; simp
  comb_eq_biUnion S T := by ext x; simp [eq_comm]

/-- Non-vacuity witness on `(ℕ, *)` with `free = {1}`: for domain `W = {2, 6}` and `f n = n`,
ordinary `yieldOn f W 3 = ⊥` (`-∞`) while generalized yield relative to the downward closed set
`D = R_free ⊠ {2} = {2} ≠ R_free` takes distinct finite values
`genYield f W D 1 = 2 < 6 = genYield f W D 3`. -/
example :
    let W : Set ℕ := {2, 6}
    let D : Set ℕ := mulTrivialRT.comb mulTrivialRT.free {2}
    let f : ℕ → EReal := fun n ↦ (n : EReal)
    mulTrivialRT.IsDownwardClosed D ∧ D ≠ mulTrivialRT.free ∧
      mulTrivialRT.yieldOn f W 3 = ⊥ ∧
      mulTrivialRT.genYield f W D 1 = 2 ∧
      mulTrivialRT.genYield f W D 3 = 6 := by
  intro W D f
  refine ⟨(mulTrivialRT.isDownwardClosed_comb_free_singleton 2).1, ?_, ?_, ?_, ?_⟩
  · intro hEq
    have h2 : (2 : ℕ) ∈ D := (mulTrivialRT.isDownwardClosed_comb_free_singleton 2).2
    rw [hEq] at h2
    simp [mulTrivialRT] at h2
  · rw [mulTrivialRT.yieldOn_eq_sSup_comb_inter]
    have hEmpty : mulTrivialRT.comb mulTrivialRT.free {3} ∩ W = ∅ := by
      ext n; simp [mulTrivialRT, W]
    rw [hEmpty, image_empty, sSup_empty]
  · rw [mulTrivialRT.genYield_eq_sSup]
    have hInter : mulTrivialRT.comb D {1} ∩ W = {2} := by
      ext n; simp [mulTrivialRT, D, W]
    rw [hInter, image_singleton, sSup_singleton]
    rfl
  · rw [mulTrivialRT.genYield_eq_sSup]
    have hInter : mulTrivialRT.comb D {3} ∩ W = {6} := by
      ext n; simp [mulTrivialRT, D, W]
    rw [hInter, image_singleton, sSup_singleton]
    rfl

end Papers.arxiv_1912_07085
