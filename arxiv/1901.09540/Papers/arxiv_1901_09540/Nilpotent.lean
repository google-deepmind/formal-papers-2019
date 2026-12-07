module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Proof of a Conjecture of
   Wiegold for nilpotent Lie algebras", arXiv:1901.09540, https://arxiv.org/abs/1901.09540v2.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Lie.Normalizer
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Structural Properties of Nilpotent Lie Algebras

Auxiliary structural results for nilpotent Lie algebras over a field used in the inductive
proofs of Alexander Skutin's *Proof of a Conjecture of Wiegold for nilpotent Lie algebras*
(`arXiv:1901.09540`).

## Main declarations

- `Papers.arxiv_1901_09540.finiteDimensional_lieSpan_of_finite`: finitely generated subalgebras
  of a nilpotent Lie algebra over a field are finite-dimensional.
- `Papers.arxiv_1901_09540.exists_codim_one_ideal_ge`: every proper subalgebra of a
  finite-dimensional nilpotent Lie algebra is contained in an ideal of codimension `1`.
- `Papers.arxiv_1901_09540.two_le_finrank_quotient_derivedSeries`: a non-abelian
  finite-dimensional nilpotent Lie algebra satisfies `2 ≤ dim (g / [g, g])`.
- `Papers.arxiv_1901_09540.exists_codim_one_ideal_notMem_of_infinite`: avoidance of finitely many
  ideals by a codimension-`1` ideal over an infinite field.
- `Papers.arxiv_1901_09540.exists_codim_one_ideal_pencil_of_finite`: pencil existence of a
  codimension-`1` ideal avoiding `|F| - 1` ideals over a finite field with `|F| ≥ 3`.

## Source correspondence

- `main.tex`, auxiliary steps in Sections 3–5 (lines 139, 145, 167).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_1901_09540

section NilpotentStructure

variable {F : Type*} {g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

private def bracketLayer (s : Set g) : ℕ → Submodule F g
  | 0 => Submodule.span F s
  | k + 1 => ⨆ x ∈ s, (bracketLayer s k).map (LieAlgebra.ad F g x : g →ₗ[F] g)

private def bracketClosure (s : Set g) : ℕ → Submodule F g
  | 0 => bracketLayer s 0
  | k + 1 => bracketClosure s k ⊔ bracketLayer s (k + 1)

private theorem bracketLayer_le_bracketClosure (s : Set g) (k : ℕ) :
    bracketLayer (F := F) s k ≤ bracketClosure s k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_sup_right

private theorem bracketClosure_mono (s : Set g) {m n : ℕ} (h : m ≤ n) :
    bracketClosure (F := F) s m ≤ bracketClosure s n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans le_sup_left

private theorem bracketLayer_le_lcs (s : Set g) (k : ℕ) :
    (bracketLayer (F := F) s k : Submodule F g) ≤
      (LieModule.lowerCentralSeries F g g k : Submodule F g) := by
  induction k with
  | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      exact le_top
  | succ k ih =>
      change ⨆ x ∈ s, (bracketLayer (F := F) s k).map (LieAlgebra.ad F g x : g →ₗ[F] g) ≤ _
      simp only [iSup_le_iff]
      intro x _
      rintro _ ⟨y, hy, rfl⟩
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (ih hy)

private theorem finiteDimensional_map_ad (W : Submodule F g) [FiniteDimensional F W] (x : g) :
    FiniteDimensional F (W.map (LieAlgebra.ad F g x : g →ₗ[F] g)) := by
  let f : W →ₗ[F] g := (LieAlgebra.ad F g x : g →ₗ[F] g).comp W.subtype
  have hrange : LinearMap.range f = W.map (LieAlgebra.ad F g x : g →ₗ[F] g) := by
    ext y
    simp [f]
  rw [← hrange]
  exact LinearMap.finiteDimensional_range f

private theorem finiteDimensional_bracketLayer {s : Set g} (hs : s.Finite) (k : ℕ) :
    FiniteDimensional F (bracketLayer (F := F) s k) := by
  classical
  induction k with
  | zero => exact FiniteDimensional.span_of_finite F hs
  | succ k ih =>
      have heq : bracketLayer (F := F) s (k + 1) =
          hs.toFinset.sup fun x =>
            (bracketLayer (F := F) s k).map (LieAlgebra.ad F g x : g →ₗ[F] g) := by
        rw [Finset.sup_eq_iSup]
        change ⨆ x ∈ s, (bracketLayer (F := F) s k).map (LieAlgebra.ad F g x : g →ₗ[F] g) = _
        refine iSup_congr fun x => ?_
        by_cases hx : x ∈ s
        · have hmem : x ∈ hs.toFinset := hs.mem_toFinset.mpr hx
          simp [hx, hmem]
        · have hmem : x ∉ hs.toFinset := fun hm => hx (hs.mem_toFinset.mp hm)
          simp [hx, hmem]
      rw [heq]
      refine Finset.induction_on hs.toFinset ?_ ?_
      · rw [Finset.sup_empty]
        infer_instance
      · intro a t _ iht
        rw [Finset.sup_insert]
        have := ih
        have := finiteDimensional_map_ad (bracketLayer (F := F) s k) a
        have := iht
        exact Submodule.finiteDimensional_sup _ _

private theorem finiteDimensional_bracketClosure {s : Set g} (hs : s.Finite) (k : ℕ) :
    FiniteDimensional F (bracketClosure (F := F) s k) := by
  induction k with
  | zero => exact finiteDimensional_bracketLayer (F := F) hs 0
  | succ k ih =>
      have := ih
      have := finiteDimensional_bracketLayer (F := F) hs (k + 1)
      exact Submodule.finiteDimensional_sup _ _

private theorem lieSpan_le_bracketClosure_of_lcs_eq_bot {s : Set g} {c : ℕ}
    (hc : LieModule.lowerCentralSeries F g g c = ⊥) :
    (LieSubalgebra.lieSpan F g s : Submodule F g) ≤ bracketClosure (F := F) s c := by
  let W := bracketClosure (F := F) s c
  let K : LieSubalgebra F g :=
    { carrier := {a : g | a ∈ W ∧ ∀ w ∈ W, ⁅a, w⁆ ∈ W}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        exact ⟨W.zero_mem, fun _ _ => by simp⟩
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        exact ⟨W.add_mem ha.1 hb.1, fun w hw => by
          rw [add_lie]; exact W.add_mem (ha.2 w hw) (hb.2 w hw)⟩
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact ⟨W.smul_mem r ha.1, fun w hw => by
          rw [smul_lie]; exact W.smul_mem r (ha.2 w hw)⟩
      lie_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        refine ⟨ha.2 _ hb.1, fun w hw => ?_⟩
        have hjac : ⁅⁅a, b⁆, w⁆ = ⁅a, ⁅b, w⁆⁆ - ⁅b, ⁅a, w⁆⁆ :=
          eq_sub_of_add_eq (leibniz_lie a b w).symm
        rw [hjac]
        exact W.sub_mem (ha.2 _ (hb.2 w hw)) (hb.2 _ (ha.2 w hw)) }
  have hsK : s ⊆ K := by
    intro x hx
    simp only [SetLike.mem_coe, K]
    refine ⟨bracketClosure_mono s (Nat.zero_le c) (Submodule.subset_span hx), ?_⟩
    intro w hw
    have hw_step : ∀ k w, w ∈ bracketClosure (F := F) s k → ⁅x, w⁆ ∈ W := by
      intro k
      induction k with
      | zero =>
          intro w hw0
          have hmem : ⁅x, w⁆ ∈ bracketLayer (F := F) s 1 := by
            change ⁅x, w⁆ ∈ ⨆ y ∈ s,
              (bracketLayer (F := F) s 0).map (LieAlgebra.ad F g y : g →ₗ[F] g)
            exact Submodule.mem_iSup_of_mem x
              (Submodule.mem_iSup_of_mem hx (Submodule.mem_map_of_mem hw0))
          rcases eq_or_ne c 0 with rfl | hc0
          · have h0 : w ∈ (LieModule.lowerCentralSeries F g g 0 : Submodule F g) := by
              rw [LieModule.lowerCentralSeries_zero]; trivial
            rw [hc] at h0; simp at h0; simp [h0]
          · exact bracketClosure_mono s (Nat.one_le_iff_ne_zero.mpr hc0)
              (bracketLayer_le_bracketClosure s 1 hmem)
      | succ k ihk =>
          intro w hwk
          rcases Submodule.mem_sup.mp hwk with ⟨u, hu, v, hv, rfl⟩
          rw [lie_add]
          refine W.add_mem (ihk u hu) ?_
          have hmem : ⁅x, v⁆ ∈ bracketLayer (F := F) s (k + 2) := by
            change ⁅x, v⁆ ∈ ⨆ y ∈ s,
              (bracketLayer (F := F) s (k + 1)).map (LieAlgebra.ad F g y : g →ₗ[F] g)
            exact Submodule.mem_iSup_of_mem x
              (Submodule.mem_iSup_of_mem hx (Submodule.mem_map_of_mem hv))
          by_cases hk2 : k + 2 ≤ c
          · exact bracketClosure_mono s hk2 (bracketLayer_le_bracketClosure s (k + 2) hmem)
          · have hlcs := bracketLayer_le_lcs s (k + 2) hmem
            have hbot := LieModule.antitone_lowerCentralSeries (R := F) (L := g) (M := g)
              (by omega : c ≤ k + 2) hlcs
            rw [hc] at hbot; simp at hbot; simp [hbot]
    exact hw_step c w hw
  exact fun x hx => (LieSubalgebra.lieSpan_le.mpr hsK hx).1

/-- Every finitely generated Lie subalgebra of a nilpotent Lie algebra over a field is
finite-dimensional. -/
theorem finiteDimensional_lieSpan_of_finite [LieRing.IsNilpotent g] {s : Set g} (hs : s.Finite) :
    FiniteDimensional F (LieSubalgebra.lieSpan F g s) := by
  obtain ⟨c, hc⟩ := LieModule.isNilpotent_iff (R := F) (L := g) (M := g).mp inferInstance
  have hle := lieSpan_le_bracketClosure_of_lcs_eq_bot (F := F) (s := s) hc
  have := finiteDimensional_bracketClosure (F := F) hs c
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem exists_span_eq_top_of_finrank_eq_one {V : Type*}
    [AddCommGroup V] [Module F V] (h : Module.finrank F V = 1) :
    ∃ v : V, ∀ w : V, ∃ r : F, r • v = w := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F V)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨v, fun w => ?_⟩
  by_contra hnot
  have hnot_mem : w ∉ (F ∙ v) := fun hm => hnot (Submodule.mem_span_singleton.mp hm)
  have hw0 : w ≠ 0 := fun hwz => hnot_mem (hwz ▸ (F ∙ v).zero_mem)
  have hdisj : Disjoint (F ∙ v) (F ∙ w) := by
    rw [Submodule.disjoint_span_singleton]
    intro hw_mem
    exact False.elim (hnot_mem hw_mem)
  have hfinV : FiniteDimensional F V :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F V)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v) (F ∙ w)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv,
    finrank_span_singleton hw0] at hmod
  have hle := Submodule.finrank_le ((F ∙ v) ⊔ (F ∙ w))
  omega

private theorem lieModule_isNilpotent_quotient_subalgebra [LieRing.IsNilpotent g]
    (H : LieSubalgebra F g) : LieModule.IsNilpotent H (g ⧸ H.toLieSubmodule) := by
  obtain ⟨c, hc⟩ := LieModule.isNilpotent_iff (R := F) (L := g) (M := g).mp inferInstance
  rw [LieModule.isNilpotent_iff (R := F) (L := H) (M := g ⧸ H.toLieSubmodule)]
  refine ⟨c, ?_⟩
  have hle : ∀ k : ℕ, LieModule.lowerCentralSeries F H (g ⧸ H.toLieSubmodule) k ≤
      { carrier := {q | ∃ y ∈ LieModule.lowerCentralSeries F g g k,
          q = Submodule.Quotient.mk (p := H.toSubmodule) y}
        zero_mem' := ⟨0, Submodule.zero_mem _, rfl⟩
        add_mem' := by
          rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
          exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, rfl⟩
        smul_mem' := by
          rintro r _ ⟨y, hy, rfl⟩
          exact ⟨r • y, Submodule.smul_mem _ r hy, rfl⟩
        lie_mem := by
          rintro a _ ⟨y, hy, rfl⟩
          refine ⟨⁅(a : g), y⁆, LieModule.antitone_lowerCentralSeries (R := F) (L := g) (M := g)
            (Nat.le_succ k) ?_, rfl⟩
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hy } := by
    intro k
    induction k with
    | zero =>
        intro q _
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective H.toSubmodule q
        exact ⟨x, LieSubmodule.mem_top x, rfl⟩
    | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
        intro a _ m hm
        obtain ⟨y, hy, rfl⟩ := ih hm
        refine ⟨⁅(a : g), y⁆, ?_, rfl⟩
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hy
  ext q
  simp only [LieSubmodule.mem_bot]
  refine ⟨fun hq => ?_, fun hq => by rw [hq]; exact Submodule.zero_mem _⟩
  obtain ⟨y, hy, rfl⟩ := hle c hq
  rw [hc] at hy
  simp only [LieSubmodule.mem_bot] at hy
  rw [hy]
  rfl

private theorem exists_codim_one_subalgebra_ge [FiniteDimensional F g] [LieRing.IsNilpotent g]
    {H : LieSubalgebra F g} (hH : H ≠ ⊤) :
    ∃ K : LieSubalgebra F g, H ≤ K ∧ Module.finrank F (g ⧸ (K : Submodule F g)) = 1 := by
  have hcodim : 1 ≤ Module.finrank F (g ⧸ (H : Submodule F g)) := by
    by_contra h0
    have hzero : Module.finrank F (g ⧸ (H : Submodule F g)) = 0 := by omega
    have hsub : Subsingleton (g ⧸ H.toSubmodule) := Module.finrank_zero_iff.mp hzero
    exact hH (LieSubalgebra.toSubmodule_injective
      ((Submodule.Quotient.subsingleton_iff (p := H.toSubmodule)).mp hsub))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcodim
  induction d generalizing H with
  | zero => exact ⟨H, le_rfl, by omega⟩
  | succ d ih =>
      have hnt : Nontrivial (g ⧸ H.toLieSubmodule) :=
        (Submodule.Quotient.nontrivial_iff (p := H.toSubmodule)).mpr
          (fun htop => hH (LieSubalgebra.toSubmodule_injective htop))
      have : LieModule.IsNilpotent H (g ⧸ H.toLieSubmodule) :=
        lieModule_isNilpotent_quotient_subalgebra H
      have hnorm : H.normalizer ≠ H := by
        intro heq
        have hbot := (LieSubalgebra.normalizer_eq_self_iff (H := H)).mp heq
        have hnt2 := LieModule.nontrivial_max_triv_of_isNilpotent (R := F) (L := H)
          (M := g ⧸ H.toLieSubmodule)
        rw [hbot] at hnt2
        exact not_subsingleton (⊥ : LieSubmodule F H (g ⧸ H.toLieSubmodule)) inferInstance
      obtain ⟨x, hx_norm, hx_notMem⟩ : ∃ x ∈ H.normalizer, x ∉ H := by
        by_contra hall
        push Not at hall
        exact hnorm (le_antisymm (fun y hy => hall y hy) (LieSubalgebra.le_normalizer (H := H)))
      let K : LieSubalgebra F g :=
        { carrier := ↑((F ∙ x : Submodule F g) ⊔ (H : Submodule F g))
          zero_mem' := Submodule.zero_mem _
          add_mem' := fun ha hb => Submodule.add_mem _ ha hb
          smul_mem' := fun r a ha =>
            ((F ∙ x : Submodule F g) ⊔ (H : Submodule F g)).smul_mem r ha
          lie_mem' := fun ha hb =>
            LieSubalgebra.lie_mem_sup_of_mem_normalizer hx_norm ha hb }
      have hfin_K : Module.finrank F (K : Submodule F g) =
          Module.finrank F (H : Submodule F g) + 1 := by
        have hK_sub : K.toSubmodule = (F ∙ x : Submodule F g) ⊔ (H : Submodule F g) := by
          ext; rfl
        change Module.finrank F K.toSubmodule = Module.finrank F (H : Submodule F g) + 1
        rw [hK_sub]
        have hdisj : Disjoint (F ∙ x) (H : Submodule F g) := by
          rw [disjoint_comm, Submodule.disjoint_span_singleton]
          intro hrx
          exact False.elim (hx_notMem hrx)
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x) (H : Submodule F g)
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (fun (h0 : x = 0) =>
          hx_notMem (h0 ▸ H.zero_mem)), add_comm] at hmod
        exact hmod
      have hquot_H := Submodule.finrank_quotient_add_finrank (H : Submodule F g)
      have hquot_K := Submodule.finrank_quotient_add_finrank (K : Submodule F g)
      have hK_ne : K ≠ ⊤ := by
        intro htop
        rw [htop] at hfin_K
        have htop_fin : Module.finrank F ((⊤ : LieSubalgebra F g) : Submodule F g) =
            Module.finrank F g := finrank_top F g
        omega
      obtain ⟨M, hKM, hM⟩ := ih hK_ne (by omega) (by omega)
      exact ⟨M, le_trans (fun y hy => Submodule.mem_sup_right hy) hKM, hM⟩

private theorem codim_one_subalgebra_is_ideal [FiniteDimensional F g] [LieRing.IsNilpotent g]
    {K : LieSubalgebra F g} (hK : Module.finrank F (g ⧸ (K : Submodule F g)) = 1) :
    ∀ x y : g, y ∈ K → ⁅x, y⁆ ∈ K := by
  have hK_ne : K ≠ ⊤ := by
    intro htop
    rw [htop] at hK
    have : Subsingleton (g ⧸ ((⊤ : LieSubalgebra F g) : Submodule F g)) :=
      (Submodule.Quotient.subsingleton_iff (p := ((⊤ : LieSubalgebra F g) : Submodule F g))).mpr rfl
    have := Module.finrank_zero_of_subsingleton (R := F)
      (M := g ⧸ ((⊤ : LieSubalgebra F g) : Submodule F g))
    omega
  have hnt : Nontrivial (g ⧸ K.toLieSubmodule) :=
    (Submodule.Quotient.nontrivial_iff (p := K.toSubmodule)).mpr
      (fun htop => hK_ne (LieSubalgebra.toSubmodule_injective htop))
  have : LieModule.IsNilpotent K (g ⧸ K.toLieSubmodule) :=
    lieModule_isNilpotent_quotient_subalgebra K
  have hnorm : K.normalizer ≠ K := by
    intro heq
    have hbot := (LieSubalgebra.normalizer_eq_self_iff (H := K)).mp heq
    have hnt2 := LieModule.nontrivial_max_triv_of_isNilpotent (R := F) (L := K)
      (M := g ⧸ K.toLieSubmodule)
    rw [hbot] at hnt2
    exact not_subsingleton (⊥ : LieSubmodule F K (g ⧸ K.toLieSubmodule)) inferInstance
  have hnorm_top : K.normalizer = ⊤ := by
    have hqK := Submodule.finrank_quotient_add_finrank (K : Submodule F g)
    have hqN := Submodule.finrank_quotient_add_finrank (K.normalizer : Submodule F g)
    have hle_fin : Module.finrank F (K : Submodule F g) ≤
        Module.finrank F (K.normalizer : Submodule F g) :=
      Submodule.finrank_mono
        (LieSubalgebra.le_normalizer (H := K) : (K : Submodule F g) ≤ K.normalizer)
    have hlt_fin : Module.finrank F (K : Submodule F g) <
        Module.finrank F (K.normalizer : Submodule F g) := by
      refine lt_of_le_of_ne hle_fin fun heq => hnorm ?_
      have hle_sub : (K : Submodule F g) ≤ K.normalizer.toSubmodule :=
        LieSubalgebra.le_normalizer (H := K)
      exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle_sub heq).symm
    have hfin_top : Module.finrank F (K.normalizer : Submodule F g) = Module.finrank F g := by
      omega
    exact LieSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hfin_top)
  intro x y hy
  have hx : x ∈ K.normalizer := by rw [hnorm_top]; trivial
  exact (LieSubalgebra.mem_normalizer_iff (H := K) x).mp hx y hy

/-- Every proper Lie subalgebra of a finite-dimensional nilpotent Lie algebra is contained in a
Lie ideal of codimension `1`. -/
theorem exists_codim_one_ideal_ge [FiniteDimensional F g] [LieRing.IsNilpotent g]
    {H : LieSubalgebra F g} (hH : H ≠ ⊤) :
    ∃ I : LieIdeal F g, H ≤ I.toLieSubalgebra ∧ Module.finrank F (g ⧸ I.toSubmodule) = 1 := by
  obtain ⟨K, hHK, hcodim⟩ := exists_codim_one_subalgebra_ge hH
  exact ⟨⟨(K : Submodule F g), fun {x y} hy => codim_one_subalgebra_is_ideal hcodim x y hy⟩,
    hHK, hcodim⟩

/-- Every non-abelian finite-dimensional nilpotent Lie algebra `g` satisfies
`2 ≤ dim (g / [g, g])`. -/
theorem two_le_finrank_quotient_derivedSeries [FiniteDimensional F g] [LieRing.IsNilpotent g]
    (h : ¬ IsLieAbelian g) :
    2 ≤ Module.finrank F (g ⧸ (LieAlgebra.derivedSeries F g 1).toSubmodule) := by
  by_contra hlt
  have hle1 : Module.finrank F (g ⧸ (LieAlgebra.derivedSeries F g 1).toSubmodule) ≤ 1 := by omega
  let D := LieAlgebra.derivedSeries F g 1
  have hq_le1 : Module.finrank F (g ⧸ D.toSubmodule) ≤ 1 := hle1
  have hex_x : ∃ x : g, ∀ y : g, ∃ r : F, ∃ d ∈ D, y = r • x + d := by
    rcases Nat.eq_zero_or_pos (Module.finrank F (g ⧸ D.toSubmodule)) with h0 | hpos
    · have hsub : Subsingleton (g ⧸ D.toSubmodule) := Module.finrank_zero_iff.mp h0
      have htop := (Submodule.Quotient.subsingleton_iff (p := D.toSubmodule)).mp hsub
      refine ⟨0, fun y => ⟨0, y, ?_, by simp⟩⟩
      have : y ∈ (⊤ : Submodule F g) := trivial
      rwa [← htop] at this
    · have h1 : Module.finrank F (g ⧸ D.toSubmodule) = 1 := by omega
      obtain ⟨v, hv⟩ := exists_span_eq_top_of_finrank_eq_one h1
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      refine ⟨x, fun y => ?_⟩
      obtain ⟨r, hr⟩ := hv (Submodule.Quotient.mk y)
      refine ⟨r, y - r • x, ?_, by abel⟩
      change y - r • x ∈ D.toSubmodule
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_smul, hr, sub_self]
  obtain ⟨x, hx⟩ := hex_x
  have hD_le_lcs : ∀ k : ℕ, D ≤ LieModule.lowerCentralSeries F g g (k + 1) := by
    intro k
    induction k with
    | zero =>
        change LieAlgebra.derivedSeries F g 1 ≤ LieModule.lowerCentralSeries F g g 1
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
          LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
    | succ k ih =>
        change LieAlgebra.derivedSeries F g 1 ≤ LieModule.lowerCentralSeries F g g (k + 2)
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
        intro y _ z _
        obtain ⟨r₁, d₁, hd₁, rfl⟩ := hx y
        obtain ⟨r₂, d₂, hd₂, rfl⟩ := hx z
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add]
        rw [← lie_skew d₁ x, LieModule.lowerCentralSeries_succ]
        refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
        · rw [smul_neg, Submodule.neg_mem_iff]
          exact Submodule.smul_mem _ r₂
            (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (ih hd₁))
        · exact Submodule.smul_mem _ r₁
            (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (ih hd₂))
        · exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top d₁) (ih hd₂)
  obtain ⟨c, hc⟩ := LieModule.isNilpotent_iff (R := F) (L := g) (M := g).mp inferInstance
  have hD_bot : D = ⊥ := by
    rw [eq_bot_iff]
    exact (hD_le_lcs c).trans (by
      have hle := LieModule.antitone_lowerCentralSeries (R := F) (L := g) (M := g) (Nat.le_succ c)
      rwa [hc] at hle)
  apply h
  rw [← lie_abelian_iff_equiv_lie_abelian (LieIdeal.topEquiv (R := F) (L := g)),
    LieSubmodule.lie_abelian_iff_lie_self_eq_bot, ← LieAlgebra.derivedSeriesOfIdeal_zero
      (R := F) (L := g) ⊤, ← LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def]
  exact hD_bot

private def idealOfQuotientSubmodule (D : LieIdeal F g) (W : Submodule F (g ⧸ D.toSubmodule))
    (hD : LieAlgebra.derivedSeries F g 1 ≤ D) : LieIdeal F g where
  toSubmodule := W.comap (Submodule.mkQ D.toSubmodule)
  lie_mem {x y} _ := by
    change Submodule.mkQ D.toSubmodule ⁅x, y⁆ ∈ W
    have hmem : ⁅x, y⁆ ∈ D := by
      apply hD
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
    exact W.zero_mem

private theorem codim_idealOfQuotientSubmodule (D : LieIdeal F g)
    (W : Submodule F (g ⧸ D.toSubmodule)) (hD : LieAlgebra.derivedSeries F g 1 ≤ D) :
    Module.finrank F (g ⧸ (idealOfQuotientSubmodule D W hD).toSubmodule) =
      Module.finrank F ((g ⧸ D.toSubmodule) ⧸ W) := by
  let f : g →ₗ[F] ((g ⧸ D.toSubmodule) ⧸ W) :=
    (Submodule.mkQ W).comp (Submodule.mkQ D.toSubmodule)
  have hker : LinearMap.ker f = (idealOfQuotientSubmodule D W hD).toSubmodule := by
    ext x
    simp [f, idealOfQuotientSubmodule]
  have hsurj : Function.Surjective f :=
    (Submodule.mkQ_surjective W).comp (Submodule.mkQ_surjective D.toSubmodule)
  rw [← hker]
  exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective f hsurj)

/-- Over an infinite field `F`, a non-abelian finite-dimensional nilpotent Lie algebra `g`
contains an ideal of codimension `1` distinct from every ideal in a given finite family. -/
theorem exists_codim_one_ideal_notMem_of_infinite [FiniteDimensional F g] [LieRing.IsNilpotent g]
    [Infinite F] (h : ¬ IsLieAbelian g) {ι : Type*} [Finite ι] (H : ι → LieIdeal F g) :
    ∃ I : LieIdeal F g, Module.finrank F (g ⧸ I.toSubmodule) = 1 ∧ ∀ i, I ≠ H i := by
  let D := LieAlgebra.derivedSeries F g 1
  have h2 := two_le_finrank_quotient_derivedSeries (F := F) (g := g) h
  let Q := g ⧸ D.toSubmodule
  let b := Module.Basis.ofVectorSpace F Q
  have hcard_b : 2 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex F Q) := by
    rw [← Module.finrank_eq_card_basis b]
    exact h2
  obtain ⟨i₁, i₂, hi₁₂⟩ := (Fintype.one_lt_card_iff
    (α := Module.Basis.ofVectorSpaceIndex F Q)).mp (by omega)
  let W : F → Submodule F Q := fun c => LinearMap.ker (b.coord i₁ + c • b.coord i₂)
  have hW_codim : ∀ c : F, Module.finrank F (Q ⧸ W c) = 1 := by
    intro c
    have hsurj : Function.Surjective (b.coord i₁ + c • b.coord i₂) :=
      fun r => ⟨r • b i₁, by simp [b.coord_apply, hi₁₂]⟩
    simpa [W] using LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective _ hsurj)
  have hW_inj : Function.Injective W := by
    intro c₁ c₂ heq
    have hmem : b i₂ - c₁ • b i₁ ∈ W c₁ := by
      simp [W, LinearMap.mem_ker, b.coord_apply, Ne.symm hi₁₂]
    rw [heq] at hmem
    simp only [W, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
      map_smul, b.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hi₁₂, Finsupp.single_eq_of_ne (Ne.symm hi₁₂), smul_eq_mul,
      mul_zero, mul_one, zero_add] at hmem
    simpa using (sub_eq_zero.mp hmem).symm
  let I_of : F → LieIdeal F g := fun c => idealOfQuotientSubmodule D (W c) le_rfl
  have hI_inj : Function.Injective I_of := by
    intro c₁ c₂ heq
    apply hW_inj
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : x ∈ I_of c₁ ↔ x ∈ I_of c₂ := by rw [heq]
    exact hmem
  have hnot_sub : ¬ Set.range I_of ⊆ Set.range H :=
    fun hsub => Set.infinite_range_of_injective hI_inj ((Set.finite_range H).subset hsub)
  obtain ⟨_, ⟨c, rfl⟩, hc_notMem⟩ := Set.not_subset.mp hnot_sub
  refine ⟨I_of c, ?_, fun i heq => hc_notMem ⟨i, heq.symm⟩⟩
  rw [codim_idealOfQuotientSubmodule]
  exact hW_codim c

/-- Over a finite field `F` with `3 ≤ |F|`, given `|F| - 1` ideals of codimension `1` in a
non-abelian finite-dimensional nilpotent Lie algebra `g`, we can replace a duplicate if necessary
so that `H' i₁ ≠ H' i₂` while preserving their union, and find a codimension-`1` ideal `I`
distinct from all `H' i` such that `I ⊓ H' i₁ = H' i₁ ⊓ H' i₂` and
`I ⊓ H' i₂ = H' i₁ ⊓ H' i₂`. -/
theorem exists_codim_one_ideal_pencil_of_finite [FiniteDimensional F g] [LieRing.IsNilpotent g]
    [Fintype F] (hF : 3 ≤ Fintype.card F) (h : ¬ IsLieAbelian g)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Fintype.card F - 1)
    (H : ι → LieIdeal F g) (hcodim : ∀ i, Module.finrank F (g ⧸ (H i).toSubmodule) = 1) :
    ∃ (H' : ι → LieIdeal F g) (i₁ i₂ : ι) (I : LieIdeal F g),
      (∀ i, Module.finrank F (g ⧸ (H' i).toSubmodule) = 1) ∧
      (⋃ i, (H i : Set g)) ⊆ (⋃ i, (H' i : Set g)) ∧
      H' i₁ ≠ H' i₂ ∧
      Module.finrank F (g ⧸ I.toSubmodule) = 1 ∧
      (∀ i, I ≠ H' i) ∧
      I ⊓ H' i₁ = H' i₁ ⊓ H' i₂ ∧
      I ⊓ H' i₂ = H' i₁ ⊓ H' i₂ := by
  classical
  obtain ⟨i₁, i₂, hi₁₂⟩ := (Fintype.one_lt_card_iff (α := ι)).mp (by omega)
  let D := LieAlgebra.derivedSeries F g 1
  have hD_le : ∀ J : LieIdeal F g, Module.finrank F (g ⧸ J.toSubmodule) = 1 → D ≤ J := by
    intro J hJ
    have hab : IsLieAbelian (g ⧸ J) := by
      obtain ⟨v, hv⟩ := exists_span_eq_top_of_finrank_eq_one hJ
      refine ⟨fun a b => ?_⟩
      obtain ⟨ra, rfl⟩ := hv a
      obtain ⟨rb, rfl⟩ := hv b
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    change LieAlgebra.derivedSeries F g 1 ≤ J
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [← LieIdeal.mkQ_eq_zero, LieHom.map_lie]
    exact trivial_lie_zero (g ⧸ J) (g ⧸ J) _ _
  have hex_second : ∃ J₂ : LieIdeal F g,
      Module.finrank F (g ⧸ J₂.toSubmodule) = 1 ∧ J₂ ≠ H i₁ := by
    by_cases hdiff : H i₂ ≠ H i₁
    · exact ⟨H i₂, hcodim i₂, hdiff⟩
    · push Not at hdiff
      have h2 := two_le_finrank_quotient_derivedSeries (F := F) (g := g) h
      let Q := g ⧸ D.toSubmodule
      let b := Module.Basis.ofVectorSpace F Q
      have hcard_b : 2 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex F Q) := by
        rw [← Module.finrank_eq_card_basis b]
        exact h2
      obtain ⟨a₁, a₂, ha₁₂⟩ := (Fintype.one_lt_card_iff
        (α := Module.Basis.ofVectorSpaceIndex F Q)).mp (by omega)
      let W₁ : Submodule F Q := LinearMap.ker (b.coord a₁)
      let W₂ : Submodule F Q := LinearMap.ker (b.coord a₂)
      have hW₁_codim : Module.finrank F (Q ⧸ W₁) = 1 := by
        have hsurj : Function.Surjective (b.coord a₁) := fun r => ⟨r • b a₁, by simp⟩
        simpa [W₁] using LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective _ hsurj)
      have hW₂_codim : Module.finrank F (Q ⧸ W₂) = 1 := by
        have hsurj : Function.Surjective (b.coord a₂) := fun r => ⟨r • b a₂, by simp⟩
        simpa [W₂] using LinearEquiv.finrank_eq (LinearMap.quotKerEquivOfSurjective _ hsurj)
      let J₁ := idealOfQuotientSubmodule D W₁ le_rfl
      let J₂ := idealOfQuotientSubmodule D W₂ le_rfl
      have hJ₁₂ : J₁ ≠ J₂ := by
        intro heq
        have hmem : b a₂ ∈ W₁ := by
          simp [W₁, LinearMap.mem_ker, b.coord_apply, ha₁₂]
        have hmem_J₁ : ∀ y : g, Submodule.mkQ D.toSubmodule y = b a₂ → y ∈ J₁.toSubmodule :=
          fun y hy => by change Submodule.mkQ D.toSubmodule y ∈ W₁; rwa [hy]
        obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective D.toSubmodule (b a₂)
        have hy_J₂ : y ∈ J₂.toSubmodule := by rw [← heq]; exact hmem_J₁ y hy
        change Submodule.mkQ D.toSubmodule y ∈ W₂ at hy_J₂
        rw [Submodule.mkQ_apply, hy] at hy_J₂
        simp [W₂, LinearMap.mem_ker] at hy_J₂
      by_cases hJ₁H : J₁ ≠ H i₁
      · exact ⟨J₁, (codim_idealOfQuotientSubmodule D W₁ le_rfl).trans hW₁_codim, hJ₁H⟩
      · push Not at hJ₁H
        exact ⟨J₂, (codim_idealOfQuotientSubmodule D W₂ le_rfl).trans hW₂_codim,
          fun heq => hJ₁₂ (hJ₁H.trans heq.symm)⟩
  have hex_H' : ∃ (H' : ι → LieIdeal F g),
      (∀ i, Module.finrank F (g ⧸ (H' i).toSubmodule) = 1) ∧
      (⋃ i, (H i : Set g)) ⊆ (⋃ i, (H' i : Set g)) ∧
      H' i₁ ≠ H' i₂ := by
    by_cases hdiff : H i₂ ≠ H i₁
    · exact ⟨H, hcodim, Set.Subset.rfl, hdiff.symm⟩
    · push Not at hdiff
      obtain ⟨J₂, hJ₂_codim, hJ₂_ne⟩ := hex_second
      let H' : ι → LieIdeal F g := Function.update H i₂ J₂
      refine ⟨H', fun i => ?_, fun x hx => ?_, ?_⟩
      · by_cases hi : i = i₂
        · subst hi
          have hup : H' i = J₂ := Function.update_self i J₂ H
          exact hup ▸ hJ₂_codim
        · have hup : H' i = H i := Function.update_of_ne hi J₂ H
          exact hup ▸ hcodim i
      · rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        by_cases hi : i = i₂
        · subst hi
          rw [hdiff] at hxi
          have hup : H' i₁ = H i₁ := Function.update_of_ne hi₁₂ J₂ H
          exact Set.mem_iUnion.mpr ⟨i₁, hup ▸ hxi⟩
        · have hup : H' i = H i := Function.update_of_ne hi J₂ H
          exact Set.mem_iUnion.mpr ⟨i, hup ▸ hxi⟩
      · have hup₁ : H' i₁ = H i₁ := Function.update_of_ne hi₁₂ J₂ H
        have hup₂ : H' i₂ = J₂ := Function.update_self i₂ J₂ H
        rw [hup₁, hup₂]
        exact hJ₂_ne.symm
  obtain ⟨H', hH'_codim, hH'_cov, hH'_ne⟩ := hex_H'
  let M : LieIdeal F g := H' i₁ ⊓ H' i₂
  have hD_le_M : D ≤ M := le_inf (hD_le _ (hH'_codim i₁)) (hD_le _ (hH'_codim i₂))
  let S₁₂ : Submodule F g := (H' i₁).toSubmodule ⊔ (H' i₂).toSubmodule
  have hsup_top : S₁₂ = ⊤ := by
    by_contra hne
    have hq_sup : 1 ≤ Module.finrank F (g ⧸ S₁₂) := by
      by_contra h0
      have hz : Module.finrank F (g ⧸ S₁₂) = 0 := by omega
      have hsub : Subsingleton (g ⧸ S₁₂) := Module.finrank_zero_iff.mp hz
      exact hne ((Submodule.Quotient.subsingleton_iff (p := S₁₂)).mp hsub)
    have hq1 := Submodule.finrank_quotient_add_finrank (H' i₁).toSubmodule
    have hqsup := Submodule.finrank_quotient_add_finrank S₁₂
    have hq1_val := hH'_codim i₁
    have hle_fin : Module.finrank F (H' i₁).toSubmodule ≤ Module.finrank F S₁₂ :=
      Submodule.finrank_mono (le_sup_left : (H' i₁).toSubmodule ≤ S₁₂)
    have heq_sub : (H' i₁).toSubmodule = S₁₂ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
    have h2_le_1 : (H' i₂).toSubmodule ≤ (H' i₁).toSubmodule := by
      rw [heq_sub]; exact le_sup_right
    have hq2 := Submodule.finrank_quotient_add_finrank (H' i₂).toSubmodule
    have hq2_val := hH'_codim i₂
    have heq_12 : (H' i₂).toSubmodule = (H' i₁).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq h2_le_1 (by omega)
    exact hH'_ne (LieSubmodule.toSubmodule_injective heq_12.symm)
  have hfin_M : Module.finrank F M.toSubmodule + 2 = Module.finrank F g := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (H' i₁).toSubmodule (H' i₂).toSubmodule
    change Module.finrank F S₁₂ + Module.finrank F M.toSubmodule =
      Module.finrank F (H' i₁).toSubmodule + Module.finrank F (H' i₂).toSubmodule at hmod
    rw [hsup_top, finrank_top] at hmod
    have hq1 := Submodule.finrank_quotient_add_finrank (H' i₁).toSubmodule
    have hq2 := Submodule.finrank_quotient_add_finrank (H' i₂).toSubmodule
    have hq1_val := hH'_codim i₁
    have hq2_val := hH'_codim i₂
    omega
  let Q₂ := g ⧸ M.toSubmodule
  have hfin_Q₂ : Module.finrank F Q₂ = 2 := by
    have hqM := Submodule.finrank_quotient_add_finrank M.toSubmodule
    change Module.finrank F Q₂ + Module.finrank F M.toSubmodule = Module.finrank F g at hqM
    omega
  let L₁ : Submodule F Q₂ := (H' i₁).toSubmodule.map (Submodule.mkQ M.toSubmodule)
  let L₂ : Submodule F Q₂ := (H' i₂).toSubmodule.map (Submodule.mkQ M.toSubmodule)
  have hL_disj : Disjoint L₁ L₂ := by
    rw [Submodule.disjoint_def]
    intro q hq1 hq2
    rcases Submodule.mem_map.mp hq1 with ⟨x₁, hx₁, rfl⟩
    rcases Submodule.mem_map.mp hq2 with ⟨x₂, hx₂, heq⟩
    have hdiff_M : x₁ - x₂ ∈ M.toSubmodule := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
        ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, heq, sub_self]
    have hx₁_H2 : x₁ ∈ (H' i₂).toSubmodule := by
      have : x₁ = (x₁ - x₂) + x₂ := by abel
      rw [this]
      exact (H' i₂).toSubmodule.add_mem hdiff_M.2 hx₂
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨hx₁, hx₁_H2⟩
  have hL₁_ne : L₁ ≠ ⊥ := by
    intro hbot
    have hle_M : (H' i₁).toSubmodule ≤ M.toSubmodule := by
      intro x hx
      have : Submodule.mkQ M.toSubmodule x ∈ L₁ := Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have hq1 := Submodule.finrank_quotient_add_finrank (H' i₁).toSubmodule
    have hq1_val := hH'_codim i₁
    have hfin_le := Submodule.finrank_mono hle_M
    omega
  have hL₂_ne : L₂ ≠ ⊥ := by
    intro hbot
    have hle_M : (H' i₂).toSubmodule ≤ M.toSubmodule := by
      intro x hx
      have : Submodule.mkQ M.toSubmodule x ∈ L₂ := Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot] at this
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have hq2 := Submodule.finrank_quotient_add_finrank (H' i₂).toSubmodule
    have hq2_val := hH'_codim i₂
    have hfin_le := Submodule.finrank_mono hle_M
    omega
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₁_ne
  obtain ⟨v₂, hv₂_mem, hv₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₂_ne
  let P : F → Submodule F Q₂ := fun c => F ∙ (v₁ + c • v₂)
  have hP_ne0 : ∀ c : F, v₁ + c • v₂ ≠ 0 := by
    intro c h0
    have hv₁_L₂ : v₁ ∈ L₂ := by
      have : v₁ = (-c) • v₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      rw [this]; exact L₂.smul_mem (-c) hv₂_mem
    exact hv₁_ne (Submodule.disjoint_def.mp hL_disj v₁ hv₁_mem hv₁_L₂)
  have hP_codim : ∀ c : F, Module.finrank F (Q₂ ⧸ P c) = 1 := by
    intro c
    have hqP := Submodule.finrank_quotient_add_finrank (P c)
    have hfin_P : Module.finrank F (P c) = 1 := finrank_span_singleton (hP_ne0 c)
    omega
  have hP_inj : Function.Injective P := by
    intro c₁ c₂ heq
    have hmem : v₁ + c₂ • v₂ ∈ P c₁ := by
      rw [heq]; exact Submodule.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hrel : (1 - r) • v₁ = (r * c₁ - c₂) • v₂ := by
      calc
        (1 - r) • v₁ = v₁ - r • v₁ := by rw [sub_smul, one_smul]
        _ = (v₁ + c₂ • v₂) - r • (v₁ + c₁ • v₂) + (r * c₁ - c₂) • v₂ := by
            rw [smul_add, smul_smul, sub_smul]; abel
        _ = (r * c₁ - c₂) • v₂ := by rw [hr, sub_self, zero_add]
    have hmem_inter : (1 - r) • v₁ ∈ L₁ ⊓ L₂ :=
      ⟨L₁.smul_mem (1 - r) hv₁_mem, hrel ▸ L₂.smul_mem (r * c₁ - c₂) hv₂_mem⟩
    rw [hL_disj.eq_bot, Submodule.mem_bot, smul_eq_zero] at hmem_inter
    have h1r : 1 - r = 0 := hmem_inter.resolve_right hv₁_ne
    have hr1 : r = 1 := (sub_eq_zero.mp h1r).symm
    rw [h1r, zero_smul, hr1, one_mul, eq_comm, smul_eq_zero] at hrel
    exact sub_eq_zero.mp (hrel.resolve_right hv₂_ne)
  have hP_ne_L₂ : ∀ c : F, P c ≠ L₂ := by
    intro c heq
    have hmem : v₁ + c • v₂ ∈ L₂ := by rw [← heq]; exact Submodule.mem_span_singleton_self _
    have hv₁_L₂ : v₁ ∈ L₂ := by
      have : v₁ = (v₁ + c • v₂) - c • v₂ := by abel
      rw [this]; exact L₂.sub_mem hmem (L₂.smul_mem c hv₂_mem)
    exact hv₁_ne (Submodule.disjoint_def.mp hL_disj v₁ hv₁_mem hv₁_L₂)
  let I_of : F → LieIdeal F g := fun c => idealOfQuotientSubmodule M (P c) hD_le_M
  have hI_inj : Function.Injective I_of := by
    intro c₁ c₂ heq
    apply hP_inj
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : x ∈ I_of c₁ ↔ x ∈ I_of c₂ := by rw [heq]
    exact hmem
  have hI_ne_i₂ : ∀ c : F, I_of c ≠ H' i₂ := by
    intro c heq
    apply hP_ne_L₂ c
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · intro hq
      have hx : x ∈ I_of c := hq
      rw [heq] at hx
      exact Submodule.mem_map_of_mem hx
    · intro hq
      rcases Submodule.mem_map.mp hq with ⟨y, hy, hxy⟩
      have hdiff_M : x - y ∈ M.toSubmodule := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
          ← hxy, Submodule.mkQ_apply, sub_self]
      have hx_H₂ : x ∈ (H' i₂).toSubmodule := by
        have : x = (x - y) + y := by abel
        rw [this]; exact (H' i₂).toSubmodule.add_mem hdiff_M.2 hy
      change x ∈ I_of c
      rw [heq]
      exact hx_H₂
  let otherSet : Finset (LieIdeal F g) := (Finset.univ.erase i₂).image H'
  have hcard_other : otherSet.card < Fintype.card F := by
    calc
      otherSet.card ≤ (Finset.univ.erase i₂).card := Finset.card_image_le
      _ = Fintype.card ι - 1 := Finset.card_erase_of_mem (Finset.mem_univ i₂)
      _ < Fintype.card F := by omega
  let candSet : Finset (LieIdeal F g) := Finset.univ.image I_of
  have hcard_cand : candSet.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ hI_inj, Finset.card_univ]
  have hnot_sub : ¬ candSet ⊆ otherSet := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨J, hJ_cand, hJ_not_other⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hJ_cand
  have hI_ne_all : ∀ i : ι, I_of c ≠ H' i := by
    intro i heq
    by_cases hi : i = i₂
    · subst hi; exact hI_ne_i₂ c heq
    · exact hJ_not_other
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, heq.symm⟩)
  have hI_codim : Module.finrank F (g ⧸ (I_of c).toSubmodule) = 1 := by
    rw [codim_idealOfQuotientSubmodule]; exact hP_codim c
  have hI_inter : ∀ j : ι, Module.finrank F (g ⧸ (H' j).toSubmodule) = 1 →
      I_of c ≠ H' j → M ≤ H' j → I_of c ⊓ H' j = M := by
    intro j hj_codim hne_j hM_le_j
    have hM_le_I : M ≤ I_of c := fun x hx => by
      change Submodule.mkQ M.toSubmodule x ∈ P c
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact (P c).zero_mem
    have hle1 : M ≤ I_of c ⊓ H' j := le_inf hM_le_I hM_le_j
    have hle2 : I_of c ⊓ H' j ≤ H' j := inf_le_right
    have hne_inter : (I_of c ⊓ H' j).toSubmodule ≠ (H' j).toSubmodule := by
      intro heq
      have hj_le_I : (H' j).toSubmodule ≤ (I_of c).toSubmodule := by
        rw [← heq]; exact inf_le_left
      have hqI := Submodule.finrank_quotient_add_finrank (I_of c).toSubmodule
      have hqj := Submodule.finrank_quotient_add_finrank (H' j).toSubmodule
      exact hne_j (LieSubmodule.toSubmodule_injective
        (Submodule.eq_of_le_of_finrank_eq hj_le_I (by omega)).symm)
    have hqj := Submodule.finrank_quotient_add_finrank (H' j).toSubmodule
    have hfin_lt : Module.finrank F (I_of c ⊓ H' j).toSubmodule <
        Module.finrank F (H' j).toSubmodule :=
      lt_of_le_of_ne (Submodule.finrank_mono hle2)
        (fun heq => hne_inter (Submodule.eq_of_le_of_finrank_eq hle2 heq))
    have hfin_ge : Module.finrank F M.toSubmodule ≤
        Module.finrank F (I_of c ⊓ H' j).toSubmodule :=
      Submodule.finrank_mono hle1
    exact LieSubmodule.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq hle1 (by omega)).symm
  refine ⟨H', i₁, i₂, I_of c, hH'_codim, hH'_cov, hH'_ne, hI_codim, hI_ne_all, ?_, ?_⟩
  · exact hI_inter i₁ (hH'_codim i₁) (hI_ne_all i₁) inf_le_left
  · exact hI_inter i₂ (hH'_codim i₂) (hI_ne_all i₂) inf_le_right

end NilpotentStructure

end Papers.arxiv_1901_09540
