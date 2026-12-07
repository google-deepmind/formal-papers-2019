module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerco van Heerdt, Clemens Kupke, Jurriaan
   Rot, Alexandra Silva, "Learning Weighted Automata over Principal Ideal Domains",
   arXiv:1911.04404, https://arxiv.org/abs/1911.04404. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Learning Weighted Automata over Principal Ideal Domains

Core mathematical objects for arXiv:1911.04404 ("Learning Weighted Automata over Principal Ideal
Domains" by Gerco van Heerdt, Clemens Kupke, Jurriaan Rot, and Alexandra Silva), covering
Section 3 (`sec:prelims`), Section 4 (`sec:algo`), and computability specifications for
Section 4 (`def:closedness-strategy`, `def:solvability`) and Section 6 (`sec:PIDs`).

## Main definitions

* `linearise`, `unlinearise`, `lineariseEquiv`: linearisation of functions into a semimodule
  (`def:linearisation`, `main.tex:573-587`).
* `WFA`, `WFA.reachWord`, `WFA.reach`, `WFA.obs`, `WFA.language`, `IsRecognizable`: weighted
  finite automata over an arbitrary semiring (`def:wfa`, `main.tex:591-630`), together with
  `WFA.toCslibRep` bridging to `Cslib.Automata.Weighted.Rep`.
* `FinTable`, `row`, `srow`, `rowLin`, `tableSubmodule`, `tableInfSubmodule`, `hankelSubmodule`:
  observation tables and Hankel matrices (`main.tex:641-652`, `def:hankel`, `main.tex:779-782`).
* `IsTableClosed`, `ClosednessStrategy`, `hypothesis`, `AlgStep`, `AlgTerminal`, `IsInfiniteRun`,
  `AlgTerminates`: abstract weighted `L*` learning algorithm (`def:closedness-strategy`,
  `alg:main`, `main.tex:658-728`).
* `ProgressMeasure`, `SatisfiesACC`: termination hypotheses (`def:progress-measure`,
  `def:ascending`, `main.tex:756-793`).
* `IsLinearSol`, `IsSolvable`, `ComputableSemiringOps`, `ComputableRingOps`,
  `EffectiveFactorization`, `EncodedWFA`, `UniformClosednessStrategy`: computability notions for
  solvability (`def:solvability`, `main.tex:690-692`), Proposition 1 (`prop:strategy`), and
  Proposition 4 (`prop:pidsolvable`).
-/

public section

namespace Papers.arxiv_1911_04404

open Finset

/-! ### Section 3: Linearisation (`def:linearisation`) -/

section Linearisation

variable {S : Type*} [Semiring S] {X : Type*} {M : Type*} [AddCommMonoid M] [Module S M]

/-- The linearisation `f♯ : (X →₀ S) →ₗ[S] M` of a function `f : X → M`
(`def:linearisation`, `main.tex:573-577`), backed directly by Mathlib's
`Finsupp.linearCombination`. -/
noncomputable abbrev linearise (f : X → M) : (X →₀ S) →ₗ[S] M :=
  Finsupp.linearCombination S f

/-- The inverse `g† : X → M` of linearisation (`def:linearisation`, `main.tex:578-586`),
evaluating a semimodule homomorphism `g : (X →₀ S) →ₗ[S] M` on point masses `∂ₓ`. -/
noncomputable def unlinearise (g : (X →₀ S) →ₗ[S] M) : X → M :=
  fun x ↦ g (Finsupp.single x (1 : S))

theorem unlinearise_apply (g : (X →₀ S) →ₗ[S] M) (x : X) :
    unlinearise g x = g (Finsupp.single x (1 : S)) := by rfl

theorem linearise_single (f : X → M) (x : X) (r : S) :
    linearise f (Finsupp.single x r) = r • f x :=
  Finsupp.linearCombination_single S r x

@[simp]
theorem unlinearise_linearise (f : X → M) : unlinearise (linearise (S := S) f) = f := by
  funext x
  simp [unlinearise]

@[simp]
theorem linearise_unlinearise (g : (X →₀ S) →ₗ[S] M) : linearise (unlinearise g) = g := by
  ext x
  simp [unlinearise]

/-- Bijection `(X → M) ≃ ((X →₀ S) →ₗ[S] M)` witnessing the universal property of the free
semimodule `X →₀ S` (`def:linearisation`, `main.tex:573-587`). -/
noncomputable def lineariseEquiv : (X → M) ≃ ((X →₀ S) →ₗ[S] M) where
  toFun := linearise
  invFun := unlinearise
  left_inv := unlinearise_linearise
  right_inv := linearise_unlinearise

theorem linearise_apply_finset [Fintype X] (f : X → M) (α : X →₀ S) :
    linearise f α = ∑ x : X, α x • f x := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro x
  simp

end Linearisation

/-! ### Section 3: Weighted Finite Automata (`def:wfa`) -/

/-- A weighted finite automaton (WFA) `(Q, δ, i, o)` over semiring `S`, alphabet `A`, and state
type `Q` (`def:wfa`, `main.tex:591-593`). -/
@[ext]
structure WFA (S A Q : Type*) where
  /-- Transition function `δ : Q → A → (Q → S)`. -/
  delta : Q → A → (Q → S)
  /-- Initial weight vector `i : Q → S`. -/
  init : Q → S
  /-- Output weight vector `o : Q → S`. -/
  out : Q → S

namespace WFA

section Semiring

variable {S A Q : Type*} [Semiring S] [Fintype Q]

/-- Convert a state-weight vector `Q → S` to an element of the free semimodule `Q →₀ S`. -/
noncomputable def vecToFinsupp (v : Q → S) : Q →₀ S :=
  Finsupp.equivFunOnFinite.symm v

@[simp]
theorem vecToFinsupp_apply (v : Q → S) (q : Q) : vecToFinsupp v q = v q := by rfl

theorem vecToFinsupp_eq_sum (v : Q → S) :
    vecToFinsupp v = ∑ q : Q, v q • Finsupp.single q (1 : S) := by
  classical
  ext r
  change v r = Finsupp.applyAddHom r _
  rw [map_sum]
  simp [Finsupp.single_apply]

@[simp]
theorem vecToFinsupp_zero : vecToFinsupp (0 : Q → S) = 0 := by
  ext q; rfl

/-- Single-letter transition step `m ↦ δ♯(m)(a)` on the free semimodule `Q →₀ S`. -/
noncomputable def deltaStep (aut : WFA S A Q) (a : A) : (Q →₀ S) →ₗ[S] (Q →₀ S) :=
  linearise (fun q ↦ vecToFinsupp (aut.delta q a))

@[simp]
theorem deltaStep_single (aut : WFA S A Q) (a : A) (q : Q) :
    aut.deltaStep a (Finsupp.single q (1 : S)) = vecToFinsupp (aut.delta q a) := by
  simp [deltaStep]

theorem deltaStep_eq_sum (aut : WFA S A Q) (a : A) (m : Q →₀ S) :
    aut.deltaStep a m = ∑ q : Q, m q • vecToFinsupp (aut.delta q a) := by
  rw [deltaStep, linearise_apply_finset]

theorem deltaStep_apply (aut : WFA S A Q) (a : A) (m : Q →₀ S) (q' : Q) :
    aut.deltaStep a m q' = ∑ q : Q, m q * aut.delta q a q' := by
  rw [deltaStep, linearise_apply_finset]
  change Finsupp.applyAddHom q' (∑ x : Q, m x • vecToFinsupp (aut.delta x a)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [vecToFinsupp]

/-- The unlinearised reachability map `reach_A† : A* → V(Q)` (`main.tex:600, 604`). -/
noncomputable def reachWord (aut : WFA S A Q) : List A → (Q →₀ S) :=
  List.foldl (fun m a ↦ aut.deltaStep a m) (vecToFinsupp aut.init)

@[simp]
theorem reachWord_nil (aut : WFA S A Q) :
    aut.reachWord [] = vecToFinsupp aut.init := by rfl

@[simp]
theorem reachWord_append_singleton (aut : WFA S A Q) (u : List A) (a : A) :
    aut.reachWord (u ++ [a]) = aut.deltaStep a (aut.reachWord u) := by
  simp [reachWord]

/-- The reachability homomorphism `reach_A : V(A*) →ₗ[S] V(Q)` (`main.tex:597-605`). -/
noncomputable def reach (aut : WFA S A Q) : (List A →₀ S) →ₗ[S] (Q →₀ S) :=
  linearise aut.reachWord

@[simp]
theorem unlinearise_reach (aut : WFA S A Q) : unlinearise aut.reach = aut.reachWord :=
  unlinearise_linearise aut.reachWord

/-- The observability functional `m ↦ obs_A(m)(u)` for a word `u : List A`
(`main.tex:602-607`). -/
noncomputable def obsWord (aut : WFA S A Q) : List A → ((Q →₀ S) →ₗ[S] S)
  | [] => linearise aut.out
  | a :: u => (aut.obsWord u).comp (aut.deltaStep a)

@[simp]
theorem obsWord_nil (aut : WFA S A Q) (m : Q →₀ S) :
    aut.obsWord [] m = linearise aut.out m := by rfl

@[simp]
theorem obsWord_cons (aut : WFA S A Q) (a : A) (u : List A) (m : Q →₀ S) :
    aut.obsWord (a :: u) m = aut.obsWord u (aut.deltaStep a m) := by rfl

/-- The observability homomorphism `obs_A : V(Q) →ₗ[S] (A* → S)` (`main.tex:596-607`). -/
noncomputable def obs (aut : WFA S A Q) : (Q →₀ S) →ₗ[S] (List A → S) where
  toFun m u := aut.obsWord u m
  map_add' m₁ m₂ := by funext u; exact (aut.obsWord u).map_add m₁ m₂
  map_smul' r m := by funext u; exact (aut.obsWord u).map_smul r m

@[simp]
theorem obs_nil (aut : WFA S A Q) (m : Q →₀ S) :
    aut.obs m [] = linearise aut.out m := by rfl

@[simp]
theorem obs_cons (aut : WFA S A Q) (m : Q →₀ S) (a : A) (u : List A) :
    aut.obs m (a :: u) = aut.obs (aut.deltaStep a m) u := by rfl

/-- The weighted language `L_A : A* → S` accepted by `aut` (`main.tex:629`). -/
noncomputable def language (aut : WFA S A Q) : List A → S :=
  aut.obs (vecToFinsupp aut.init)

theorem language_apply (aut : WFA S A Q) (w : List A) :
    aut.language w = aut.obs (vecToFinsupp aut.init) w := by rfl

theorem obs_reachWord (aut : WFA S A Q) (u v : List A) :
    aut.obs (aut.reachWord u) v = aut.language (u ++ v) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp [language]
  | append_singleton u a ih =>
    rw [reachWord_append_singleton, ← obs_cons, ih (a :: v),
      List.append_assoc, List.singleton_append]

/-- Equivalence of the two definitions of the language accepted by a WFA (`main.tex:630`):
`L_A(u) = o♯(reach_A†(u))`. -/
theorem language_eq_out_reachWord (aut : WFA S A Q) (u : List A) :
    aut.language u = linearise aut.out (aut.reachWord u) := by
  have h := aut.obs_reachWord u []
  simpa using h.symm

/-- Reindexing states along an equivalence preserves the accepted language. -/
def reindex {Q' : Type*} (aut : WFA S A Q) (e : Q ≃ Q') : WFA S A Q' where
  delta q' a r' := aut.delta (e.symm q') a (e.symm r')
  init q' := aut.init (e.symm q')
  out q' := aut.out (e.symm q')

theorem reindex_obs {Q' : Type*} [Fintype Q'] (aut : WFA S A Q) (e : Q ≃ Q')
    (m : Q →₀ S) (w : List A) :
    (aut.reindex e).obs (m.mapDomain e) w = aut.obs m w := by
  induction w generalizing m with
  | nil =>
    simp only [obs_nil, linearise_apply_finset]
    refine Fintype.sum_equiv e.symm _ _ fun q' ↦ ?_
    simp [reindex, Finsupp.mapDomain_equiv_apply]
  | cons a u ih =>
    simp only [obs_cons]
    have hstep : (aut.reindex e).deltaStep a (m.mapDomain e) =
        (aut.deltaStep a m).mapDomain e := by
      ext q'
      rw [deltaStep_apply, Finsupp.mapDomain_equiv_apply, deltaStep_apply]
      refine Fintype.sum_equiv e.symm _ _ fun r' ↦ ?_
      simp [reindex, Finsupp.mapDomain_equiv_apply]
    rw [hstep, ih]

theorem reindex_language {Q' : Type*} [Fintype Q'] (aut : WFA S A Q) (e : Q ≃ Q') :
    (aut.reindex e).language = aut.language := by
  funext w
  rw [language, language]
  have hinit : vecToFinsupp (aut.reindex e).init = (vecToFinsupp aut.init).mapDomain e := by
    ext q'
    simp [reindex, Finsupp.mapDomain_equiv_apply]
  rw [hinit, reindex_obs]

end Semiring

section CslibBridge

/-- Convert a `WFA S A Q` to a `Cslib.Automata.Weighted.Rep S A Q` linear representation from
`CslibFrontier.Computability.Automata.Weighted.Rep`. -/
def toCslibRep {S A Q : Type*} (aut : WFA S A Q) : Cslib.Automata.Weighted.Rep S A Q where
  lam := aut.init
  mu a q q' := aut.delta q a q'
  gam := aut.out

theorem toCslibRep_tail {S A Q : Type*} [CommRing S] [Fintype Q] (aut : WFA S A Q)
    (w : List A) (q : Q) :
    aut.toCslibRep.tail w q = aut.obs (Finsupp.single q (1 : S)) w := by
  induction w generalizing q with
  | nil =>
    simp [Cslib.Automata.Weighted.Rep.tail, toCslibRep]
  | cons a u ih =>
    rw [Cslib.Automata.Weighted.Rep.tail, obs_cons, deltaStep_single]
    rw [Matrix.mulVec, dotProduct]
    rw [vecToFinsupp_eq_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ih q']
    rfl

/-- Over any commutative ring `S`, the language accepted by `aut` coincides identically with
`Cslib.Automata.Weighted.Rep.series` of `aut.toCslibRep`. -/
theorem toCslibRep_series {S A Q : Type*} [CommRing S] [Fintype Q] (aut : WFA S A Q) :
    aut.toCslibRep.series = aut.language := by
  funext w
  rw [Cslib.Automata.Weighted.Rep.series, dotProduct, language]
  rw [vecToFinsupp_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, toCslibRep_tail]
  rfl

end CslibBridge

end WFA

/-- A weighted language `L : List A → S` is *recognizable* (accepted by a WFA over `S`) if there
exists a finite-state WFA whose language is `L` (`main.tex:629`). -/
def IsRecognizable {S A : Type*} [Semiring S] (L : List A → S) : Prop :=
  ∃ (n : ℕ) (aut : WFA S A (Fin n)), aut.language = L

theorem isRecognizable_iff {S A : Type*} [Semiring S] {L : List A → S} :
    IsRecognizable L ↔ ∃ (n : ℕ) (aut : WFA S A (Fin n)), aut.language = L := by rfl

theorem IsRecognizable.of_wfa {S A Q : Type*} [Semiring S] [Fintype Q] (aut : WFA S A Q) :
    IsRecognizable aut.language := by
  refine ⟨Fintype.card Q, aut.reindex (Fintype.equivFin Q), ?_⟩
  exact aut.reindex_language (Fintype.equivFin Q)

/-! ### Section 4: Observation Tables, Hankel Matrix, Closedness, and Algorithm 1 -/

/-- A finite observation table `(S, E) ∈ Table_fin` (`main.tex:641-643`). -/
@[ext]
structure FinTable (A : Type*) where
  /-- Finite set of row-label words `S ⊆ A*`. -/
  rows : Finset (List A)
  /-- Finite set of column-label words `E ⊆ A*`. -/
  cols : Finset (List A)

section Tables

variable {S A : Type*}

/-- Row function `row_{(R, C, L)} : R → (C → S)` defined by `row(w)(v) = L(wv)`
(`main.tex:644-650`). -/
def row (L : List A → S) (R C : Set (List A)) : ↥R → (↥C → S) :=
  fun w v ↦ L (w.1 ++ v.1)

/-- Successor row function `srow_{(C, L)} : A* × A → (C → S)` defined by `srow(wa)(v) = L(wav)`
(`main.tex:644-650`). -/
def srow (L : List A → S) (C : Set (List A)) (w : List A) (a : A) : ↥C → S :=
  fun v ↦ L (w ++ [a] ++ v.1)

theorem row_apply (L : List A → S) (R C : Set (List A)) (w : ↥R) (v : ↥C) :
    row L R C w v = L (w.1 ++ v.1) := by rfl

theorem srow_apply (L : List A → S) (C : Set (List A)) (w : List A) (a : A) (v : ↥C) :
    srow L C w a v = L (w ++ [a] ++ v.1) := by rfl

variable [Semiring S]

/-- Linearised row map `row♯ : (R →₀ S) →ₗ[S] (C → S)`. -/
noncomputable def rowLin (L : List A → S) (R C : Set (List A)) : (↥R →₀ S) →ₗ[S] (↥C → S) :=
  linearise (row L R C)

theorem rowLin_apply (L : List A → S) (R C : Set (List A)) (α : ↥R →₀ S) (v : ↥C) :
    rowLin L R C α v = α.sum fun w r ↦ r * L (w.1 ++ v.1) := by
  rw [rowLin, Finsupp.linearCombination_apply]
  rw [Finsupp.sum, Finset.sum_apply]
  rfl

/-- Semimodule generated by an observation table `(R, C)` (`def:hankel`, `main.tex:779-780`). -/
noncomputable def tableSubmodule (L : List A → S) (R C : Set (List A)) : Submodule S (↥C → S) :=
  LinearMap.range (rowLin L R C)

theorem tableSubmodule_eq_range (L : List A → S) (R C : Set (List A)) :
    tableSubmodule L R C = LinearMap.range (rowLin L R C) := by rfl

theorem mem_tableSubmodule_iff (L : List A → S) (R C : Set (List A)) (f : ↥C → S) :
    f ∈ tableSubmodule L R C ↔ ∃ α : ↥R →₀ S, rowLin L R C α = f := by rfl

theorem rowLin_single (L : List A → S) (R C : Set (List A)) (w : ↥R) (r : S) (v : ↥C) :
    rowLin L R C (Finsupp.single w r) v = r * L (w.1 ++ v.1) := by
  simp [rowLin, row]

/-- Linearised row map for the semi-infinite table `(R, A*)` (`main.tex:805`). -/
noncomputable def rowInfLin (L : List A → S) (R : Set (List A)) : (↥R →₀ S) →ₗ[S] (List A → S) :=
  linearise (fun (w : ↥R) (v : List A) ↦ L (w.1 ++ v))

theorem rowInfLin_apply (L : List A → S) (R : Set (List A)) (α : ↥R →₀ S) (v : List A) :
    rowInfLin L R α v = α.sum fun w r ↦ r * L (w.1 ++ v) := by
  rw [rowInfLin, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

theorem rowInfLin_single (L : List A → S) (R : Set (List A)) (w : ↥R) (r : S) (v : List A) :
    rowInfLin L R (Finsupp.single w r) v = r * L (w.1 ++ v) := by
  simp [rowInfLin]

/-- Semimodule `H_R` generated by `(R, A*)` (`main.tex:805`). -/
noncomputable def tableInfSubmodule (L : List A → S) (R : Set (List A)) :
    Submodule S (List A → S) :=
  LinearMap.range (rowInfLin L R)

theorem tableInfSubmodule_eq_range (L : List A → S) (R : Set (List A)) :
    tableInfSubmodule L R = LinearMap.range (rowInfLin L R) := by rfl

theorem mem_tableInfSubmodule_iff (L : List A → S) (R : Set (List A)) (f : List A → S) :
    f ∈ tableInfSubmodule L R ↔ ∃ α : ↥R →₀ S, rowInfLin L R α = f := by rfl

/-- Linearised full Hankel row map `row_{(A*, A*, L)}♯ : (A* →₀ S) →ₗ[S] (A* → S)`. -/
noncomputable def rowFullLin (L : List A → S) : (List A →₀ S) →ₗ[S] (List A → S) :=
  linearise (fun (w v : List A) ↦ L (w ++ v))

theorem rowFullLin_apply (L : List A → S) (α : List A →₀ S) (v : List A) :
    rowFullLin L α v = α.sum fun w r ↦ r * L (w ++ v) := by
  rw [rowFullLin, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

theorem rowFullLin_single (L : List A → S) (w : List A) (r : S) (v : List A) :
    rowFullLin L (Finsupp.single w r) v = r * L (w ++ v) := by
  simp [rowFullLin]

/-- The Hankel matrix of `L`, defined as the semimodule generated by `(A*, A*)`
(`def:hankel`, `main.tex:779-782`). -/
noncomputable def hankelSubmodule (L : List A → S) : Submodule S (List A → S) :=
  LinearMap.range (rowFullLin L)

theorem hankelSubmodule_eq_range (L : List A → S) :
    hankelSubmodule L = LinearMap.range (rowFullLin L) := by rfl

theorem mem_hankelSubmodule_iff (L : List A → S) (f : List A → S) :
    f ∈ hankelSubmodule L ↔ ∃ α : List A →₀ S, rowFullLin L α = f := by rfl

/-- For a WFA `aut`, `obs_A ∘ reach_A = rowFullLin L_A` (`main.tex:1069`). -/
theorem WFA.obs_comp_reach {Q : Type*} [Fintype Q] (aut : WFA S A Q) :
    aut.obs.comp aut.reach = rowFullLin aut.language := by
  ext w v
  simp [WFA.reach, rowFullLin, aut.obs_reachWord]

theorem tableInfSubmodule_le_hankel (L : List A → S) (R : Set (List A)) :
    tableInfSubmodule L R ≤ hankelSubmodule L := by
  rintro _ ⟨α, rfl⟩
  refine ⟨α.mapDomain Subtype.val, ?_⟩
  ext v
  rw [rowFullLin_apply, rowInfLin_apply, Finsupp.sum_mapDomain_index]
  · intro _; simp
  · intro _ _ _; rw [add_mul]

theorem tableInfSubmodule_mono (L : List A → S) {R₁ R₂ : Set (List A)} (h : R₁ ⊆ R₂) :
    tableInfSubmodule L R₁ ≤ tableInfSubmodule L R₂ := by
  rintro _ ⟨α, rfl⟩
  refine ⟨α.mapDomain (Set.inclusion h), ?_⟩
  ext v
  rw [rowInfLin_apply, rowInfLin_apply, Finsupp.sum_mapDomain_index]
  · intro _; simp
  · intro _ _ _; rw [add_mul]

/-- Restriction linear map from `(C₂ → S)` to `(C₁ → S)` for `C₁ ⊆ C₂`. -/
def restrictCols {C₁ C₂ : Set (List A)} (h : C₁ ⊆ C₂) : (↥C₂ → S) →ₗ[S] (↥C₁ → S) where
  toFun f v := f ⟨v.1, h v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictCols_rowLin (L : List A → S) (R : Set (List A)) {C₁ C₂ : Set (List A)}
    (h : C₁ ⊆ C₂) (α : ↥R →₀ S) :
    restrictCols h (rowLin L R C₂ α) = rowLin L R C₁ α := by
  ext v
  simp [restrictCols, rowLin_apply]

@[simp]
theorem restrictCols_srow (L : List A → S) {C₁ C₂ : Set (List A)} (h : C₁ ⊆ C₂)
    (w : List A) (a : A) :
    restrictCols h (srow L C₂ w a) = srow L C₁ w a := by
  ext v
  rfl

/-- Restriction linear map from `(A* → S)` to `(C → S)`. -/
def restrictAllCols (C : Set (List A)) : (List A → S) →ₗ[S] (↥C → S) where
  toFun f v := f v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictAllCols_rowInfLin (L : List A → S) (R C : Set (List A)) (α : ↥R →₀ S) :
    restrictAllCols C (rowInfLin L R α) = rowLin L R C α := by
  ext v
  simp [restrictAllCols, rowInfLin_apply, rowLin_apply]

theorem restrictAllCols_srow (L : List A → S) (C : Set (List A)) (w : List A) (a : A) :
    restrictAllCols C (fun v ↦ L (w ++ [a] ++ v)) = srow L C w a := by
  ext v
  rfl

/-- Closedness of an observation table `(R, C)` for `L` (`main.tex:658-660`). -/
def IsTableClosed (L : List A → S) (R C : Set (List A)) : Prop :=
  ∀ w ∈ R, ∀ a : A, ∃ α : ↥R →₀ S, rowLin L R C α = srow L C w a

theorem isTableClosed_iff (L : List A → S) (R C : Set (List A)) :
    IsTableClosed L R C ↔ ∀ w ∈ R, ∀ a : A, ∃ α : ↥R →₀ S, rowLin L R C α = srow L C w a := by
  rfl

/-- A closedness strategy for `L` (`def:closedness-strategy`, `main.tex:666-674`), assigning to
every finite table `T` and successor `w · a ∈ T.rows · A` either `none` (when no linear
combination exists) or `some α` witnessing `row♯(α) = srow(wa)`. -/
structure ClosednessStrategy (L : List A → S) where
  /-- Decision/witness function `cs_{(S, E)}(wa) ∈ {⊥} ∪ V(S)`. -/
  eval : (T : FinTable A) → (w : List A) → w ∈ T.rows → A → Option (↥(T.rows : Set (List A)) →₀ S)
  /-- Soundness of `⊥`: if `eval` returns `none`, no linear combination exists. -/
  none_spec : ∀ (T : FinTable A) (w : List A) (hw : w ∈ T.rows) (a : A),
    eval T w hw a = none →
    ¬ ∃ α : ↥(T.rows : Set (List A)) →₀ S, rowLin L T.rows T.cols α = srow L T.cols w a
  /-- Soundness of `some α`: `row♯(α) = srow(wa)`. -/
  some_spec : ∀ (T : FinTable A) (w : List A) (hw : w ∈ T.rows) (a : A)
    (α : ↥(T.rows : Set (List A)) →₀ S),
    eval T w hw a = some α →
    rowLin L T.rows T.cols α = srow L T.cols w a

theorem ClosednessStrategy.isTableClosed_iff {L : List A → S} (cs : ClosednessStrategy L)
    (T : FinTable A) :
    IsTableClosed L T.rows T.cols ↔
      ∀ (w : List A) (hw : w ∈ T.rows) (a : A), (cs.eval T w hw a).isSome := by
  constructor
  · intro hcl w hw a
    cases h : cs.eval T w hw a with
    | none => exact absurd (hcl w hw a) (cs.none_spec T w hw a h)
    | some _ => rfl
  · intro h w hw a
    have hs := h w hw a
    cases h' : cs.eval T w hw a with
    | none => simp [h'] at hs
    | some α => exact ⟨α, cs.some_spec T w hw a α h'⟩

/-- All suffixes of a word `w` (`main.tex:722`), computed as a `Finset`. -/
def suffixes [DecidableEq A] : List A → Finset (List A)
  | [] => {[]}
  | a :: w => insert (a :: w) (suffixes w)

theorem mem_suffixes_iff [DecidableEq A] {w v : List A} :
    v ∈ suffixes w ↔ v <:+ w := by
  induction w generalizing v with
  | nil => simp [suffixes]
  | cons a w ih =>
    simp only [suffixes, Finset.mem_insert, ih, List.suffix_cons_iff]

theorem self_mem_suffixes [DecidableEq A] (w : List A) : w ∈ suffixes w :=
  mem_suffixes_iff.mpr (List.suffix_refl w)

theorem nil_mem_suffixes [DecidableEq A] (w : List A) : [] ∈ suffixes w :=
  mem_suffixes_iff.mpr List.nil_suffix

theorem tail_mem_suffixes [DecidableEq A] {w u : List A} {a : A}
    (h : a :: u ∈ suffixes w) : u ∈ suffixes w := by
  rw [mem_suffixes_iff] at h ⊢
  exact (List.suffix_cons a u).trans h

/-- Hypothesis WFA constructed from a finite table `T` and closedness strategy `cs`
(`alg:main`, lines 6–10, `main.tex:715-720`). -/
noncomputable def hypothesis (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) : WFA S A ↥(T.rows : Set (List A)) where
  delta s a s' := (cs.eval T s.1 s.2 a).elim 0 (fun α ↦ α s')
  init s := if s.1 = [] then 1 else 0
  out s := L s.1

@[simp]
theorem hypothesis_out (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) (s : ↥(T.rows : Set (List A))) :
    (hypothesis L cs T).out s = L s.1 := by rfl

theorem hypothesis_delta_eq (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) (s : ↥(T.rows : Set (List A))) (a : A)
    {α : ↥(T.rows : Set (List A)) →₀ S} (hα : cs.eval T s.1 s.2 a = some α) :
    WFA.vecToFinsupp ((hypothesis L cs T).delta s a) = α := by
  ext s'
  simp [hypothesis, hα]

theorem hypothesis_rowLin_delta (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) (hcl : IsTableClosed L T.rows T.cols)
    (s : ↥(T.rows : Set (List A))) (a : A) :
    rowLin L T.rows T.cols (WFA.vecToFinsupp ((hypothesis L cs T).delta s a)) =
      srow L T.cols s.1 a := by
  have hs := (cs.isTableClosed_iff T).mp hcl s.1 s.2 a
  cases h : cs.eval T s.1 s.2 a with
  | none => simp [h] at hs
  | some α =>
    rw [hypothesis_delta_eq L cs T s a h]
    exact cs.some_spec T s.1 s.2 a α h

theorem hypothesis_init_eq_single (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) (hε : [] ∈ T.rows) :
    WFA.vecToFinsupp (hypothesis L cs T).init =
      Finsupp.single ⟨[], hε⟩ (1 : S) := by
  ext s
  by_cases hs : s.1 = []
  · have hEq : s = ⟨[], hε⟩ := Subtype.ext hs
    subst hEq
    simp [hypothesis]
  · have hNe : (⟨[], hε⟩ : ↥(T.rows : Set (List A))) ≠ s :=
      fun h ↦ hs (congrArg Subtype.val h).symm
    simp [hypothesis, hs, hNe]

/-- The initial observation table `({ε}, {ε})` of Algorithm 1 (`alg:main`, line 1,
`main.tex:710`). -/
def initTable : FinTable A :=
  ⟨{[]}, {[]}⟩

omit [Semiring S] in
@[simp]
theorem initTable_rows : (initTable (A := A)).rows = {[]} := by rfl

omit [Semiring S] in
@[simp]
theorem initTable_cols : (initTable (A := A)).cols = {[]} := by rfl

/-- One step of Algorithm 1 (`alg:main`, `main.tex:707-728`), either resolving a closedness defect
(lines 3–4) or processing an equivalence-query counterexample (lines 12–13). -/
inductive AlgStep [DecidableEq A] (L : List A → S) (cs : ClosednessStrategy L) :
    FinTable A → FinTable A → Prop
  | close (T : FinTable A) (w : List A) (hw : w ∈ T.rows) (a : A)
      (hdef : cs.eval T w hw a = none) :
      AlgStep L cs T ⟨insert (w ++ [a]) T.rows, T.cols⟩
  | counterexample (T : FinTable A) (hcl : IsTableClosed L T.rows T.cols) (w : List A)
      (hce : (hypothesis L cs T).language w ≠ L w) :
      AlgStep L cs T ⟨T.rows, T.cols ∪ suffixes w⟩

/-- A terminal table of Algorithm 1 (`alg:main`, line 15, `main.tex:724`): `ε ∈ S`, `ε ∈ E`, the
table is closed, and the resulting hypothesis accepts `L`. -/
structure AlgTerminal (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) : Prop where
  /-- Empty word is a row label. -/
  nil_mem_rows : [] ∈ T.rows
  /-- Empty word is a column label. -/
  nil_mem_cols : [] ∈ T.cols
  /-- Table is closed. -/
  closed : IsTableClosed L T.rows T.cols
  /-- Hypothesis WFA accepts the target language `L`. -/
  correct : (hypothesis L cs T).language = L

/-- An infinite execution of Algorithm 1 starting from `initTable` (`main.tex:803`). -/
def IsInfiniteRun [DecidableEq A] (L : List A → S) (cs : ClosednessStrategy L)
    (run : ℕ → FinTable A) : Prop :=
  run 0 = initTable ∧ ∀ n : ℕ, AlgStep L cs (run n) (run (n + 1))

theorem isInfiniteRun_iff [DecidableEq A] (L : List A → S) (cs : ClosednessStrategy L)
    (run : ℕ → FinTable A) :
    IsInfiniteRun L cs run ↔ run 0 = initTable ∧ ∀ n : ℕ, AlgStep L cs (run n) (run (n + 1)) := by
  rfl

/-- Termination of Algorithm 1 from `initTable`, expressed as accessibility under the reversed
step relation (equivalently, every execution sequence terminates in finitely many steps). -/
def AlgTerminates [DecidableEq A] (L : List A → S) (cs : ClosednessStrategy L) : Prop :=
  Acc (fun T' T ↦ AlgStep L cs T T') initTable

theorem algTerminates_iff [DecidableEq A] (L : List A → S) (cs : ClosednessStrategy L) :
    AlgTerminates L cs ↔ Acc (fun T' T ↦ AlgStep L cs T T') initTable := by rfl

/-- A progress measure for a language `L` (`def:progress-measure`, `main.tex:756-764`). -/
structure ProgressMeasure (L : List A → S) where
  /-- Table size function `size : Table_fin → ℕ`. -/
  size : FinTable A → ℕ
  /-- Condition (a): uniform upper bound `∃ n, ∀ T, size T ≤ n`. -/
  bounded : ∃ n : ℕ, ∀ T : FinTable A, size T ≤ n
  /-- Condition (b): distinguishing two linear combinations of rows on an extended column set
  strictly increases `size`. -/
  strict_mono : ∀ (R E₁ E₂ : Finset (List A)) (s₁ s₂ : ↥(R : Set (List A)) →₀ S),
    E₁ ⊆ E₂ →
    rowLin L R E₁ s₁ = rowLin L R E₁ s₂ →
    rowLin L R E₂ s₁ ≠ rowLin L R E₂ s₂ →
    size ⟨R, E₁⟩ < size ⟨R, E₂⟩

end Tables

/-- Ascending chain condition on a semimodule `M` over `S` (`def:ascending`, `main.tex:787-793`):
every ascending chain `S₀ ≤ S₁ ≤ S₂ ≤ ⋯` of subsemimodules stabilizes. -/
def SatisfiesACC (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M] : Prop :=
  ∀ c : ℕ →o Submodule S M, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → c m = c n

theorem satisfiesACC_iff (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M] :
    SatisfiesACC S M ↔ ∀ c : ℕ →o Submodule S M, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → c m = c n := by rfl

theorem satisfiesACC_iff_isNoetherian (S M : Type*) [Semiring S] [AddCommMonoid M] [Module S M] :
    SatisfiesACC S M ↔ IsNoetherian S M := by
  rw [← monotone_stabilizes_iff_noetherian]
  constructor
  · intro h c
    obtain ⟨n, hn⟩ := h c
    exact ⟨n, fun m hm ↦ (hn m hm).symm⟩
  · intro h c
    obtain ⟨n, hn⟩ := h c
    exact ⟨n, fun m hm ↦ (hn m hm).symm⟩

/-! ### Section 4 & Section 6: Computability, Solvability, and Effective Factorization -/

section Computability

/-- `x` solves the finite left-linear system given by row vectors `rows : List (List S)` and
target vector `b : List S`, i.e., `∑ j, x[j] * rows[j][i] = b[i]` for every `i < b.length`
(matching `row♯(α) = srow(t)` over any semiring `S`). -/
def IsLinearSol {S : Type*} [Semiring S]
    (rows : List (List S)) (b : List S) (x : List S) : Prop :=
  x.length = rows.length ∧
  ∀ (i : ℕ) (hi : i < b.length),
    (List.zipWith (fun c r ↦ c * r.getD i 0) x rows).sum = b[i]

theorem isLinearSol_iff {S : Type*} [Semiring S]
    (rows : List (List S)) (b : List S) (x : List S) :
    IsLinearSol rows b x ↔
      x.length = rows.length ∧
      ∀ (i : ℕ) (hi : i < b.length),
        (List.zipWith (fun c r ↦ c * r.getD i 0) x rows).sum = b[i] := by rfl

/-- `x` solves the finite right-linear system `A x = b`, where `mat` is the list of rows of `A`,
i.e., `∑ j, mat[i][j] * x[j] = b[i]` for every `i < b.length`. -/
def IsRightLinearSol {S : Type*} [Semiring S]
    (mat : List (List S)) (b : List S) (x : List S) : Prop :=
  mat.length = b.length ∧
  ∀ (i : ℕ) (hi : i < b.length),
    (List.zipWith (fun a c ↦ a * c) (mat.getD i []) x).sum = b[i]

theorem isRightLinearSol_iff {S : Type*} [Semiring S]
    (mat : List (List S)) (b : List S) (x : List S) :
    IsRightLinearSol mat b x ↔
      mat.length = b.length ∧
      ∀ (i : ℕ) (hi : i < b.length),
        (List.zipWith (fun a c ↦ a * c) (mat.getD i []) x).sum = b[i] := by rfl

/-- A semiring `S` (with `Primcodable` encoding) is *solvable* (`def:solvability`,
`main.tex:690-692`) if there is a computable solver deciding and returning solutions to every
finite rectangular linear system over `S`. -/
def IsSolvable (S : Type*) [Semiring S] [Primcodable S] : Prop :=
  ∃ solve : List (List S) × List S → Option (List S),
    Computable solve ∧
    ∀ (rows : List (List S)) (b : List S),
      (∀ r ∈ rows, r.length = b.length) →
      match solve (rows, b) with
      | none => ¬ ∃ x : List S, IsLinearSol rows b x
      | some x => IsLinearSol rows b x

theorem isSolvable_iff (S : Type*) [Semiring S] [Primcodable S] :
    IsSolvable S ↔
      ∃ solve : List (List S) × List S → Option (List S),
        Computable solve ∧
        ∀ (rows : List (List S)) (b : List S),
          (∀ r ∈ rows, r.length = b.length) →
          match solve (rows, b) with
          | none => ¬ ∃ x : List S, IsLinearSol rows b x
          | some x => IsLinearSol rows b x := by rfl

/-- Computability of the semiring operations `+` and `*` on `S`. -/
structure ComputableSemiringOps (S : Type*) [Semiring S] [Primcodable S] : Prop where
  /-- Addition on `S` is computable. -/
  add_computable : Computable₂ ((· + ·) : S → S → S)
  /-- Multiplication on `S` is computable. -/
  mul_computable : Computable₂ ((· * ·) : S → S → S)

/-- Computability of all ring operations `+`, `-`, `*` on `R` (`prop:pidsolvable`, `thm:pids`). -/
structure ComputableRingOps (R : Type*) [Ring R] [Primcodable R] : Prop extends
    ComputableSemiringOps R where
  /-- Negation on `R` is computable. -/
  neg_computable : Computable (Neg.neg : R → R)

/-- Effective factorisation of every nonzero element of `P` into irreducible elements
(`prop:pidsolvable`, `main.tex:1116-1128`). -/
structure EffectiveFactorization (P : Type*) [CommRing P] [Primcodable P] : Prop where
  /-- There exists a computable function returning an irreducible factorisation of every nonzero
  element up to associates. -/
  exists_factor : ∃ factor : P → List P,
    Computable factor ∧
    ∀ x : P, x ≠ 0 →
      (∀ p ∈ factor x, Irreducible p) ∧ Associated (factor x).prod x

/-- A finite-state WFA over alphabet `Fin k` encoded using `List`s so it is `Primcodable` for
uniform closedness strategies (`prop:strategy`, `main.tex:696-705`). -/
@[ext]
structure EncodedWFA (S : Type*) where
  /-- Alphabet size `k` (letters are naturals `< k`). -/
  alphaSize : ℕ
  /-- Number of states `n` (states are naturals `< n`). -/
  numStates : ℕ
  /-- Initial weights `init[q]` for `q < numStates`. -/
  init : List S
  /-- Output weights `out[q]` for `q < numStates`. -/
  out : List S
  /-- Transition weights `delta[q][a][q']`. -/
  delta : List (List (List S))

/-- Equivalence between `EncodedWFA S` and its 5-tuple of fields. -/
def EncodedWFA.equivTuple (S : Type*) :
    EncodedWFA S ≃ ℕ × ℕ × List S × List S × List (List (List S)) where
  toFun w := (w.alphaSize, w.numStates, w.init, w.out, w.delta)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl

/-- `Primcodable` encoding of `EncodedWFA S` via its 5-tuple of fields. -/
instance instPrimcodableEncodedWFA {S : Type*} [Primcodable S] : Primcodable (EncodedWFA S) :=
  Primcodable.ofEquiv _ (EncodedWFA.equivTuple S)

private theorem EncodedWFA.primrec_equivTuple {S : Type*} [Primcodable S] :
    Primrec (EncodedWFA.equivTuple S) :=
  Primrec.of_equiv

private theorem EncodedWFA.primrec_equivTuple_symm {S : Type*} [Primcodable S] :
    Primrec (EncodedWFA.equivTuple S).symm :=
  Primrec.of_equiv_symm

theorem EncodedWFA.computable_alphaSize {S : Type*} [Primcodable S] :
    Computable (EncodedWFA.alphaSize (S := S)) :=
  (Primrec.fst.comp EncodedWFA.primrec_equivTuple).to_comp

theorem EncodedWFA.computable_numStates {S : Type*} [Primcodable S] :
    Computable (EncodedWFA.numStates (S := S)) :=
  ((Primrec.fst.comp Primrec.snd).comp EncodedWFA.primrec_equivTuple).to_comp

theorem EncodedWFA.computable_init {S : Type*} [Primcodable S] :
    Computable (EncodedWFA.init (S := S)) :=
  ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp EncodedWFA.primrec_equivTuple).to_comp

theorem EncodedWFA.computable_out {S : Type*} [Primcodable S] :
    Computable (EncodedWFA.out (S := S)) :=
  ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    EncodedWFA.primrec_equivTuple).to_comp

theorem EncodedWFA.computable_delta {S : Type*} [Primcodable S] :
    Computable (EncodedWFA.delta (S := S)) :=
  ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    EncodedWFA.primrec_equivTuple).to_comp

theorem EncodedWFA.computable_mk {α S : Type*} [Primcodable α] [Primcodable S]
    {fA fN : α → ℕ} {fI fO : α → List S} {fD : α → List (List (List S))}
    (hA : Computable fA) (hN : Computable fN) (hI : Computable fI)
    (hO : Computable fO) (hD : Computable fD) :
    Computable fun x ↦ EncodedWFA.mk (fA x) (fN x) (fI x) (fO x) (fD x) :=
  EncodedWFA.primrec_equivTuple_symm.to_comp.comp
    (hA.pair (hN.pair (hI.pair (hO.pair hD))))

/-- Decode an `EncodedWFA S` into a genuine `WFA S (Fin e.alphaSize) (Fin e.numStates)`. -/
def EncodedWFA.toWFA {S : Type*} [Semiring S] (e : EncodedWFA S) :
    WFA S (Fin e.alphaSize) (Fin e.numStates) where
  delta q a q' := ((e.delta.getD q.1 []).getD a.1 []).getD q'.1 0
  init q := e.init.getD q.1 0
  out q := e.out.getD q.1 0

@[simp]
theorem EncodedWFA.toWFA_delta {S : Type*} [Semiring S] (e : EncodedWFA S)
    (q : Fin e.numStates) (a : Fin e.alphaSize) (q' : Fin e.numStates) :
    e.toWFA.delta q a q' = ((e.delta.getD q.1 []).getD a.1 []).getD q'.1 0 := by rfl

@[simp]
theorem EncodedWFA.toWFA_init {S : Type*} [Semiring S] (e : EncodedWFA S)
    (q : Fin e.numStates) :
    e.toWFA.init q = e.init.getD q.1 0 := by rfl

@[simp]
theorem EncodedWFA.toWFA_out {S : Type*} [Semiring S] (e : EncodedWFA S)
    (q : Fin e.numStates) :
    e.toWFA.out q = e.out.getD q.1 0 := by rfl

/-- Language of an `EncodedWFA S` on arbitrary `List ℕ` words, evaluating via `toWFA` on valid
words (all letters `< e.alphaSize`) and returning `0` on out-of-range words. -/
noncomputable def EncodedWFA.languageNat {S : Type*} [Semiring S] (e : EncodedWFA S) :
    List ℕ → S :=
  fun w ↦
    if h : ∀ a ∈ w, a < e.alphaSize then
      e.toWFA.language (w.pmap (fun a ha ↦ ⟨a, ha⟩) h)
    else
      0

theorem EncodedWFA.languageNat_of_valid {S : Type*} [Semiring S] (e : EncodedWFA S)
    (w : List ℕ) (h : ∀ a ∈ w, a < e.alphaSize) :
    e.languageNat w = e.toWFA.language (w.pmap (fun a ha ↦ ⟨a, ha⟩) h) := by
  rw [EncodedWFA.languageNat, dite_eq_left]

theorem EncodedWFA.languageNat_of_invalid {S : Type*} [Semiring S] (e : EncodedWFA S)
    (w : List ℕ) (h : ¬ ∀ a ∈ w, a < e.alphaSize) :
    e.languageNat w = 0 := by
  rw [EncodedWFA.languageNat, dite_eq_right]
  intro h'; exact absurd h' h

/-- A uniform computable closedness strategy for all WFA-accepted languages over `S`
(`def:closedness-strategy`, `prop:strategy`, `main.tex:666-705`): given an encoded WFA `e`,
lists of row words `S_list` and column words `E_list` (over `Fin e.alphaSize`), and a successor
word `t`, it computably decides whether the successor row of `t` is a linear combination of the
rows in `S_list` and returns the witness coefficients when it is. -/
def HasUniformClosednessStrategy (S : Type*) [Semiring S] [Primcodable S] : Prop :=
  ∃ cs : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ → Option (List S),
    Computable cs ∧
    ∀ (e : EncodedWFA S) (rowsW colsW : List (List ℕ)) (w : List ℕ) (a : ℕ),
      (∀ u ∈ rowsW, ∀ c ∈ u, c < e.alphaSize) →
      (∀ v ∈ colsW, ∀ c ∈ v, c < e.alphaSize) →
      w ∈ rowsW →
      a < e.alphaSize →
      let rowVecs := rowsW.map fun u ↦ colsW.map fun v ↦ e.languageNat (u ++ v)
      let srowVec := colsW.map fun v ↦ e.languageNat (w ++ [a] ++ v)
      match cs (e, rowsW, colsW, w ++ [a]) with
      | none => ¬ ∃ x : List S, IsLinearSol rowVecs srowVec x
      | some x => IsLinearSol rowVecs srowVec x

theorem hasUniformClosednessStrategy_iff (S : Type*) [Semiring S] [Primcodable S] :
    HasUniformClosednessStrategy S ↔
      ∃ cs : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ → Option (List S),
        Computable cs ∧
        ∀ (e : EncodedWFA S) (rowsW colsW : List (List ℕ)) (w : List ℕ) (a : ℕ),
          (∀ u ∈ rowsW, ∀ c ∈ u, c < e.alphaSize) →
          (∀ v ∈ colsW, ∀ c ∈ v, c < e.alphaSize) →
          w ∈ rowsW →
          a < e.alphaSize →
          let rowVecs := rowsW.map fun u ↦ colsW.map fun v ↦ e.languageNat (u ++ v)
          let srowVec := colsW.map fun v ↦ e.languageNat (w ++ [a] ++ v)
          match cs (e, rowsW, colsW, w ++ [a]) with
          | none => ¬ ∃ x : List S, IsLinearSol rowVecs srowVec x
          | some x => IsLinearSol rowVecs srowVec x := by rfl

end Computability

end Papers.arxiv_1911_04404
