module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Kezhi Wang,
   Mohammad Shikh-Bahaei, "Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge
   Computing Networks", arXiv:1902.03158 (v2), https://arxiv.org/abs/1902.03158. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# System Model and Sum Power Minimization Formulation for UAV-Enabled MEC Networks

This module formalizes the system model, physical channel and power consumption models,
joint resource allocation problem formulation, subproblem helper quantities, and benchmark
network instantiation from Zhaohui Yang, Cunhua Pan, Kezhi Wang, and Mohammad Shikh-Bahaei,
*"Energy Efficient Resource Allocation in UAV-Enabled Mobile Edge Computing Networks"*
(`arXiv:1902.03158v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1902_03158.MECNetwork` and `MECNetwork.IsWellFormed`: UAV-enabled mobile edge
  computing network with `N` UEs and `M` UAVs and its standing physical positivity/bound
  conditions.
- `Papers.arxiv_1902_03158.UserAssociation`, `ComputingAllocation`, `PowerAllocation`, and
  `UAVPlacement`: Decision variable structures (with real vector-space instances on
  `UserAssociation` and `ComputingAllocation` for convex relaxations and subproblems).
- `Papers.arxiv_1902_03158.MECNetwork.sumPowerObj` and `IsProblem22Feasible`: Objective
  function and joint feasibility predicate for Problem (24) (sum power minimization; the legacy
  identifier suffix `Problem22` corresponds to compiled Problem (24)).
- `Papers.arxiv_1902_03158.MECNetwork.barFUavMax`, `channelFactorG`, `locationFactorL`,
  `optimalTransmitPower`, `fUeLocalMin`, `fUeLocalMax`, and `fUavAllocMin`: Closed-form helper
  functions for the subproblem decompositions.
- `Papers.arxiv_1902_03158.benchmarkNetwork`, `benchmarkNetwork_isWellFormed`, and
  `exists_isProblem22Feasible`: Concrete benchmark network instantiation and non-degenerate
  joint feasibility witness with positive horizontal UE-UAV separation.

## Source correspondence

- Section II, Eqs. (1)–(2): `UserAssociation.IsBinary`, `UserAssociation.IsExclusive`,
  `UserAssociation.isBinary_isExclusive_dichotomy`.
- Section II, Eqs. (3)–(7): `MECNetwork`, `taskExecTime`, `taskTransTime`,
  `MECNetwork.uavTaskLatency_eq_add_times`, `MECNetwork.localTaskLatency_eq_taskExecTime`.
- Section II, Eqs. (8)–(11): `MECNetwork.localExecPower`, `MECNetwork.uePower`.
- Section II, Eqs. (12)–(14): `uavTotalCapacity`, `MECNetwork.uavCompPower`.
- Section II, Eqs. (15)–(19): `MECNetwork.horizDist`, `MECNetwork.antennaGain`,
  `MECNetwork.channelGain`, `MECNetwork.offloadRate`, `MECNetwork.offloadRate_eq_of_inMainLobe`.
- Section II, Eqs. (20)–(23):
  `MECNetwork.combinedLatency`, `MECNetwork.combinedLatency_eq_localTaskLatency`,
  `MECNetwork.combinedLatency_eq_uavTaskLatency`.
- Section II, Problem (24): `MECNetwork.sumPowerObj`, `MECNetwork.sumPowerObj_eq`,
  `MECNetwork.sumPowerObj_nonneg`, `MECNetwork.IsProblem22Feasible`.
- Section III, Eqs. (33), (38), and (40):
  `MECNetwork.barFUavMax`, `MECNetwork.optimalTransmitPower`, `MECNetwork.fUavAllocMin`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1902_03158

/-! ### Network Structure and Well-Formedness -/

/-- A UAV-enabled mobile edge computing (MEC) network with `N` user equipments (UEs) and `M`
unmanned aerial vehicles (UAVs). -/
@[ext]
structure MECNetwork (N M : ℕ) where
  /-- Required number of CPU cycles $F_i$ for the computation task of UE $i$. -/
  F : Fin N → ℝ
  /-- Offloaded data size $D_i$ (in bits) for the computation task of UE $i$. -/
  D : Fin N → ℝ
  /-- Common task latency requirement $T$. -/
  T : ℝ
  /-- Maximal local computing capacity $f_{i,\max}^{\mathrm{ue}}$ of UE $i$. -/
  fUeMax : Fin N → ℝ
  /-- Local CPU power consumption coefficient $\kappa_i$ of UE $i$. -/
  κ : Fin N → ℝ
  /-- Local CPU power consumption exponent $\nu_i$ of UE $i$. -/
  ν : Fin N → ℝ
  /-- Maximal power budget $P_{i,\max}^{\mathrm{ue}}$ of UE $i$. -/
  pUeMax : Fin N → ℝ
  /-- UAV computing power coefficient $s_j$ of UAV $j$. -/
  s : Fin M → ℝ
  /-- UAV computing power exponent $w_j$ of UAV $j$. -/
  w : Fin M → ℝ
  /-- Maximal computing capacity $f_{j,\max}^{\mathrm{uav}}$ of UAV $j$. -/
  fUavMax : Fin M → ℝ
  /-- Horizontal $x$-coordinate $x_i$ of UE $i$. -/
  x : Fin N → ℝ
  /-- Horizontal $y$-coordinate $y_i$ of UE $i$. -/
  y : Fin N → ℝ
  /-- Directional antenna gain constant $G_0$. -/
  G0 : ℝ
  /-- Channel power gain $g_0$ at the reference distance of $1\text{ m}$. -/
  g0 : ℝ
  /-- Receiver noise power $\sigma^2$. -/
  σSq : ℝ
  /-- System bandwidth $B$. -/
  B : ℝ
  /-- Maximal allowed number of associated UEs $U_j$ for UAV $j$. -/
  U : Fin M → ℝ
  /-- Positive weighting factor $W_1$ for UE power consumption. -/
  W1 : ℝ
  /-- Positive weighting factor $W_2$ for UAV power consumption. -/
  W2 : ℝ
  /-- Propulsion power $Q_j$ required to keep UAV $j$ aloft when serving at least one UE. -/
  Q : Fin M → ℝ
  /-- Maximal battery power budget $P_{j,\max}^{\mathrm{uav}}$ of UAV $j$. -/
  pUavMax : Fin M → ℝ
  /-- Minimum allowed altitude $H_j^{\min}$ of UAV $j$. -/
  hMin : Fin M → ℝ
  /-- Maximum allowed altitude $H_j^{\max}$ of UAV $j$. -/
  hMax : Fin M → ℝ
  /-- Minimum allowed directional antenna half-beamwidth $\theta_j^{\min}$ of UAV $j$. -/
  θMin : Fin M → ℝ
  /-- Maximum allowed directional antenna half-beamwidth $\theta_j^{\max}$ of UAV $j$. -/
  θMax : Fin M → ℝ

/-- Standing physical positivity and range conditions on a UAV-enabled MEC network. -/
structure MECNetwork.IsWellFormed {N M : ℕ} (net : MECNetwork N M) : Prop where
  /-- Task CPU cycles $F_i$ are strictly positive. -/
  F_pos : ∀ i, 0 < net.F i
  /-- Task data sizes $D_i$ are strictly positive. -/
  D_pos : ∀ i, 0 < net.D i
  /-- Latency requirement $T$ is strictly positive. -/
  T_pos : 0 < net.T
  /-- Maximal UE local computing capacities $f_{i,\max}^{\mathrm{ue}}$ are strictly positive. -/
  fUeMax_pos : ∀ i, 0 < net.fUeMax i
  /-- Local CPU power coefficients $\kappa_i$ are strictly positive. -/
  κ_pos : ∀ i, 0 < net.κ i
  /-- Local CPU power exponents satisfy $\nu_i \ge 1$. -/
  ν_ge_one : ∀ i, 1 ≤ net.ν i
  /-- Maximal UE power budgets $P_{i,\max}^{\mathrm{ue}}$ are strictly positive. -/
  pUeMax_pos : ∀ i, 0 < net.pUeMax i
  /-- UAV computing power coefficients $s_j$ are strictly positive. -/
  s_pos : ∀ j, 0 < net.s j
  /-- UAV computing power exponents satisfy $w_j > 1$. -/
  w_gt_one : ∀ j, 1 < net.w j
  /-- Maximal UAV computing capacities $f_{j,\max}^{\mathrm{uav}}$ are strictly positive. -/
  fUavMax_pos : ∀ j, 0 < net.fUavMax j
  /-- Directional antenna gain constant $G_0$ is strictly positive. -/
  G0_pos : 0 < net.G0
  /-- Reference channel power gain $g_0$ is strictly positive. -/
  g0_pos : 0 < net.g0
  /-- Noise power $\sigma^2$ is strictly positive. -/
  σSq_pos : 0 < net.σSq
  /-- System bandwidth $B$ is strictly positive. -/
  B_pos : 0 < net.B
  /-- Maximal associated user quotas $U_j$ are non-negative. -/
  U_nonneg : ∀ j, 0 ≤ net.U j
  /-- UE power weight $W_1$ is strictly positive. -/
  W1_pos : 0 < net.W1
  /-- UAV power weight $W_2$ is strictly positive. -/
  W2_pos : 0 < net.W2
  /-- UAV propulsion powers $Q_j$ are non-negative. -/
  Q_nonneg : ∀ j, 0 ≤ net.Q j
  /-- Each UAV's battery power budget strictly exceeds its propulsion power ($P_{j,\max} > Q_j$). -/
  Q_lt_pUavMax : ∀ j, net.Q j < net.pUavMax j
  /-- Minimum UAV altitudes $H_j^{\min}$ are strictly positive. -/
  hMin_pos : ∀ j, 0 < net.hMin j
  /-- Minimum UAV altitude does not exceed maximum UAV altitude ($H_j^{\min} \le H_j^{\max}$). -/
  hMin_le_hMax : ∀ j, net.hMin j ≤ net.hMax j
  /-- Minimum antenna half-beamwidths $\theta_j^{\min}$ are strictly positive. -/
  θMin_pos : ∀ j, 0 < net.θMin j
  /-- Minimum half-beamwidth does not exceed maximum half-beamwidth. -/
  θMin_le_θMax : ∀ j, net.θMin j ≤ net.θMax j
  /-- Maximum half-beamwidth lies strictly below $\pi / 2$ so that $2\theta_j \in (0, \pi)$. -/
  θMax_lt_pi_div_two : ∀ j, net.θMax j < Real.pi / 2

/-! ### Decision Variable Structures and Vector-Space Instances -/

/-- Offloading and user association decision variables $\pmb A = \{a_{ij}\}_{i \in \mathcal{N},
j \in \mathcal{M}'}$, split into local execution indicators `a0 i` ($a_{i0}$) and UAV offloading
indicators `a i j` ($a_{ij}$ for $j \in \mathcal{M}$). -/
@[ext]
structure UserAssociation (N M : ℕ) where
  /-- Local execution indicator $a_{i0}$ for UE $i$. -/
  a0 : Fin N → ℝ
  /-- Offloading indicator $a_{ij}$ from UE $i$ to UAV $j$. -/
  a : Fin N → Fin M → ℝ

/-- Componentwise zero user association. -/
instance instZeroUserAssociation {N M : ℕ} : Zero (UserAssociation N M) where
  zero := ⟨0, 0⟩

/-- Componentwise addition on user associations. -/
instance instAddUserAssociation {N M : ℕ} : Add (UserAssociation N M) where
  add A B := ⟨A.a0 + B.a0, A.a + B.a⟩

/-- Componentwise negation on user associations. -/
instance instNegUserAssociation {N M : ℕ} : Neg (UserAssociation N M) where
  neg A := ⟨-A.a0, -A.a⟩

/-- Componentwise subtraction on user associations. -/
instance instSubUserAssociation {N M : ℕ} : Sub (UserAssociation N M) where
  sub A B := ⟨A.a0 - B.a0, A.a - B.a⟩

/-- Componentwise scalar multiplication on user associations. -/
instance instSMulUserAssociation (R : Type*) [SMul R ℝ] {N M : ℕ} :
    SMul R (UserAssociation N M) where
  smul c A := ⟨c • A.a0, c • A.a⟩

@[simp] theorem UserAssociation.zero_a0 {N M : ℕ} (i : Fin N) :
    (0 : UserAssociation N M).a0 i = 0 := rfl
@[simp] theorem UserAssociation.zero_a {N M : ℕ} (i : Fin N) (j : Fin M) :
    (0 : UserAssociation N M).a i j = 0 := rfl
@[simp] theorem UserAssociation.add_a0 {N M : ℕ} (A B : UserAssociation N M) (i : Fin N) :
    (A + B).a0 i = A.a0 i + B.a0 i := rfl
@[simp] theorem UserAssociation.add_a {N M : ℕ} (A B : UserAssociation N M) (i : Fin N)
    (j : Fin M) : (A + B).a i j = A.a i j + B.a i j := rfl
@[simp] theorem UserAssociation.neg_a0 {N M : ℕ} (A : UserAssociation N M) (i : Fin N) :
    (-A).a0 i = -A.a0 i := rfl
@[simp] theorem UserAssociation.neg_a {N M : ℕ} (A : UserAssociation N M) (i : Fin N)
    (j : Fin M) : (-A).a i j = -A.a i j := rfl
@[simp] theorem UserAssociation.sub_a0 {N M : ℕ} (A B : UserAssociation N M) (i : Fin N) :
    (A - B).a0 i = A.a0 i - B.a0 i := rfl
@[simp] theorem UserAssociation.sub_a {N M : ℕ} (A B : UserAssociation N M) (i : Fin N)
    (j : Fin M) : (A - B).a i j = A.a i j - B.a i j := rfl
@[simp] theorem UserAssociation.smul_a0 {R : Type*} [SMul R ℝ] {N M : ℕ} (c : R)
    (A : UserAssociation N M) (i : Fin N) : (c • A).a0 i = c • A.a0 i := rfl
@[simp] theorem UserAssociation.smul_a {R : Type*} [SMul R ℝ] {N M : ℕ} (c : R)
    (A : UserAssociation N M) (i : Fin N) (j : Fin M) : (c • A).a i j = c • A.a i j := rfl

/-- Additive commutative group structure on `UserAssociation N M`. -/
instance instAddCommGroupUserAssociation {N M : ℕ} : AddCommGroup (UserAssociation N M) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n A := n • A
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> (simp; ring)
  zsmul z A := z • A
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> (simp; ring)
  zsmul_neg' _ _ := by ext <;> (simp; ring)
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Real vector-space structure on `UserAssociation N M`. -/
instance instModuleRealUserAssociation {N M : ℕ} : Module ℝ (UserAssociation N M) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Extended association map on $\mathcal{M}' = \{0\} \cup \mathcal{M}$, mapping `none` to local
execution $a_{i0}$ and `some j` to UAV $j$ association $a_{ij}$. -/
def UserAssociation.aExt {N M : ℕ} (A : UserAssociation N M) (i : Fin N) : Option (Fin M) → ℝ
  | none => A.a0 i
  | some j => A.a i j

@[simp] theorem UserAssociation.aExt_none {N M : ℕ} (A : UserAssociation N M) (i : Fin N) :
    A.aExt i none = A.a0 i := rfl

@[simp] theorem UserAssociation.aExt_some {N M : ℕ} (A : UserAssociation N M) (i : Fin N)
    (j : Fin M) : A.aExt i (some j) = A.a i j := rfl

/-- Binary offloading constraint $a_{ij} \in \{0, 1\}$ for all $i \in \mathcal{N}$ and
$j \in \mathcal{M}'$. -/
def UserAssociation.IsBinary {N M : ℕ} (A : UserAssociation N M) : Prop :=
  (∀ i, A.a0 i = 0 ∨ A.a0 i = 1) ∧ (∀ i j, A.a i j = 0 ∨ A.a i j = 1)
theorem UserAssociation.isBinary_def {N M : ℕ} (A : UserAssociation N M) :
    A.IsBinary = ((∀ i, A.a0 i = 0 ∨ A.a0 i = 1) ∧ (∀ i j, A.a i j = 0 ∨ A.a i j = 1)) := rfl
theorem UserAssociation.isBinary_iff {N M : ℕ} (A : UserAssociation N M) :
    A.IsBinary ↔ (∀ i, A.a0 i = 0 ∨ A.a0 i = 1) ∧ (∀ i j, A.a i j = 0 ∨ A.a i j = 1) := Iff.rfl

/-- Exclusive execution constraint $\sum_{j=0}^M a_{ij} = 1$ for every UE $i \in \mathcal{N}$. -/
def UserAssociation.IsExclusive {N M : ℕ} (A : UserAssociation N M) : Prop :=
  ∀ i, A.a0 i + ∑ j : Fin M, A.a i j = 1
theorem UserAssociation.isExclusive_def {N M : ℕ} (A : UserAssociation N M) :
    A.IsExclusive = (∀ i, A.a0 i + ∑ j : Fin M, A.a i j = 1) := rfl
theorem UserAssociation.isExclusive_iff {N M : ℕ} (A : UserAssociation N M) :
    A.IsExclusive ↔ ∀ i, A.a0 i + ∑ j : Fin M, A.a i j = 1 := Iff.rfl

/-- Relaxed association constraint $0 \le a_{ij} \le 1$ for all $i \in \mathcal{N}$ and
$j \in \mathcal{M}'$. -/
def UserAssociation.IsRelaxed {N M : ℕ} (A : UserAssociation N M) : Prop :=
  (∀ i, 0 ≤ A.a0 i ∧ A.a0 i ≤ 1) ∧ (∀ i j, 0 ≤ A.a i j ∧ A.a i j ≤ 1)
theorem UserAssociation.isRelaxed_def {N M : ℕ} (A : UserAssociation N M) :
    A.IsRelaxed = ((∀ i, 0 ≤ A.a0 i ∧ A.a0 i ≤ 1) ∧ (∀ i j, 0 ≤ A.a i j ∧ A.a i j ≤ 1)) := rfl
theorem UserAssociation.isRelaxed_iff {N M : ℕ} (A : UserAssociation N M) :
    A.IsRelaxed ↔ (∀ i, 0 ≤ A.a0 i ∧ A.a0 i ≤ 1) ∧ (∀ i j, 0 ≤ A.a i j ∧ A.a i j ≤ 1) := Iff.rfl

/-- Active user set $\mathcal{N}_j = \{i \in \mathcal{N} \mid a_{ij} = 1\}$ of UEs associated with
UAV $j$. -/
noncomputable def UserAssociation.assocSet {N M : ℕ} (A : UserAssociation N M) (j : Fin M) :
    Finset (Fin N) := Finset.univ.filter (fun i ↦ A.a i j = 1)
theorem UserAssociation.assocSet_def {N M : ℕ} (A : UserAssociation N M) (j : Fin M) :
    A.assocSet j = Finset.univ.filter (fun i ↦ A.a i j = 1) := rfl
@[simp] theorem UserAssociation.mem_assocSet {N M : ℕ} (A : UserAssociation N M) (j : Fin M)
    (i : Fin N) : i ∈ A.assocSet j ↔ A.a i j = 1 := by simp [UserAssociation.assocSet]

/-- Local execution user set $\mathcal{N}_0 = \{i \in \mathcal{N} \mid a_{i0} = 1\}$ of UEs that
execute their computation tasks locally. -/
noncomputable def UserAssociation.localSet {N M : ℕ} (A : UserAssociation N M) : Finset (Fin N) :=
  Finset.univ.filter (fun i ↦ A.a0 i = 1)
theorem UserAssociation.localSet_def {N M : ℕ} (A : UserAssociation N M) :
    A.localSet = Finset.univ.filter (fun i ↦ A.a0 i = 1) := rfl
@[simp] theorem UserAssociation.mem_localSet {N M : ℕ} (A : UserAssociation N M) (i : Fin N) :
    i ∈ A.localSet ↔ A.a0 i = 1 := by simp [UserAssociation.localSet]

/-- Computation capacity allocation $\pmb F = \{f_{ij}\}_{i \in \mathcal{N}, j \in \mathcal{M}'}$,
consisting of local CPU frequencies `f0 i` ($f_{i0}$) and UAV-allocated CPU frequencies `f i j`
($f_{ij}$ for $j \in \mathcal{M}$). -/
@[ext]
structure ComputingAllocation (N M : ℕ) where
  /-- Local computing capacity $f_{i0}$ allocated at UE $i$. -/
  f0 : Fin N → ℝ
  /-- Computing capacity $f_{ij}$ of UAV $j$ allocated to UE $i$. -/
  f : Fin N → Fin M → ℝ

/-- Componentwise zero computing allocation. -/
instance instZeroComputingAllocation {N M : ℕ} : Zero (ComputingAllocation N M) where
  zero := ⟨0, 0⟩

/-- Componentwise addition on computing allocations. -/
instance instAddComputingAllocation {N M : ℕ} : Add (ComputingAllocation N M) where
  add F G := ⟨F.f0 + G.f0, F.f + G.f⟩

/-- Componentwise negation on computing allocations. -/
instance instNegComputingAllocation {N M : ℕ} : Neg (ComputingAllocation N M) where
  neg F := ⟨-F.f0, -F.f⟩

/-- Componentwise subtraction on computing allocations. -/
instance instSubComputingAllocation {N M : ℕ} : Sub (ComputingAllocation N M) where
  sub F G := ⟨F.f0 - G.f0, F.f - G.f⟩

/-- Componentwise scalar multiplication on computing allocations. -/
instance instSMulComputingAllocation (R : Type*) [SMul R ℝ] {N M : ℕ} :
    SMul R (ComputingAllocation N M) where
  smul c F := ⟨c • F.f0, c • F.f⟩

@[simp] theorem ComputingAllocation.zero_f0 {N M : ℕ} (i : Fin N) :
    (0 : ComputingAllocation N M).f0 i = 0 := rfl
@[simp] theorem ComputingAllocation.zero_f {N M : ℕ} (i : Fin N) (j : Fin M) :
    (0 : ComputingAllocation N M).f i j = 0 := rfl
@[simp] theorem ComputingAllocation.add_f0 {N M : ℕ} (F G : ComputingAllocation N M) (i : Fin N) :
    (F + G).f0 i = F.f0 i + G.f0 i := rfl
@[simp] theorem ComputingAllocation.add_f {N M : ℕ} (F G : ComputingAllocation N M) (i : Fin N)
    (j : Fin M) : (F + G).f i j = F.f i j + G.f i j := rfl
@[simp] theorem ComputingAllocation.neg_f0 {N M : ℕ} (F : ComputingAllocation N M) (i : Fin N) :
    (-F).f0 i = -F.f0 i := rfl
@[simp] theorem ComputingAllocation.neg_f {N M : ℕ} (F : ComputingAllocation N M) (i : Fin N)
    (j : Fin M) : (-F).f i j = -F.f i j := rfl
@[simp] theorem ComputingAllocation.sub_f0 {N M : ℕ} (F G : ComputingAllocation N M) (i : Fin N) :
    (F - G).f0 i = F.f0 i - G.f0 i := rfl
@[simp] theorem ComputingAllocation.sub_f {N M : ℕ} (F G : ComputingAllocation N M) (i : Fin N)
    (j : Fin M) : (F - G).f i j = F.f i j - G.f i j := rfl
@[simp] theorem ComputingAllocation.smul_f0 {R : Type*} [SMul R ℝ] {N M : ℕ} (c : R)
    (F : ComputingAllocation N M) (i : Fin N) : (c • F).f0 i = c • F.f0 i := rfl
@[simp] theorem ComputingAllocation.smul_f {R : Type*} [SMul R ℝ] {N M : ℕ} (c : R)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) : (c • F).f i j = c • F.f i j := rfl

/-- Additive commutative group structure on `ComputingAllocation N M`. -/
instance instAddCommGroupComputingAllocation {N M : ℕ} :
    AddCommGroup (ComputingAllocation N M) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul n F := n • F
  nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> (simp; ring)
  zsmul z F := z • F
  zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> (simp; ring)
  zsmul_neg' _ _ := by ext <;> (simp; ring)
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Real vector-space structure on `ComputingAllocation N M`. -/
instance instModuleRealComputingAllocation {N M : ℕ} : Module ℝ (ComputingAllocation N M) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Uplink transmission power allocation $\pmb P = \{p_{ij}\}_{i \in \mathcal{N},
j \in \mathcal{M}}$ from UE $i$ to UAV $j$. -/
abbrev PowerAllocation (N M : ℕ) := Fin N → Fin M → ℝ

/-- UAV 3D placement and directional antenna half-beamwidth decision variables
$\pmb Z = \{X_j, Y_j, H_j, \theta_j\}_{j \in \mathcal{M}}$. -/
@[ext]
structure UAVPlacement (M : ℕ) where
  /-- Horizontal $x$-coordinate $X_j$ of UAV $j$. -/
  X : Fin M → ℝ
  /-- Horizontal $y$-coordinate $Y_j$ of UAV $j$. -/
  Y : Fin M → ℝ
  /-- Altitude $H_j$ of UAV $j$. -/
  H : Fin M → ℝ
  /-- Directional antenna half-beamwidth $\theta_j$ of UAV $j$. -/
  θ : Fin M → ℝ

variable {N M : ℕ}

/-- Box constraints $H_j^{\min} \le H_j \le H_j^{\max}$ and
$\theta_j^{\min} \le \theta_j \le \theta_j^{\max}$ on UAV altitudes and antenna half-beamwidths. -/
def UAVPlacement.InBounds (net : MECNetwork N M) (Z : UAVPlacement M) : Prop :=
  (∀ j, net.hMin j ≤ Z.H j ∧ Z.H j ≤ net.hMax j) ∧
    (∀ j, net.θMin j ≤ Z.θ j ∧ Z.θ j ≤ net.θMax j)
theorem UAVPlacement.inBounds_def (net : MECNetwork N M) (Z : UAVPlacement M) :
    Z.InBounds net = ((∀ j, net.hMin j ≤ Z.H j ∧ Z.H j ≤ net.hMax j) ∧
      (∀ j, net.θMin j ≤ Z.θ j ∧ Z.θ j ≤ net.θMax j)) := rfl
theorem UAVPlacement.inBounds_iff (net : MECNetwork N M) (Z : UAVPlacement M) :
    Z.InBounds net ↔ (∀ j, net.hMin j ≤ Z.H j ∧ Z.H j ≤ net.hMax j) ∧
      (∀ j, net.θMin j ≤ Z.θ j ∧ Z.θ j ≤ net.θMax j) := Iff.rfl

/-! ### System Model Functions -/

/-- Task computation execution time $T_{ij}^{\mathrm{C}} = F_i / f_{ij}$. -/
noncomputable def taskExecTime (F_i f_ij : ℝ) : ℝ := F_i / f_ij
@[simp] theorem taskExecTime_def (F_i f_ij : ℝ) : taskExecTime F_i f_ij = F_i / f_ij := rfl

/-- Task offloading transmission time $T_{ij}^{\mathrm{Tr}} = D_i / r_{ij}$. -/
noncomputable def taskTransTime (D_i r_ij : ℝ) : ℝ := D_i / r_ij
@[simp] theorem taskTransTime_def (D_i r_ij : ℝ) : taskTransTime D_i r_ij = D_i / r_ij := rfl

/-- Local CPU execution power $p_i^{\mathrm{E}} = \kappa_i f_{i0}^{\nu_i}$ at UE $i$. -/
noncomputable def MECNetwork.localExecPower (net : MECNetwork N M)
    (i : Fin N) (f_i0 : ℝ) : ℝ := net.κ i * f_i0 ^ (net.ν i)
theorem MECNetwork.localExecPower_def (net : MECNetwork N M)
    (i : Fin N) (f_i0 : ℝ) : net.localExecPower i f_i0 = net.κ i * f_i0 ^ (net.ν i) := rfl

/-- Total power consumption $p_i^{\mathrm{ue}} = \sum_{j=1}^M a_{ij} p_{ij} +
a_{i0} \kappa_i f_{i0}^{\nu_i}$ at UE $i$. -/
noncomputable def MECNetwork.uePower (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (i : Fin N) : ℝ := (∑ j : Fin M, A.a i j * P i j) + A.a0 i * net.localExecPower i (F.f0 i)
theorem MECNetwork.uePower_def (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (i : Fin N) : net.uePower A F P i =
      (∑ j : Fin M, A.a i j * P i j) + A.a0 i * net.localExecPower i (F.f0 i) := rfl

/-- Total computing capacity $f_j = \sum_{i=1}^N a_{ij} f_{ij}$ provided by UAV $j$ to its
associated UEs. -/
noncomputable def uavTotalCapacity (A : UserAssociation N M)
    (F : ComputingAllocation N M) (j : Fin M) : ℝ := ∑ i : Fin N, A.a i j * F.f i j
theorem uavTotalCapacity_def (A : UserAssociation N M)
    (F : ComputingAllocation N M) (j : Fin M) :
    uavTotalCapacity A F j = ∑ i : Fin N, A.a i j * F.f i j := rfl

/-- Computing power consumption $p_j^{\mathrm{uav}} = s_j f_j^{w_j}$ of UAV $j$ at total computing
load $f_j$. -/
noncomputable def MECNetwork.uavCompPower (net : MECNetwork N M)
    (j : Fin M) (f_j : ℝ) : ℝ := net.s j * f_j ^ (net.w j)
theorem MECNetwork.uavCompPower_def (net : MECNetwork N M)
    (j : Fin M) (f_j : ℝ) : net.uavCompPower j f_j = net.s j * f_j ^ (net.w j) := rfl

/-- Squared horizontal distance $R_{ij}^2 = (X_j - x_i)^2 + (Y_j - y_i)^2$ between UE $i$ and
UAV $j$. -/
noncomputable def MECNetwork.horizDistSq (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : ℝ :=
  (Z.X j - net.x i) ^ 2 + (Z.Y j - net.y i) ^ 2
theorem MECNetwork.horizDistSq_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) :
    net.horizDistSq Z i j = (Z.X j - net.x i) ^ 2 + (Z.Y j - net.y i) ^ 2 := rfl

/-- Horizontal Euclidean distance $R_{ij} = \sqrt{(X_j - x_i)^2 + (Y_j - y_i)^2}$ between UE $i$
and UAV $j$. -/
noncomputable def MECNetwork.horizDist (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : ℝ := Real.sqrt (net.horizDistSq Z i j)
theorem MECNetwork.horizDist_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) :
    net.horizDist Z i j = Real.sqrt (net.horizDistSq Z i j) := rfl

/-- Directional antenna gain $G$ of a UAV with half-beamwidth $\theta_j$ at azimuth angle $\theta$
and elevation angle $\phi$: equal to $G_0 / \theta_j^2$ inside the main lobe
$0 \le \theta \le \theta_j$, $0 \le \phi \le \theta_j$, and $0$ outside. -/
noncomputable def MECNetwork.antennaGain (net : MECNetwork N M) (θ_j θ φ : ℝ) : ℝ :=
  if (0 ≤ θ ∧ θ ≤ θ_j) ∧ (0 ≤ φ ∧ φ ≤ θ_j) then net.G0 / θ_j ^ 2 else 0
theorem MECNetwork.antennaGain_def (net : MECNetwork N M) (θ_j θ φ : ℝ) :
    net.antennaGain θ_j θ φ =
      if (0 ≤ θ ∧ θ ≤ θ_j) ∧ (0 ≤ φ ∧ φ ≤ θ_j) then net.G0 / θ_j ^ 2 else 0 := rfl

/-- Line-of-sight uplink channel power gain $g_{ij} = g_0 / (H_j^2 + R_{ij}^2)$ between UE $i$ and
UAV $j$. -/
noncomputable def MECNetwork.channelGain (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : ℝ :=
  net.g0 / (Z.H j ^ 2 + net.horizDist Z i j ^ 2)
theorem MECNetwork.channelGain_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) :
    net.channelGain Z i j = net.g0 / (Z.H j ^ 2 + net.horizDist Z i j ^ 2) := rfl

/-- Composite signal-to-noise ratio constant $\alpha = g_0 G_0 / \sigma^2$. -/
noncomputable def MECNetwork.alphaParam (net : MECNetwork N M) : ℝ :=
  net.g0 * net.G0 / net.σSq
theorem MECNetwork.alphaParam_def (net : MECNetwork N M) :
    net.alphaParam = net.g0 * net.G0 / net.σSq := rfl

/-- Achievable uplink offloading data rate
$r_{ij} = B \log_2\left(1 + \frac{\alpha p_{ij}}{\theta_j^2 (H_j^2 + R_{ij}^2)}\right)$ from UE $i$
to UAV $j$. -/
noncomputable def MECNetwork.offloadRate (net : MECNetwork N M)
    (Z : UAVPlacement M) (P : PowerAllocation N M) (i : Fin N) (j : Fin M) : ℝ :=
  net.B * Real.logb 2
    (1 + net.alphaParam * P i j / (Z.θ j ^ 2 * (Z.H j ^ 2 + net.horizDistSq Z i j)))
theorem MECNetwork.offloadRate_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (P : PowerAllocation N M) (i : Fin N) (j : Fin M) :
    net.offloadRate Z P i j = net.B * Real.logb 2
      (1 + net.alphaParam * P i j / (Z.θ j ^ 2 * (Z.H j ^ 2 + net.horizDistSq Z i j))) := rfl

/-- Total offloading + execution latency $C_{ij} = D_i / r_{ij} + F_i / f_{ij}$ when UE $i$
offloads its task to UAV $j$. -/
noncomputable def MECNetwork.uavTaskLatency (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (i : Fin N) (j : Fin M) : ℝ := net.D i / net.offloadRate Z P i j + net.F i / F.f i j
theorem MECNetwork.uavTaskLatency_def (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (i : Fin N) (j : Fin M) :
    net.uavTaskLatency F P Z i j = net.D i / net.offloadRate Z P i j + net.F i / F.f i j := rfl

/-- Decomposition of UAV offloading latency $C_{ij}$ into transmission time $T_{ij}^{\mathrm{Tr}}$
plus UAV computation time $T_{ij}^{\mathrm{C}}$. -/
theorem MECNetwork.uavTaskLatency_eq_add_times (net : MECNetwork N M)
    (F : ComputingAllocation N M) (P : PowerAllocation N M) (Z : UAVPlacement M)
    (i : Fin N) (j : Fin M) :
    net.uavTaskLatency F P Z i j =
      taskTransTime (net.D i) (net.offloadRate Z P i j) + taskExecTime (net.F i) (F.f i j) := rfl

/-- Local execution latency $E_i = F_i / f_{i0}$ when UE $i$ executes its task locally. -/
noncomputable def MECNetwork.localTaskLatency (net : MECNetwork N M)
    (F : ComputingAllocation N M) (i : Fin N) : ℝ := net.F i / F.f0 i
theorem MECNetwork.localTaskLatency_def (net : MECNetwork N M)
    (F : ComputingAllocation N M) (i : Fin N) : net.localTaskLatency F i = net.F i / F.f0 i := rfl

/-- Local task latency $E_i$ coincides with `taskExecTime (net.F i) (F.f0 i)`. -/
theorem MECNetwork.localTaskLatency_eq_taskExecTime (net : MECNetwork N M)
    (F : ComputingAllocation N M) (i : Fin N) :
    net.localTaskLatency F i = taskExecTime (net.F i) (F.f0 i) := rfl

/-- Combined task completion latency $\sum_{j=1}^M a_{ij} C_{ij} + a_{i0} E_i$ of UE $i$. -/
noncomputable def MECNetwork.combinedLatency (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) (i : Fin N) : ℝ :=
  (∑ j : Fin M, A.a i j * net.uavTaskLatency F P Z i j) + A.a0 i * net.localTaskLatency F i
theorem MECNetwork.combinedLatency_def (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) (i : Fin N) : net.combinedLatency A F P Z i =
      (∑ j : Fin M, A.a i j * net.uavTaskLatency F P Z i j) +
        A.a0 i * net.localTaskLatency F i := rfl

/-- Scalar $\ell_0$-norm indicator $\|x\|_0$, equal to $0$ when $x = 0$ and $1$ when $x \ne 0$. -/
noncomputable def l0Norm (x : ℝ) : ℝ := if x = 0 then 0 else 1
theorem l0Norm_def (x : ℝ) : l0Norm x = if x = 0 then 0 else 1 := rfl
@[simp] theorem l0Norm_zero : l0Norm 0 = 0 := by simp [l0Norm]
theorem l0Norm_of_ne_zero {x : ℝ} (h : x ≠ 0) : l0Norm x = 1 := by simp [l0Norm, h]
theorem l0Norm_nonneg (x : ℝ) : 0 ≤ l0Norm x := by rw [l0Norm_def]; split_ifs <;> norm_num
theorem l0Norm_le_one (x : ℝ) : l0Norm x ≤ 1 := by rw [l0Norm_def]; split_ifs <;> norm_num

/-- Total UAV power consumption $s_j \left(\sum_{i=1}^N a_{ij} f_{ij}\right)^{w_j} +
Q_j \left\|\sum_{i=1}^N a_{ij}\right\|_0$ of UAV $j$, combining computing power and active
propulsion power. -/
noncomputable def MECNetwork.uavTotalPower (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (j : Fin M) : ℝ :=
  net.uavCompPower j (uavTotalCapacity A F j) + net.Q j * l0Norm (∑ i : Fin N, A.a i j)
theorem MECNetwork.uavTotalPower_def (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (j : Fin M) : net.uavTotalPower A F j =
      net.uavCompPower j (uavTotalCapacity A F j) + net.Q j * l0Norm (∑ i : Fin N, A.a i j) := rfl

/-- Weighted sum power objective function $U(\pmb A, \pmb F, \pmb P, \pmb Z)$ of the joint resource
allocation problem. -/
noncomputable def MECNetwork.sumPowerObj (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (_Z : UAVPlacement M) : ℝ :=
  net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
    net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
    net.W2 * (∑ j : Fin M, net.uavTotalPower A F j)
theorem MECNetwork.sumPowerObj_def (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) : net.sumPowerObj A F P Z =
      net.W1 * (∑ i : Fin N, ∑ j : Fin M, A.a i j * P i j) +
        net.W1 * (∑ i : Fin N, A.a0 i * net.localExecPower i (F.f0 i)) +
        net.W2 * (∑ j : Fin M, net.uavTotalPower A F j) := rfl

/-- Joint feasibility predicate for the sum power minimization problem, including binary and
exclusive association, UAV battery limits, UE latency and coverage constraints, UE power and
computing capacity limits, UAV computing capacity and user quota limits, non-negativity and active
positivity of resource allocations, and UAV altitude/beamwidth placement bounds. -/
structure MECNetwork.IsProblem22Feasible (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) : Prop where
  /-- Association indicators are binary ($a_{ij} \in \{0, 1\}$). -/
  binary : A.IsBinary
  /-- Each UE executes locally or offloads to exactly one UAV ($\sum_{j=0}^M a_{ij} = 1$). -/
  exclusive : A.IsExclusive
  /-- Each UAV's total computing and propulsion power is within its battery budget. -/
  uav_power_le : ∀ j, net.uavTotalPower A F j ≤ net.pUavMax j
  /-- Each UE's task latency meets the deadline $T$. -/
  latency_le : ∀ i, net.combinedLatency A F P Z i ≤ net.T
  /-- Every offloaded UE lies within the directional antenna coverage cone of its associated UAV. -/
  coverage_le : ∀ i j, A.a i j * net.horizDist Z i j ≤ Z.H j * Real.tan (Z.θ j)
  /-- Each UE's total power consumption is within its power budget $P_{i,\max}^{\mathrm{ue}}$. -/
  ue_power_le : ∀ i, net.uePower A F P i ≤ net.pUeMax i
  /-- Each UAV's allocated computing capacity is within $f_{j,\max}^{\mathrm{uav}}$. -/
  uav_cap_le : ∀ j, uavTotalCapacity A F j ≤ net.fUavMax j
  /-- The number of UEs associated with UAV $j$ does not exceed $U_j$. -/
  uav_users_le : ∀ j, (∑ i : Fin N, A.a i j) ≤ net.U j
  /-- Each UE's local computing frequency is within $f_{i,\max}^{\mathrm{ue}}$. -/
  ue_cap_le : ∀ i, F.f0 i ≤ net.fUeMax i
  /-- Local computing frequencies are non-negative. -/
  f0_nonneg : ∀ i, 0 ≤ F.f0 i
  /-- Active local execution allocates strictly positive local computing capacity. -/
  f0_pos_of_local : ∀ i, A.a0 i = 1 → 0 < F.f0 i
  /-- UAV-allocated computing frequencies are non-negative. -/
  f_nonneg : ∀ i j, 0 ≤ F.f i j
  /-- Active UAV offloading allocates strictly positive UAV computing capacity. -/
  f_pos_of_assoc : ∀ i j, A.a i j = 1 → 0 < F.f i j
  /-- Uplink transmission powers are non-negative. -/
  p_nonneg : ∀ i j, 0 ≤ P i j
  /-- Active UAV offloading uses strictly positive uplink transmission power. -/
  p_pos_of_assoc : ∀ i j, A.a i j = 1 → 0 < P i j
  /-- UAV altitudes and antenna half-beamwidths lie within their prescribed intervals. -/
  placement_bounds : Z.InBounds net

/-! ### Closed-Form Helper Functions for Subproblem Decomposition -/

/-- Interval projection operator $a|_b^c = \min\{\max\{a, b\}, c\}$. -/
def clampInterval (a b c : ℝ) : ℝ := min (max a b) c
@[simp] theorem clampInterval_def (a b c : ℝ) : clampInterval a b c = min (max a b) c := rfl

/-- Lower-bound projection operator $a|_b = \max\{a, b\}$. -/
def clampBelow (a b : ℝ) : ℝ := max a b
@[simp] theorem clampBelow_def (a b : ℝ) : clampBelow a b = max a b := rfl

/-- Effective maximal computing capacity
$\bar{f}_{j,\max}^{\mathrm{uav}} = \min\left\{\left(\frac{P_{j,\max}^{\mathrm{uav}} - Q_j}{s_j}
\right)^{1/w_j}, f_{j,\max}^{\mathrm{uav}}\right\}$ of UAV $j$, combining its battery and CPU
capacity limits. -/
noncomputable def MECNetwork.barFUavMax (net : MECNetwork N M) (j : Fin M) : ℝ :=
  min (((net.pUavMax j - net.Q j) / net.s j) ^ (1 / net.w j)) (net.fUavMax j)
theorem MECNetwork.barFUavMax_def (net : MECNetwork N M) (j : Fin M) :
    net.barFUavMax j =
      min (((net.pUavMax j - net.Q j) / net.s j) ^ (1 / net.w j)) (net.fUavMax j) := rfl

/-- Geometric channel factor $G_{ij} = \frac{1}{\alpha} \theta_j^2 (H_j^2 + R_{ij}^2)$ between
UE $i$ and UAV $j$. -/
noncomputable def MECNetwork.channelFactorG (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : ℝ :=
  (1 / net.alphaParam) * (Z.θ j ^ 2 * (Z.H j ^ 2 + net.horizDistSq Z i j))
theorem MECNetwork.channelFactorG_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : net.channelFactorG Z i j =
      (1 / net.alphaParam) * (Z.θ j ^ 2 * (Z.H j ^ 2 + net.horizDistSq Z i j)) := rfl

/-- Computation-dependent power scaling factor
$L_{ij} = \frac{1}{\alpha}\left(2^{\frac{D_i f_{ij}}{B(T f_{ij} - F_i)}} - 1\right)$. -/
noncomputable def MECNetwork.locationFactorL (net : MECNetwork N M)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) : ℝ :=
  (1 / net.alphaParam) * ((2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1)
theorem MECNetwork.locationFactorL_def (net : MECNetwork N M)
    (F : ComputingAllocation N M) (i : Fin N) (j : Fin M) : net.locationFactorL F i j =
      (1 / net.alphaParam) *
        ((2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1) := rfl

/-- Closed-form optimal uplink transmission power
$p_{ij}^* = L_{ij} \theta_j^2 (H_j^2 + R_{ij}^2)$ achieving equality in the offloading latency
constraint for an associated pair $(i, j)$. -/
noncomputable def MECNetwork.optimalTransmitPower (net : MECNetwork N M)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : ℝ :=
  net.locationFactorL F i j * (Z.θ j ^ 2 * (Z.H j ^ 2 + net.horizDistSq Z i j))
theorem MECNetwork.optimalTransmitPower_def (net : MECNetwork N M)
    (F : ComputingAllocation N M) (Z : UAVPlacement M) (i : Fin N) (j : Fin M) :
    net.optimalTransmitPower F Z i j =
      net.locationFactorL F i j * (Z.θ j ^ 2 * (Z.H j ^ 2 + net.horizDistSq Z i j)) := rfl

/-- Minimum local computing capacity $f_{i0,\min} = F_i / T$ required for UE $i$ to complete its
task locally within latency $T$. -/
noncomputable def MECNetwork.fUeLocalMin (net : MECNetwork N M) (i : Fin N) : ℝ :=
  net.F i / net.T
theorem MECNetwork.fUeLocalMin_def (net : MECNetwork N M) (i : Fin N) :
    net.fUeLocalMin i = net.F i / net.T := rfl

/-- Effective maximal local computing capacity
$f_{i0,\max}^{\mathrm{ue}} = \min\left\{\left(P_{i,\max}^{\mathrm{ue}} / \kappa_i\right)^{1/\nu_i},
f_{i,\max}^{\mathrm{ue}}\right\}$ of UE $i$, combining its power budget and CPU frequency limit. -/
noncomputable def MECNetwork.fUeLocalMax (net : MECNetwork N M) (i : Fin N) : ℝ :=
  min ((net.pUeMax i / net.κ i) ^ (1 / net.ν i)) (net.fUeMax i)
theorem MECNetwork.fUeLocalMax_def (net : MECNetwork N M) (i : Fin N) :
    net.fUeLocalMax i = min ((net.pUeMax i / net.κ i) ^ (1 / net.ν i)) (net.fUeMax i) := rfl

/-- Minimum UAV computing capacity allocation
$f_{ij,\min} = \frac{F_i}{T - D_i / (B \log_2(1 + P_{i,\max}^{\mathrm{ue}} / G_{ij}))}$ required
for UE $i$ when offloading to UAV $j$ under maximal UE transmit power. -/
noncomputable def MECNetwork.fUavAllocMin (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : ℝ :=
  net.F i / (net.T - net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j)))
theorem MECNetwork.fUavAllocMin_def (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : net.fUavAllocMin Z i j = net.F i /
      (net.T - net.D i / (net.B * Real.logb 2 (1 + net.pUeMax i / net.channelFactorG Z i j))) := rfl

/-! ### Properties of Binary and Exclusive User Associations -/

theorem UserAssociation.IsBinary.a0_nonneg {A : UserAssociation N M} (hbin : A.IsBinary)
    (i : Fin N) : 0 ≤ A.a0 i := by rcases hbin.1 i with h | h <;> linarith
theorem UserAssociation.IsBinary.a0_le_one {A : UserAssociation N M} (hbin : A.IsBinary)
    (i : Fin N) : A.a0 i ≤ 1 := by rcases hbin.1 i with h | h <;> linarith
theorem UserAssociation.IsBinary.a_nonneg {A : UserAssociation N M} (hbin : A.IsBinary)
    (i : Fin N) (j : Fin M) : 0 ≤ A.a i j := by rcases hbin.2 i j with h | h <;> linarith
theorem UserAssociation.IsBinary.a_le_one {A : UserAssociation N M} (hbin : A.IsBinary)
    (i : Fin N) (j : Fin M) : A.a i j ≤ 1 := by rcases hbin.2 i j with h | h <;> linarith

/-- Every binary user association satisfies the relaxed box constraints $0 \le a_{ij} \le 1$. -/
theorem UserAssociation.IsBinary.isRelaxed {A : UserAssociation N M} (hbin : A.IsBinary) :
    A.IsRelaxed :=
  ⟨fun i ↦ ⟨hbin.a0_nonneg i, hbin.a0_le_one i⟩, fun i j ↦ ⟨hbin.a_nonneg i j, hbin.a_le_one i j⟩⟩

/-- Under binary and exclusive user association, if UE $i$ executes locally ($a_{i0} = 1$), then
$a_{ij} = 0$ for every UAV $j \in \mathcal{M}$. -/
theorem UserAssociation.a_eq_zero_of_a0_eq_one {A : UserAssociation N M}
    (hbin : A.IsBinary) (hexc : A.IsExclusive) {i : Fin N} (h0 : A.a0 i = 1) (j : Fin M) :
    A.a i j = 0 := by
  have hsum : ∑ l : Fin M, A.a i l = 0 := by have hi := hexc i; linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hbin.a_nonneg i l)).mp hsum j
    (Finset.mem_univ j)

/-- Under binary and exclusive user association, if UE $i$ offloads to UAV $j$ ($a_{ij} = 1$),
then its local execution indicator is $a_{i0} = 0$. -/
theorem UserAssociation.a0_eq_zero_of_a_eq_one {A : UserAssociation N M}
    (hbin : A.IsBinary) (hexc : A.IsExclusive) {i : Fin N} {j : Fin M} (hj : A.a i j = 1) :
    A.a0 i = 0 := by
  have hi := hexc i
  have hsplit := Finset.add_sum_erase Finset.univ (fun l ↦ A.a i l) (Finset.mem_univ j)
  have herase := Finset.sum_nonneg (s := Finset.univ.erase j) (fun l _ ↦ hbin.a_nonneg i l)
  have ha0 : 0 ≤ A.a0 i := hbin.a0_nonneg i; linarith

/-- Under binary and exclusive user association, if UE $i$ offloads to UAV $j$ ($a_{ij} = 1$),
then $a_{il} = 0$ for every other UAV $l \ne j$. -/
theorem UserAssociation.a_eq_zero_of_a_eq_one_of_ne {A : UserAssociation N M}
    (hbin : A.IsBinary) (hexc : A.IsExclusive) {i : Fin N} {j l : Fin M}
    (hj : A.a i j = 1) (hjl : l ≠ j) : A.a i l = 0 := by
  have hi := hexc i
  have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ A.a i k) (Finset.mem_univ j)
  have ha0 : A.a0 i = 0 := A.a0_eq_zero_of_a_eq_one hbin hexc hj
  have herase_zero : ∑ k ∈ Finset.univ.erase j, A.a i k = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hbin.a_nonneg i k)).mp herase_zero l
    (Finset.mem_erase.mpr ⟨hjl, Finset.mem_univ l⟩)

/-- Under binary and exclusive user association, if $a_{i0} = 0$, then UE $i$ offloads to a unique
UAV $j \in \mathcal{M}$. -/
theorem UserAssociation.exists_unique_uav_of_a0_eq_zero {A : UserAssociation N M}
    (hbin : A.IsBinary) (hexc : A.IsExclusive) {i : Fin N} (h0 : A.a0 i = 0) :
    ∃! j : Fin M, A.a i j = 1 := by
  have hsum : ∑ j : Fin M, A.a i j = 1 := by have hi := hexc i; linarith
  have hex : ∃ j : Fin M, A.a i j = 1 := by
    by_contra hno; push Not at hno
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin M)), A.a i j = 0 := fun j _ ↦
      (hbin.2 i j).resolve_right (hno j)
    have hsum0 : ∑ j : Fin M, A.a i j = 0 := Finset.sum_eq_zero hzero; linarith
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hj, fun l hl ↦ ?_⟩; by_contra hlj
  have h0l : A.a i l = 0 := A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj; linarith

/-- Binary and exclusive user association dichotomy: each UE $i$ either executes its task locally
($a_{i0} = 1$ and $a_{ij} = 0$ for all $j$) or offloads its task to a unique UAV $j$ ($a_{i0} = 0$,
$\exists! j, a_{ij} = 1$, and $a_{il} = 0$ for all $l \ne j$). -/
theorem UserAssociation.isBinary_isExclusive_dichotomy {A : UserAssociation N M}
    (hbin : A.IsBinary) (hexc : A.IsExclusive) (i : Fin N) :
    (A.a0 i = 1 ∧ ∀ j, A.a i j = 0) ∨
      ((∃! j, A.a i j = 1) ∧ A.a0 i = 0 ∧ ∃ j, A.a i j = 1 ∧ ∀ l ≠ j, A.a i l = 0) := by
  rcases hbin.1 i with h0 | h1
  · right
    rcases A.exists_unique_uav_of_a0_eq_zero hbin hexc h0 with ⟨j, hj, huniq⟩
    exact ⟨⟨j, hj, huniq⟩, h0, j, hj, fun l hlj ↦ A.a_eq_zero_of_a_eq_one_of_ne hbin hexc hj hlj⟩
  · exact Or.inl ⟨h1, A.a_eq_zero_of_a0_eq_one hbin hexc h1⟩

/-- Witness form of the binary and exclusive association dichotomy for UE $i$. -/
theorem UserAssociation.local_or_unique_uav_of_isBinary_of_isExclusive
    {A : UserAssociation N M} (hbin : A.IsBinary) (hexc : A.IsExclusive) (i : Fin N) :
    (A.a0 i = 1 ∧ ∀ j, A.a i j = 0) ∨
      (A.a0 i = 0 ∧ ∃ j, A.a i j = 1 ∧ ∀ l ≠ j, A.a i l = 0) := by
  rcases A.isBinary_isExclusive_dichotomy hbin hexc i with hloc | ⟨_, h0, hrest⟩
  · exact Or.inl hloc
  · exact Or.inr ⟨h0, hrest⟩

/-- For a binary user association, weighting a sum over all UEs by $a_{ij}$ restricts the sum to
the active user set $\mathcal{N}_j = \mathrm{assocSet}(A, j)$. -/
theorem UserAssociation.sum_a_mul_eq_sum_assocSet {A : UserAssociation N M}
    (hbin : A.IsBinary) (j : Fin M) (g : Fin N → ℝ) :
    ∑ i : Fin N, A.a i j * g i = ∑ i ∈ A.assocSet j, g i := by
  rw [UserAssociation.assocSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); rcases hbin.2 i j with h | h <;> simp [h]

/-- For a binary user association, weighting a sum over all UEs by $a_{i0}$ restricts the sum to
the local execution user set $\mathcal{N}_0 = \mathrm{localSet}(A)$. -/
theorem UserAssociation.sum_a0_mul_eq_sum_localSet {A : UserAssociation N M}
    (hbin : A.IsBinary) (g : Fin N → ℝ) :
    ∑ i : Fin N, A.a0 i * g i = ∑ i ∈ A.localSet, g i := by
  rw [UserAssociation.localSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); rcases hbin.1 i with h | h <;> simp [h]

/-- For a binary user association, the total computing capacity of UAV $j$ equals the sum of
allocated capacities over its associated user set $\mathcal{N}_j$. -/
theorem uavTotalCapacity_eq_sum_assocSet {A : UserAssociation N M}
    (hbin : A.IsBinary) (F : ComputingAllocation N M) (j : Fin M) :
    uavTotalCapacity A F j = ∑ i ∈ A.assocSet j, F.f i j :=
  A.sum_a_mul_eq_sum_assocSet hbin j (fun i ↦ F.f i j)

/-! ### Latency and UE Power Reduction under Binary Exclusive Association -/

/-- When UE $i$ executes its task locally ($a_{i0} = 1$ and $a_{ij} = 0$ for all $j \in
\mathcal{M}$), the combined latency reduces to the local execution latency $E_i = F_i / f_{i0}$. -/
theorem MECNetwork.combinedLatency_eq_localTaskLatency (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) {i : Fin N} (h0 : A.a0 i = 1) (ha : ∀ j, A.a i j = 0) :
    net.combinedLatency A F P Z i = net.localTaskLatency F i := by
  rw [MECNetwork.combinedLatency_def, h0, one_mul]
  have hsum : ∑ j : Fin M, A.a i j * net.uavTaskLatency F P Z i j = 0 :=
    Finset.sum_eq_zero (fun j _ ↦ by simp [ha j])
  linarith

/-- When UE $i$ offloads its task to a unique UAV $j$ ($a_{ij} = 1$, $a_{i0} = 0$, and $a_{il} = 0$
for all $l \ne j$), the combined latency reduces to the offloading latency $C_{ij}$ of UAV $j$. -/
theorem MECNetwork.combinedLatency_eq_uavTaskLatency (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) {i : Fin N} {j : Fin M}
    (hj : A.a i j = 1) (h0 : A.a0 i = 0) (hne : ∀ l ≠ j, A.a i l = 0) :
    net.combinedLatency A F P Z i = net.uavTaskLatency F P Z i j := by
  rw [MECNetwork.combinedLatency_def, h0, zero_mul, add_zero, Finset.sum_eq_single j]
  · simp [hj]
  · intro l _ hlj; simp [hne l hlj]
  · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))

/-- When UE $i$ executes its task locally ($a_{i0} = 1$ and $a_{ij} = 0$ for all $j$), its UE power
consumption reduces to the local execution power $\kappa_i f_{i0}^{\nu_i}$. -/
theorem MECNetwork.uePower_eq_localExecPower (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M) {i : Fin N}
    (h0 : A.a0 i = 1) (ha : ∀ j, A.a i j = 0) :
    net.uePower A F P i = net.localExecPower i (F.f0 i) := by
  rw [MECNetwork.uePower_def, h0, one_mul]
  have hsum : ∑ j : Fin M, A.a i j * P i j = 0 := Finset.sum_eq_zero (fun j _ ↦ by simp [ha j])
  linarith

/-- When UE $i$ offloads its task to a unique UAV $j$ ($a_{ij} = 1$, $a_{i0} = 0$, and $a_{il} = 0$
for all $l \ne j$), its UE power consumption reduces to the transmission power $p_{ij}$. -/
theorem MECNetwork.uePower_eq_transmitPower (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M) {i : Fin N}
    {j : Fin M} (hj : A.a i j = 1) (h0 : A.a0 i = 0) (hne : ∀ l ≠ j, A.a i l = 0) :
    net.uePower A F P i = P i j := by
  rw [MECNetwork.uePower_def, h0, zero_mul, add_zero, Finset.sum_eq_single j]
  · simp [hj]
  · intro l _ hlj; simp [hne l hlj]
  · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))

/-! ### Sum Power Objective Decomposition and Non-Negativity -/

/-- Decomposition of the sum power objective into the weighted sum of per-UE power consumptions
plus the weighted sum of per-UAV total power consumptions. -/
theorem MECNetwork.sumPowerObj_eq (net : MECNetwork N M)
    (A : UserAssociation N M) (F : ComputingAllocation N M) (P : PowerAllocation N M)
    (Z : UAVPlacement M) : net.sumPowerObj A F P Z =
      net.W1 * (∑ i : Fin N, net.uePower A F P i) +
        net.W2 * (∑ j : Fin M, net.uavTotalPower A F j) := by
  simp only [MECNetwork.sumPowerObj_def, MECNetwork.uePower_def, Finset.sum_add_distrib]; ring

/-- Local execution power $\kappa_i f_{i0}^{\nu_i}$ is non-negative under well-formed network
parameters whenever $f_{i0} \ge 0$. -/
theorem MECNetwork.localExecPower_nonneg {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (i : Fin N) {f_i0 : ℝ} (hf : 0 ≤ f_i0) :
    0 ≤ net.localExecPower i f_i0 :=
  mul_nonneg (le_of_lt (hwf.κ_pos i)) (Real.rpow_nonneg hf _)

/-- UAV computing power $s_j f_j^{w_j}$ is non-negative under well-formed network parameters
whenever $f_j \ge 0$. -/
theorem MECNetwork.uavCompPower_nonneg {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (j : Fin M) {f_j : ℝ} (hf : 0 ≤ f_j) :
    0 ≤ net.uavCompPower j f_j :=
  mul_nonneg (le_of_lt (hwf.s_pos j)) (Real.rpow_nonneg hf _)

/-- Total UAV computing capacity $f_j = \sum_{i=1}^N a_{ij} f_{ij}$ is non-negative whenever
association indicators and computing allocations are non-negative. -/
theorem uavTotalCapacity_nonneg {A : UserAssociation N M} {F : ComputingAllocation N M}
    (ha : ∀ i j, 0 ≤ A.a i j) (hf : ∀ i j, 0 ≤ F.f i j) (j : Fin M) :
    0 ≤ uavTotalCapacity A F j :=
  Finset.sum_nonneg (fun i _ ↦ mul_nonneg (ha i j) (hf i j))

/-- Total UAV power consumption is non-negative under well-formed network parameters and
non-negative association and computing variables. -/
theorem MECNetwork.uavTotalPower_nonneg {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    (ha : ∀ i j, 0 ≤ A.a i j) (hf : ∀ i j, 0 ≤ F.f i j) (j : Fin M) :
    0 ≤ net.uavTotalPower A F j :=
  add_nonneg (net.uavCompPower_nonneg hwf j (uavTotalCapacity_nonneg ha hf j))
    (mul_nonneg (hwf.Q_nonneg j) (l0Norm_nonneg _))

/-- Per-UE power consumption is non-negative under well-formed network parameters and non-negative
decision variables. -/
theorem MECNetwork.uePower_nonneg {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} (ha0 : ∀ i, 0 ≤ A.a0 i) (ha : ∀ i j, 0 ≤ A.a i j)
    (hf0 : ∀ i, 0 ≤ F.f0 i) (hp : ∀ i j, 0 ≤ P i j) (i : Fin N) :
    0 ≤ net.uePower A F P i :=
  add_nonneg (Finset.sum_nonneg (fun j _ ↦ mul_nonneg (ha i j) (hp i j)))
    (mul_nonneg (ha0 i) (net.localExecPower_nonneg hwf i (hf0 i)))

/-- The sum power objective function is non-negative whenever the network parameters are
well-formed and the association, computing, and power variables are non-negative. -/
theorem MECNetwork.sumPowerObj_nonneg {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} (Z : UAVPlacement M) (ha0 : ∀ i, 0 ≤ A.a0 i)
    (ha : ∀ i j, 0 ≤ A.a i j) (hf0 : ∀ i, 0 ≤ F.f0 i) (hf : ∀ i j, 0 ≤ F.f i j)
    (hp : ∀ i j, 0 ≤ P i j) : 0 ≤ net.sumPowerObj A F P Z := by
  rw [net.sumPowerObj_eq]
  exact add_nonneg
    (mul_nonneg (le_of_lt hwf.W1_pos)
      (Finset.sum_nonneg (fun i _ ↦ net.uePower_nonneg hwf ha0 ha hf0 hp i)))
    (mul_nonneg (le_of_lt hwf.W2_pos)
      (Finset.sum_nonneg (fun j _ ↦ net.uavTotalPower_nonneg hwf ha hf j)))

/-- The sum power objective function is non-negative at any feasible point of the sum power
minimization problem under well-formed network parameters. -/
theorem MECNetwork.sumPowerObj_nonneg_of_feasible {net : MECNetwork N M}
    (hwf : net.IsWellFormed) {A : UserAssociation N M} {F : ComputingAllocation N M}
    {P : PowerAllocation N M} {Z : UAVPlacement M}
    (hfeas : net.IsProblem22Feasible A F P Z) : 0 ≤ net.sumPowerObj A F P Z :=
  net.sumPowerObj_nonneg hwf Z hfeas.binary.a0_nonneg hfeas.binary.a_nonneg
    hfeas.f0_nonneg hfeas.f_nonneg hfeas.p_nonneg

/-! ### Channel Model Identities and Positivity Properties -/

/-- Squared horizontal distance $R_{ij}^2$ is always non-negative. -/
theorem MECNetwork.horizDistSq_nonneg (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : 0 ≤ net.horizDistSq Z i j := by
  rw [MECNetwork.horizDistSq_def]; positivity

/-- Horizontal distance $R_{ij}$ is always non-negative. -/
theorem MECNetwork.horizDist_nonneg (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) : 0 ≤ net.horizDist Z i j := Real.sqrt_nonneg _

/-- The square of the horizontal distance $R_{ij}$ equals `horizDistSq`. -/
@[simp] theorem MECNetwork.horizDist_sq (net : MECNetwork N M)
    (Z : UAVPlacement M) (i : Fin N) (j : Fin M) :
    net.horizDist Z i j ^ 2 = net.horizDistSq Z i j :=
  Real.sq_sqrt (net.horizDistSq_nonneg Z i j)

/-- Inside the directional antenna main lobe ($0 \le \theta \le \theta_j$ and
$0 \le \phi \le \theta_j$), the uplink offloading data rate $r_{ij}$ equals the Shannon capacity
$B \log_2(1 + p_{ij} G g_{ij} / \sigma^2)$ formed from `antennaGain` and `channelGain`. -/
theorem MECNetwork.offloadRate_eq_of_inMainLobe (net : MECNetwork N M)
    (Z : UAVPlacement M) (P : PowerAllocation N M) (i : Fin N) (j : Fin M) {θ φ : ℝ}
    (hmain : (0 ≤ θ ∧ θ ≤ Z.θ j) ∧ (0 ≤ φ ∧ φ ≤ Z.θ j)) :
    net.offloadRate Z P i j = net.B * Real.logb 2
      (1 + P i j * net.antennaGain (Z.θ j) θ φ * net.channelGain Z i j / net.σSq) := by
  have hant : net.antennaGain (Z.θ j) θ φ = net.G0 / Z.θ j ^ 2 := by
    simp [MECNetwork.antennaGain_def, hmain]
  rw [MECNetwork.offloadRate_def, hant, MECNetwork.channelGain_def, net.horizDist_sq,
    MECNetwork.alphaParam_def]
  congr 2; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Under well-formed network parameters, the composite channel-to-noise parameter
$\alpha = g_0 G_0 / \sigma^2$ is strictly positive. -/
theorem MECNetwork.alphaParam_pos {net : MECNetwork N M} (hwf : net.IsWellFormed) :
    0 < net.alphaParam := div_pos (mul_pos hwf.g0_pos hwf.G0_pos) hwf.σSq_pos

/-- Under well-formed network parameters and in-bounds UAV placement, each UAV altitude $H_j$ is
strictly positive. -/
theorem UAVPlacement.H_pos_of_inBounds {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (j : Fin M) :
    0 < Z.H j := lt_of_lt_of_le (hwf.hMin_pos j) (hZ.1 j).1

/-- Under well-formed network parameters and in-bounds UAV placement, each UAV antenna
half-beamwidth $\theta_j$ is strictly positive. -/
theorem UAVPlacement.θ_pos_of_inBounds {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (j : Fin M) :
    0 < Z.θ j := lt_of_lt_of_le (hwf.θMin_pos j) (hZ.2 j).1

/-- Under well-formed network parameters and in-bounds UAV placement, each UAV antenna
half-beamwidth $\theta_j$ lies strictly below $\pi / 2$. -/
theorem UAVPlacement.θ_lt_pi_div_two_of_inBounds {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net) (j : Fin M) :
    Z.θ j < Real.pi / 2 := lt_of_le_of_lt (hZ.2 j).2 (hwf.θMax_lt_pi_div_two j)

/-- Under well-formed network parameters and in-bounds UAV placement, the geometric channel factor
$G_{ij}$ is strictly positive. -/
theorem MECNetwork.channelFactorG_pos {net : MECNetwork N M}
    {Z : UAVPlacement M} (hwf : net.IsWellFormed) (hZ : Z.InBounds net)
    (i : Fin N) (j : Fin M) : 0 < net.channelFactorG Z i j := by
  rw [MECNetwork.channelFactorG_def]
  have hα : 0 < net.alphaParam := net.alphaParam_pos hwf
  have hθ : 0 < Z.θ j := Z.θ_pos_of_inBounds hwf hZ j
  have hH : 0 < Z.H j := Z.H_pos_of_inBounds hwf hZ j
  have hR : 0 ≤ net.horizDistSq Z i j := net.horizDistSq_nonneg Z i j
  positivity

/-- Under well-formed network parameters, the effective maximal UAV computing capacity
$\bar{f}_{j,\max}^{\mathrm{uav}}$ is strictly positive. -/
theorem MECNetwork.barFUavMax_pos {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (j : Fin M) : 0 < net.barFUavMax j :=
  lt_min (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr (hwf.Q_lt_pUavMax j)) (hwf.s_pos j)) _)
    (hwf.fUavMax_pos j)

/-- Under well-formed network parameters, the minimum local computing capacity
$f_{i0,\min} = F_i / T$ is strictly positive. -/
theorem MECNetwork.fUeLocalMin_pos {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (i : Fin N) : 0 < net.fUeLocalMin i :=
  div_pos (hwf.F_pos i) hwf.T_pos

/-- Under well-formed network parameters, the effective maximal local computing capacity
$f_{i0,\max}^{\mathrm{ue}}$ is strictly positive. -/
theorem MECNetwork.fUeLocalMax_pos {net : MECNetwork N M}
    (hwf : net.IsWellFormed) (i : Fin N) : 0 < net.fUeLocalMax i :=
  lt_min (Real.rpow_pos_of_pos (div_pos (hwf.pUeMax_pos i) (hwf.κ_pos i)) _) (hwf.fUeMax_pos i)

/-- Factored form of `optimalTransmitPower` in terms of `channelFactorG`. -/
theorem MECNetwork.optimalTransmitPower_eq_channelFactorG_mul
    (net : MECNetwork N M) (F : ComputingAllocation N M) (Z : UAVPlacement M)
    (i : Fin N) (j : Fin M) : net.optimalTransmitPower F Z i j =
      net.channelFactorG Z i j *
        ((2 : ℝ) ^ (net.D i * F.f i j / (net.B * (net.T * F.f i j - net.F i))) - 1) := by
  simp only [MECNetwork.optimalTransmitPower_def, MECNetwork.locationFactorL_def,
    MECNetwork.channelFactorG_def]; ring

/-! ### Benchmark Network Instantiation and Non-Degenerate Joint Feasibility Witness -/

/-- Concrete benchmark MEC network instantiation from the numerical evaluation section:
$B = 1\text{ MHz}$, $H_j^{\min} = 10\text{ m}$, $H_j^{\max} = 50\text{ m}$,
$\theta_j^{\min} = \pi/6$, $\theta_j^{\max} = \pi/3$, $Q_j = 100\text{ W}$,
$P_{j,\max}^{\mathrm{uav}} = 110\text{ W}$, $P_{i,\max}^{\mathrm{ue}} = 0.05\text{ W}$,
$f_{i,\max}^{\mathrm{ue}} = 10^8\text{ cycles/s}$,
$f_{j,\max}^{\mathrm{uav}} = 10^9\text{ cycles/s}$,
$g_0 = 1.42 \times 10^{-4}$, $G_0 = 2.2846$, $\sigma^2 = 10^{-14}\text{ W}$,
$\nu_i = w_j = 3$, $\kappa_i = s_j = 10^{-28}$, $W_1 = 10$, $W_2 = 1$, $D_i = 10^5\text{ bits}$,
$F_i = 10^7\text{ cycles}$, $T = 1\text{ s}$, and $U_j = 30$. -/
noncomputable def benchmarkNetwork (N M : ℕ) (x y : Fin N → ℝ) : MECNetwork N M :=
  { F := fun _ ↦ (10 : ℝ) ^ 7, D := fun _ ↦ (10 : ℝ) ^ 5, T := 1
    fUeMax := fun _ ↦ (10 : ℝ) ^ 8, κ := fun _ ↦ (10 : ℝ) ^ (-28 : ℤ), ν := fun _ ↦ 3
    pUeMax := fun _ ↦ 5 / 100, s := fun _ ↦ (10 : ℝ) ^ (-28 : ℤ), w := fun _ ↦ 3
    fUavMax := fun _ ↦ (10 : ℝ) ^ 9, x := x, y := y
    G0 := 22846 / 10000, g0 := 142 / (10 : ℝ) ^ 6, σSq := (10 : ℝ) ^ (-14 : ℤ)
    B := (10 : ℝ) ^ 6, U := fun _ ↦ 30, W1 := 10, W2 := 1
    Q := fun _ ↦ 100, pUavMax := fun _ ↦ 110, hMin := fun _ ↦ 10, hMax := fun _ ↦ 50
    θMin := fun _ ↦ Real.pi / 6, θMax := fun _ ↦ Real.pi / 3 }

/-- The benchmark MEC network satisfies all physical well-formedness conditions for any user count
`N`, UAV count `M`, and user coordinates `x, y`. -/
theorem benchmarkNetwork_isWellFormed (N M : ℕ) (x y : Fin N → ℝ) :
    (benchmarkNetwork N M x y).IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;>
    first
    | (norm_num [benchmarkNetwork]; done)
    | (intro _; norm_num [benchmarkNetwork]; done)
    | (intro _; dsimp [benchmarkNetwork]; linarith [Real.pi_pos])

/-- Non-degenerate joint satisfiability witness on the benchmark network with $N = 2$ UEs and
$M = 2$ UAVs: UE $0$ at $(0, 0)$ executes its task locally ($a_{0,0} = 1$) while UE $1$ at
$(3, 4)$ offloads its task to UAV $0$ at $(0, 0, 10)$ ($a_{1,1} = 1$, horizontal distance $5 > 0$),
simultaneously satisfying `IsWellFormed` and all constraints of `IsProblem22Feasible`. -/
theorem exists_isProblem22Feasible :
    ∃ (net : MECNetwork 2 2) (A : UserAssociation 2 2)
      (F : ComputingAllocation 2 2) (P : PowerAllocation 2 2) (Z : UAVPlacement 2),
      net.IsWellFormed ∧ net.IsProblem22Feasible A F P Z ∧
      A.a0 0 = 1 ∧ A.a 1 0 = 1 ∧ 0 < net.horizDist Z 1 0 := by
  let net := benchmarkNetwork 2 2 (fun i ↦ if i = 0 then 0 else 3)
    (fun i ↦ if i = 0 then 0 else 4)
  let A : UserAssociation 2 2 :=
    { a0 := fun i ↦ if i = 0 then 1 else 0, a := fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 }
  let F : ComputingAllocation 2 2 :=
    { f0 := fun i ↦ if i = 0 then (10 : ℝ) ^ 7 else 0
      f := fun i j ↦ if i = 1 ∧ j = 0 then 2 * (10 : ℝ) ^ 7 else 0 }
  let P : PowerAllocation 2 2 := fun i j ↦ if i = 1 ∧ j = 0 then 5 / 100 else 0
  let Z : UAVPlacement 2 :=
    { X := fun _ ↦ 0, Y := fun _ ↦ 0, H := fun _ ↦ 10, θ := fun _ ↦ Real.pi / 4 }
  have hdist1 : net.horizDist Z 1 0 = 5 := by
    rw [MECNetwork.horizDist_def, MECNetwork.horizDistSq_def]
    dsimp [net, benchmarkNetwork, Z]
    have h25 : ((0 - 3 : ℝ) ^ 2 + (0 - 4) ^ 2) = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  refine ⟨net, A, F, P, Z, benchmarkNetwork_isWellFormed 2 2 _ _, ?_, rfl, rfl, by linarith⟩
  refine
    { binary := ⟨fun i ↦ by by_cases h : i = 0 <;> simp [A, h],
        fun i j ↦ by by_cases h : i = 1 ∧ j = 0 <;> simp [A, h]⟩
      exclusive := Fin.forall_fin_two.mpr ⟨by simp [A], by simp [A]⟩
      uav_power_le := ?_, latency_le := ?_, coverage_le := ?_
      ue_power_le := ?_, uav_cap_le := ?_, uav_users_le := ?_, ue_cap_le := ?_
      f0_nonneg := fun i ↦ by by_cases h : i = 0 <;> simp [F, h]
      f0_pos_of_local := fun i h ↦ by by_cases hi : i = 0 <;> simp [A, F, hi] at h ⊢
      f_nonneg := fun i j ↦ by by_cases h : i = 1 ∧ j = 0 <;> simp [F, h]
      f_pos_of_assoc := fun i j h ↦ by by_cases hij : i = 1 ∧ j = 0 <;> simp [A, F, hij] at h ⊢
      p_nonneg := fun i j ↦ by by_cases h : i = 1 ∧ j = 0 <;> simp [P, h]; norm_num
      p_pos_of_assoc := fun i j h ↦ by by_cases hij : i = 1 ∧ j = 0 <;> simp [A, P, hij] at h ⊢
      placement_bounds := ⟨fun _ ↦ by simp only [net, benchmarkNetwork, Z]; norm_num,
        fun _ ↦ by simp only [net, benchmarkNetwork, Z]; constructor <;> linarith [Real.pi_pos]⟩ }
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [MECNetwork.uavTotalPower_def, MECNetwork.uavCompPower_def,
          uavTotalCapacity_def, Fin.sum_univ_two, l0Norm_def, net, benchmarkNetwork, A, F]
        norm_num
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [MECNetwork.combinedLatency_def, MECNetwork.localTaskLatency_def,
        Fin.sum_univ_two, net, benchmarkNetwork, A, F]; norm_num
    · have hlat1 : net.combinedLatency A F P Z 1 = net.uavTaskLatency F P Z 1 0 := by
        simp only [MECNetwork.combinedLatency_def, Fin.sum_univ_two, A]; norm_num
      rw [hlat1, MECNetwork.uavTaskLatency_def]
      have hsq1 : net.horizDistSq Z 1 0 = 25 := by
        simp only [MECNetwork.horizDistSq_def, net, benchmarkNetwork, Z]; norm_num
      have hrate : (10 : ℝ) ^ 6 ≤ net.offloadRate Z P 1 0 := by
        have hP10 : P 1 0 = 5 / 100 := rfl
        rw [MECNetwork.offloadRate_def, hP10, hsq1]
        simp only [MECNetwork.alphaParam_def, net, benchmarkNetwork, Z]
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
        have hden_pos : 0 < (Real.pi / 4) ^ 2 * (10 ^ 2 + (25 : ℝ)) := by positivity
        have hden_le : (Real.pi / 4) ^ 2 * (10 ^ 2 + (25 : ℝ)) ≤ 125 := by nlinarith
        have hsnr : 1 ≤ 142 / 10 ^ 6 * (22846 / 10000) / 10 ^ (-14 : ℤ) * (5 / 100) /
            ((Real.pi / 4) ^ 2 * (10 ^ 2 + 25)) := by
          rw [one_le_div hden_pos]; linarith
        have hlog : 1 ≤ Real.logb 2 (1 + 142 / 10 ^ 6 * (22846 / 10000) / 10 ^ (-14 : ℤ) *
            (5 / 100) / ((Real.pi / 4) ^ 2 * (10 ^ 2 + 25))) := by
          rw [Real.logb, one_le_div (Real.log_pos (by norm_num))]
          exact Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hdiv : net.D 1 / net.offloadRate Z P 1 0 ≤ 1 / 10 := by
        change (10 : ℝ) ^ 5 / net.offloadRate Z P 1 0 ≤ 1 / 10
        exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrate).trans (by norm_num)
      have hf10 : net.F 1 / F.f 1 0 = 1 / 2 := by
        change (10 : ℝ) ^ 7 / (2 * (10 : ℝ) ^ 7) = 1 / 2; norm_num
      have hT : net.T = 1 := rfl
      linarith
  · intro i j
    have htan : Z.H j * Real.tan (Z.θ j) = 10 := by simp [Z, Real.tan_pi_div_four]
    rw [htan]
    by_cases hij : i = 1 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      have ha10 : A.a 1 0 = 1 := rfl
      rw [ha10, one_mul, hdist1]; norm_num
    · have ha0 : A.a i j = 0 := by simp [A, hij]
      rw [ha0, zero_mul]; norm_num
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [MECNetwork.uePower_def, MECNetwork.localExecPower_def,
          Fin.sum_univ_two, net, benchmarkNetwork, A, F, P]; norm_num
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [uavTotalCapacity_def, Fin.sum_univ_two, net, benchmarkNetwork, A, F]; norm_num
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [Fin.sum_univ_two, net, benchmarkNetwork, A]; norm_num
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [net, benchmarkNetwork, F]; norm_num

export MECNetwork
  (uavTaskLatency_eq_add_times localTaskLatency_eq_taskExecTime
   combinedLatency_eq_localTaskLatency combinedLatency_eq_uavTaskLatency
   uePower_eq_localExecPower uePower_eq_transmitPower sumPowerObj_eq
   localExecPower_nonneg uavCompPower_nonneg uavTotalPower_nonneg uePower_nonneg
   sumPowerObj_nonneg sumPowerObj_nonneg_of_feasible horizDistSq_nonneg horizDist_nonneg
   horizDist_sq offloadRate_eq_of_inMainLobe alphaParam_pos channelFactorG_pos barFUavMax_pos
   fUeLocalMin_pos fUeLocalMax_pos optimalTransmitPower_eq_channelFactorG_mul)

end Papers.arxiv_1902_03158
