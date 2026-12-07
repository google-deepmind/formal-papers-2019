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

public import Papers.arxiv_1911_06379.Coercivity
public import PaperLib.Optimization.FirstOrder.AlternatingMinimization.AlternateConvexSearch

/-!
# JPMAP Algorithms 1–3, Assumptions 1–2, and Lemma 4 (Monotonicity)

Formalization of Section 2.2 (`body.tex` lines 137–251) and Lemma 4 (`newdemo.tex` lines 105–117)
of Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`).

## Main declarations

* `Papers.arxiv_1911_06379.jpmapEnergy1Prod`, `Papers.arxiv_1911_06379.jpmapEnergy2Prod`:
  product-space objectives $J_1, J_2 : \mathbb{R}^n \times \mathbb{R}^k \to \mathbb{R}$ together
  with continuity, sublevel-set compactness, and `Optimization.HasUniqueXMinOn` /
  `Optimization.HasUniqueZMinOn` bridges.
* `Papers.arxiv_1911_06379.ExactApproximation`: Assumption 1,
  $J_1(x, z) = J_2(x, z)$ for all $x, z$, implying biconvexity of $J_1$.
* `Papers.arxiv_1911_06379.jpmapExactStep`, `Papers.arxiv_1911_06379.jpmapExactSeq`,
  `Papers.arxiv_1911_06379.jpmapExactSeqInit`: Algorithm 1.
* `Papers.arxiv_1911_06379.argminTwo`, `Papers.arxiv_1911_06379.argminThree`,
  `Papers.arxiv_1911_06379.jpmapApproxZUpdate`, `Papers.arxiv_1911_06379.jpmapApproxStep`,
  `Papers.arxiv_1911_06379.jpmapApproxSeq`: Algorithm 2.
* `Papers.arxiv_1911_06379.jpmapFastZUpdate`, `Papers.arxiv_1911_06379.jpmapFastStep`,
  `Papers.arxiv_1911_06379.jpmapFastSeq`: Algorithm 3.
* `Papers.arxiv_1911_06379.Assumption2A`, `Papers.arxiv_1911_06379.Assumption2B`:
  Assumptions 2(A) and 2(B).
* `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapExactSeq`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapExactSeqInit`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapApproxSeq_of_descent`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapApproxSeq`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapFastSeq_of_descent`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapFastSeq`: Lemma 4.

## Source correspondence

* Assumption 1 (`exact-approximation`, `body.tex:143-147`) ↔
  `Papers.arxiv_1911_06379.ExactApproximation`,
  `Papers.arxiv_1911_06379.ExactApproximation.jpmapEnergy1Prod_eq`,
  `Papers.arxiv_1911_06379.ExactApproximation.isBiconvexOn_univ`,
  `Papers.arxiv_1911_06379.ExactApproximation.hasUniqueZMinOn_univ_jpmapEnergy1Prod`.
* Algorithm 1 (`alg:JPMAPexact`, `body.tex:151-165`) ↔
  `Papers.arxiv_1911_06379.jpmapExactStep`, `Papers.arxiv_1911_06379.jpmapExactSeq`,
  `Papers.arxiv_1911_06379.jpmapExactSeqInit`,
  `Papers.arxiv_1911_06379.ExactApproximation.isACSSeqOn_jpmapExactSeq`.
* Algorithm 2 (`alg:JPMAP2`, `body.tex:189-206`) ↔
  `Papers.arxiv_1911_06379.argminThree`, `Papers.arxiv_1911_06379.jpmapApproxZUpdate`,
  `Papers.arxiv_1911_06379.jpmapApproxStep`, `Papers.arxiv_1911_06379.jpmapApproxSeq`,
  `Papers.arxiv_1911_06379.Assumption2A.isACSSeqOn_jpmapApproxSeq`.
* Algorithm 3 (`alg:JPMAP3`, `body.tex:219-241`) ↔
  `Papers.arxiv_1911_06379.argminTwo`, `Papers.arxiv_1911_06379.jpmapFastZUpdate`,
  `Papers.arxiv_1911_06379.jpmapFastStep`, `Papers.arxiv_1911_06379.jpmapFastSeq`,
  `Papers.arxiv_1911_06379.Assumption2A.isEventuallyACSSeqOn_jpmapFastSeq`.
* Assumption 2 (`z-convexity1`, `body.tex:247-251`) ↔
  `Papers.arxiv_1911_06379.Assumption2A`, `Papers.arxiv_1911_06379.Assumption2B`.
* Appendix A, Lemma 4 (`monotonicity`, `newdemo.tex:105-117`) ↔
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapExactSeq`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapExactSeqInit`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapApproxSeq_of_descent`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapApproxSeq`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapFastSeq_of_descent`,
  `Papers.arxiv_1911_06379.antitone_jpmapEnergy1_jpmapFastSeq`.

## Formalization Notes

* Algorithm 1 (`alg:JPMAPexact`, `body.tex:155, 159-160`) swaps the equation references (8)
  (`eq:xmin`) and (14) (`eq:zmin`) in the inline comments on lines 159–160, and requires only
  the initial vector `x₀` (captured directly by `Papers.arxiv_1911_06379.jpmapExactSeqInit` and
  proved equivalent after step 0 to arbitrary `z₀` in
  `Papers.arxiv_1911_06379.jpmapExactSeq_succ_eq_init`).
  See `README.md#formalization-notes`.
-/

public section

open Filter Set PaperLib.Optimization
open scoped Topology

namespace Papers.arxiv_1911_06379

/-! ### Bundled Product-Space Objectives `jpmapEnergy1Prod` and `jpmapEnergy2Prod` -/

section ProductObjectives

variable {n m k : ℕ}

/-- The exact joint posterior objective $J_1$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)` (Equations (5)–(6), `eq:JPMAP`). -/
@[expose] noncomputable def jpmapEnergy1Prod (M : LinearDegradationModel n m)
    (dec : GaussianDecoder n k)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  jpmapEnergy1 M dec p.1 p.2

theorem jpmapEnergy1Prod_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1Prod M dec p = jpmapEnergy1 M dec p.1 p.2 := rfl

@[simp, grind =]
theorem jpmapEnergy1Prod_apply (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1Prod M dec (x, z) = jpmapEnergy1 M dec x z := rfl

/-- The approximate joint posterior objective $J_2$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)` (Equation (13), `eq:JPMAPapprox`). -/
@[expose] noncomputable def jpmapEnergy2Prod (M : LinearDegradationModel n m)
    (enc : GaussianEncoder n k)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) : ℝ :=
  jpmapEnergy2 M enc p.1 p.2

theorem jpmapEnergy2Prod_def (M : LinearDegradationModel n m) (enc : GaussianEncoder n k)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy2Prod M enc p = jpmapEnergy2 M enc p.1 p.2 := rfl

@[simp, grind =]
theorem jpmapEnergy2Prod_apply (M : LinearDegradationModel n m) (enc : GaussianEncoder n k)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy2Prod M enc (x, z) = jpmapEnergy2 M enc x z := rfl

/-- Continuity of `jpmapEnergy1Prod M dec` on $\mathbb{R}^n \times \mathbb{R}^k$. -/
theorem continuous_jpmapEnergy1Prod (M : LinearDegradationModel n m) (dec : GaussianDecoder n k) :
    Continuous (jpmapEnergy1Prod M dec) :=
  continuous_jpmapEnergy1 M dec

/-- Continuity of `jpmapEnergy2Prod M enc` on $\mathbb{R}^n \times \mathbb{R}^k$. -/
theorem continuous_jpmapEnergy2Prod (M : LinearDegradationModel n m) (enc : GaussianEncoder n k) :
    Continuous (jpmapEnergy2Prod M enc) :=
  continuous_jpmapEnergy2 M enc

/-- Compactness of every sublevel set $\{p \mid J_1(p) \le C\}$ of `jpmapEnergy1Prod M dec` under
the sharp latent growth condition $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$
(`coercivity`, `newdemo.tex:86-100`). -/
theorem isCompact_sublevel_jpmapEnergy1Prod (M : LinearDegradationModel n m)
    (dec : GaussianDecoder n k)
    (hcoerc : Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop)
    (C : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) |
      jpmapEnergy1Prod M dec p ≤ C} :=
  isCompact_sublevel_jpmapEnergy1 M dec hcoerc C

/-- For every $z \in \mathbb{R}^k$, $\min_{x \in \mathbb{R}^n} J_1(x, z)$ has a unique global
minimizer, given by `xMin M dec z` (Equation (8), `eq:xmin`). -/
theorem hasUniqueXMinOn_univ_jpmapEnergy1Prod (M : LinearDegradationModel n m)
    (dec : GaussianDecoder n k) (z : EuclideanSpace ℝ (Fin k)) :
    HasUniqueXMinOn (jpmapEnergy1Prod M dec) Set.univ z := by
  rw [hasUniqueXMinOn_iff]
  refine ⟨xMin M dec z, ⟨Set.mem_univ _, fun x' _ ↦ jpmapEnergy1_xMin_le M dec x' z⟩, ?_⟩
  rintro x ⟨_, hx⟩
  exact (isMinOn_univ_jpmapEnergy1_fst_iff M dec x z).mp fun x' _ ↦ hx x' (Set.mem_univ x')

/-- For every $x \in \mathbb{R}^n$, $\min_{z \in \mathbb{R}^k} J_2(x, z)$ has a unique global
minimizer, given by `zMin enc x` (Equation (14), `eq:zmin`). -/
theorem hasUniqueZMinOn_univ_jpmapEnergy2Prod (M : LinearDegradationModel n m)
    (enc : GaussianEncoder n k) (x : EuclideanSpace ℝ (Fin n)) :
    HasUniqueZMinOn (jpmapEnergy2Prod M enc) Set.univ x := by
  rw [hasUniqueZMinOn_iff]
  refine ⟨zMin enc x, ⟨Set.mem_univ _, fun z' _ ↦ jpmapEnergy2_zMin_le M enc x z'⟩, ?_⟩
  rintro z ⟨_, hz⟩
  exact (isMinOn_univ_jpmapEnergy2_snd_iff M enc x z).mp fun z' _ ↦ hz z' (Set.mem_univ z')

end ProductObjectives

/-! ### Assumption 1 and Biconvexity of $J_1$ -/

section ExactApproximation

variable {n m k : ℕ}

/-- **Assumption 1** (`exact-approximation`, `body.tex` lines 143–145): the variational
autoencoder approximation is exact, i.e., $J_1(x, z) = J_2(x, z)$ for all $x, z$. -/
@[expose] def ExactApproximation (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) : Prop :=
  ∀ x z, jpmapEnergy1 M dec x z = jpmapEnergy2 M enc x z

theorem exactApproximation_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) :
    ExactApproximation M dec enc = (∀ x z, jpmapEnergy1 M dec x z = jpmapEnergy2 M enc x z) :=
  rfl

@[simp, grind =]
theorem exactApproximation_iff (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) :
    ExactApproximation M dec enc ↔ ∀ x z, jpmapEnergy1 M dec x z = jpmapEnergy2 M enc x z := by rfl

/-- Under Assumption 1 (`ExactApproximation`), `jpmapEnergy1Prod M dec = jpmapEnergy2Prod M enc`. -/
theorem ExactApproximation.jpmapEnergy1Prod_eq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) :
    jpmapEnergy1Prod M dec = jpmapEnergy2Prod M enc :=
  funext fun p ↦ hExact p.1 p.2

/-- Under Assumption 1 (`ExactApproximation`), $J_1$ is biconvex on
$\mathbb{R}^n \times \mathbb{R}^k$ (`body.tex` line 147). -/
theorem ExactApproximation.isBiconvexOn_univ {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) :
    IsBiconvexOn (jpmapEnergy1Prod M dec) Set.univ Set.univ := by
  rw [isBiconvexOn_iff]
  refine ⟨fun z _ ↦ convexOn_jpmapEnergy1_fst M dec z, fun x _ ↦ ?_⟩
  simp_rw [jpmapEnergy1Prod_apply, hExact x]
  exact convexOn_jpmapEnergy2_snd M enc x

/-- Under Assumption 1 (`ExactApproximation`), $z$ minimizes $z' \mapsto J_1(x, z')$ over
$\mathbb{R}^k$ if and only if $z = z_{\min}(x) = \mu_\phi(x)$ (`newdemo.tex` line 148). -/
theorem ExactApproximation.isMinOn_univ_jpmapEnergy1_snd_iff {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (fun z' ↦ jpmapEnergy1 M dec x z') Set.univ z ↔ z = zMin enc x := by
  simp_rw [hExact x]
  exact isMinOn_univ_jpmapEnergy2_snd_iff M enc x z

/-- Under Assumption 1 (`ExactApproximation`), $\min_{z \in \mathbb{R}^k} J_1(x, z)$ has a unique
global solution for every $x \in \mathbb{R}^n$ (`newdemo.tex` line 148). -/
theorem ExactApproximation.hasUniqueZMinOn_univ_jpmapEnergy1Prod {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) (x : EuclideanSpace ℝ (Fin n)) :
    HasUniqueZMinOn (jpmapEnergy1Prod M dec) Set.univ x := by
  rw [hExact.jpmapEnergy1Prod_eq]
  exact hasUniqueZMinOn_univ_jpmapEnergy2Prod M enc x

end ExactApproximation

/-! ### Algorithm 1: Joint Posterior Maximization — Exact Case -/

section Algorithm1

variable {n m k : ℕ}

/-- Single iteration step of **Algorithm 1** (`alg:JPMAPexact`, `body.tex` lines 151–165):
$z_{t+1} = \mathrm{argmin}_z J_2(x_t, z) = z_{\min}(x_t)$ (Step 2) and
$x_{t+1} = \mathrm{argmin}_x J_1(x, z_{t+1}) = x_{\min}(z_{t+1})$ (Step 3). -/
noncomputable def jpmapExactStep (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  let z' := zMin enc p.1
  (xMin M dec z', z')

theorem jpmapExactStep_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapExactStep M dec enc p = (xMin M dec (zMin enc p.1), zMin enc p.1) := by
  unfold jpmapExactStep
  exact Eq.refl (xMin M dec (zMin enc p.1), zMin enc p.1)

@[simp]
theorem jpmapExactStep_fst (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    (jpmapExactStep M dec enc p).1 = xMin M dec (zMin enc p.1) := by
  rw [jpmapExactStep_def M dec enc p]

@[simp]
theorem jpmapExactStep_snd (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    (jpmapExactStep M dec enc p).2 = zMin enc p.1 := by
  rw [jpmapExactStep_def M dec enc p]

/-- Iterate sequence $(x_t, z_t)_{t \in \mathbb{N}}$ of **Algorithm 1**
(`alg:JPMAPexact`, `body.tex` lines 151–165) starting from $(x_0, z_0)$. -/
noncomputable def jpmapExactSeq (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k))
    (t : ℕ) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  (jpmapExactStep M dec enc)^[t] (x₀, z₀)

theorem jpmapExactSeq_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k))
    (t : ℕ) :
    jpmapExactSeq M dec enc x₀ z₀ t = (jpmapExactStep M dec enc)^[t] (x₀, z₀) := by
  unfold jpmapExactSeq
  exact Eq.refl ((jpmapExactStep M dec enc)^[t] (x₀, z₀))

@[simp]
theorem jpmapExactSeq_zero (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    jpmapExactSeq M dec enc x₀ z₀ 0 = (x₀, z₀) := by
  rw [jpmapExactSeq_def M dec enc x₀ z₀, Function.iterate_zero_apply]

@[simp]
theorem jpmapExactSeq_succ (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k))
    (t : ℕ) :
    jpmapExactSeq M dec enc x₀ z₀ (t + 1) =
      jpmapExactStep M dec enc (jpmapExactSeq M dec enc x₀ z₀ t) := by
  rw [jpmapExactSeq_def M dec enc x₀ z₀, jpmapExactSeq_def M dec enc x₀ z₀,
    Function.iterate_succ_apply']

/-- Canonical $x_0$-only initialization of **Algorithm 1** (`alg:JPMAPexact`, `body.tex`
line 155), initializing $(x_0, z_{\min}(x_0))$ so every step depends solely on `x₀`. -/
noncomputable def jpmapExactSeqInit (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  jpmapExactSeq M dec enc x₀ (zMin enc x₀) t

theorem jpmapExactSeqInit_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    jpmapExactSeqInit M dec enc x₀ t = jpmapExactSeq M dec enc x₀ (zMin enc x₀) t := by
  unfold jpmapExactSeqInit
  exact Eq.refl (jpmapExactSeq M dec enc x₀ (zMin enc x₀) t)

/-- From iteration `t + 1 ≥ 1` onward, `jpmapExactSeq M dec enc x₀ z₀` depends only on `x₀` and
agrees identically with `jpmapExactSeqInit M dec enc x₀ (t + 1)`. -/
theorem jpmapExactSeq_succ_eq_init (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k))
    (t : ℕ) :
    jpmapExactSeq M dec enc x₀ z₀ (t + 1) = jpmapExactSeqInit M dec enc x₀ (t + 1) := by
  rw [jpmapExactSeqInit_def M dec enc x₀]
  induction t with
  | zero =>
    rw [jpmapExactSeq_succ M dec enc, jpmapExactSeq_succ M dec enc,
      jpmapExactSeq_zero, jpmapExactSeq_zero, jpmapExactStep_def, jpmapExactStep_def]
  | succ t ih =>
    rw [jpmapExactSeq_succ M dec enc, ih, ← jpmapExactSeq_succ M dec enc]

/-- Under Assumption 1 (`ExactApproximation`), Algorithm 1 generates an exact `z`-then-`x`
Alternate Convex Search sequence for $J_1$ on $\mathbb{R}^n \times \mathbb{R}^k$
(`newdemo.tex` lines 110, 147). -/
theorem ExactApproximation.isACSSeqOn_jpmapExactSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    IsACSSeqOn (jpmapEnergy1Prod M dec) Set.univ Set.univ (jpmapExactSeq M dec enc x₀ z₀) := by
  rw [isACSSeqOn_iff]
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun t ↦ ?_⟩
  rw [isACSStepZXOn_iff, jpmapExactSeq_succ]
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun z _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [jpmapExactStep_snd, jpmapEnergy1Prod_apply,
      hExact (jpmapExactSeq M dec enc x₀ z₀ t).1]
    exact jpmapEnergy2_zMin_le M enc (jpmapExactSeq M dec enc x₀ z₀ t).1 z
  · simp only [jpmapExactStep_fst, jpmapExactStep_snd, jpmapEnergy1Prod_apply]
    exact jpmapEnergy1_xMin_le M dec x (zMin enc (jpmapExactSeq M dec enc x₀ z₀ t).1)

/-- Under Assumption 1 (`ExactApproximation`), the $x_0$-only sequence `jpmapExactSeqInit` is an
exact `z`-then-`x` Alternate Convex Search sequence for $J_1$ on $\mathbb{R}^n \times \mathbb{R}^k$.
-/
theorem ExactApproximation.isACSSeqOn_jpmapExactSeqInit {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsACSSeqOn (jpmapEnergy1Prod M dec) Set.univ Set.univ (jpmapExactSeqInit M dec enc x₀) := by
  rw [show jpmapExactSeqInit M dec enc x₀ = jpmapExactSeq M dec enc x₀ (zMin enc x₀) from
    funext (jpmapExactSeqInit_def M dec enc x₀)]
  exact hExact.isACSSeqOn_jpmapExactSeq x₀ (zMin enc x₀)

end Algorithm1

/-! ### Candidate Selectors `argminTwo` & `argminThree` and Algorithm 2 -/

section CandidateSelectors

variable {α : Type*}

/-- Select the candidate among `a, b : α` attaining the smaller value of `f : α → ℝ`
(Step 4 of Algorithm 3, `alg:JPMAP3`, `body.tex` line 230). -/
noncomputable def argminTwo (f : α → ℝ) (a b : α) : α :=
  by classical exact if f a ≤ f b then a else b

theorem argminTwo_def (f : α → ℝ) (a b : α) :
    argminTwo f a b = (by classical exact if f a ≤ f b then a else b) := by
  unfold argminTwo; rfl

/-- `argminTwo f a b` is equal to either `a` or `b`. -/
theorem argminTwo_mem (f : α → ℝ) (a b : α) :
    argminTwo f a b = a ∨ argminTwo f a b = b := by
  classical
  rw [argminTwo_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The objective value at `argminTwo f a b` is at most `f a`. -/
theorem le_of_argminTwo_fst (f : α → ℝ) (a b : α) :
    f (argminTwo f a b) ≤ f a := by
  classical
  rw [argminTwo_def]
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

/-- The objective value at `argminTwo f a b` is at most `f b`. -/
theorem le_of_argminTwo_snd (f : α → ℝ) (a b : α) :
    f (argminTwo f a b) ≤ f b := by
  classical
  rw [argminTwo_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Select the candidate among `a, b, c : α` attaining the minimum value of `f : α → ℝ`
(Step 5 of Algorithm 2, `alg:JPMAP2`, `body.tex` line 200). -/
noncomputable def argminThree (f : α → ℝ) (a b c : α) : α :=
  argminTwo f a (argminTwo f b c)

theorem argminThree_def (f : α → ℝ) (a b c : α) :
    argminThree f a b c = argminTwo f a (argminTwo f b c) := by
  unfold argminThree; rfl

/-- `argminThree f a b c` is equal to one of `a`, `b`, or `c`. -/
theorem argminThree_mem (f : α → ℝ) (a b c : α) :
    argminThree f a b c = a ∨ argminThree f a b c = b ∨ argminThree f a b c = c := by
  rw [argminThree_def]
  rcases argminTwo_mem f a (argminTwo f b c) with h | h
  · exact Or.inl h
  · rcases argminTwo_mem f b c with hbc | hbc
    · exact Or.inr (Or.inl (h.trans hbc))
    · exact Or.inr (Or.inr (h.trans hbc))

/-- The objective value at `argminThree f a b c` is at most `f a`. -/
theorem le_of_argminThree_fst (f : α → ℝ) (a b c : α) :
    f (argminThree f a b c) ≤ f a := by
  rw [argminThree_def]
  exact le_of_argminTwo_fst f a (argminTwo f b c)

/-- The objective value at `argminThree f a b c` is at most `f b`. -/
theorem le_of_argminThree_snd (f : α → ℝ) (a b c : α) :
    f (argminThree f a b c) ≤ f b := by
  rw [argminThree_def]
  exact (le_of_argminTwo_snd f a (argminTwo f b c)).trans (le_of_argminTwo_fst f b c)

/-- The objective value at `argminThree f a b c` is at most `f c`. -/
theorem le_of_argminThree_thd (f : α → ℝ) (a b c : α) :
    f (argminThree f a b c) ≤ f c := by
  rw [argminThree_def]
  exact (le_of_argminTwo_snd f a (argminTwo f b c)).trans (le_of_argminTwo_snd f b c)

end CandidateSelectors

section Algorithm2

variable {n m k : ℕ}

/-- Latent variable update $z_{t+1} \in \{z^0, z^1, z^2\}$ in Steps 2–5 of **Algorithm 2**
(`alg:JPMAP2`, `body.tex` lines 197–200). -/
noncomputable def jpmapApproxZUpdate (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  let z0 := gd p.1 p.2
  let z1 := zMin enc p.1
  let z2 := gd p.1 z1
  argminThree (jpmapEnergy1 M dec p.1) z0 z1 z2

theorem jpmapApproxZUpdate_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapApproxZUpdate M dec enc gd p =
      argminThree (jpmapEnergy1 M dec p.1)
        (gd p.1 p.2) (zMin enc p.1) (gd p.1 (zMin enc p.1)) := by
  unfold jpmapApproxZUpdate
  exact Eq.refl (argminThree (jpmapEnergy1 M dec p.1)
    (gd p.1 p.2) (zMin enc p.1) (gd p.1 (zMin enc p.1)))

/-- Single iteration step of **Algorithm 2** (`alg:JPMAP2`, `body.tex` lines 189–206). -/
noncomputable def jpmapApproxStep (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  let z' := jpmapApproxZUpdate M dec enc gd p
  (xMin M dec z', z')

theorem jpmapApproxStep_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapApproxStep M dec enc gd p =
      (xMin M dec (jpmapApproxZUpdate M dec enc gd p), jpmapApproxZUpdate M dec enc gd p) := by
  unfold jpmapApproxStep
  exact Eq.refl
    (xMin M dec (jpmapApproxZUpdate M dec enc gd p), jpmapApproxZUpdate M dec enc gd p)

@[simp]
theorem jpmapApproxStep_fst (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    (jpmapApproxStep M dec enc gd p).1 = xMin M dec (jpmapApproxZUpdate M dec enc gd p) := by
  rw [jpmapApproxStep_def M dec enc gd p]

@[simp]
theorem jpmapApproxStep_snd (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    (jpmapApproxStep M dec enc gd p).2 = jpmapApproxZUpdate M dec enc gd p := by
  rw [jpmapApproxStep_def M dec enc gd p]

/-- Iterate sequence $(x_t, z_t)_{t \in \mathbb{N}}$ of **Algorithm 2** (`alg:JPMAP2`,
`body.tex` lines 189–206) starting from $(x_0, z_0)$. -/
noncomputable def jpmapApproxSeq (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  (jpmapApproxStep M dec enc gd)^[t] (x₀, z₀)

theorem jpmapApproxSeq_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    jpmapApproxSeq M dec enc gd x₀ z₀ t = (jpmapApproxStep M dec enc gd)^[t] (x₀, z₀) := by
  unfold jpmapApproxSeq
  exact Eq.refl ((jpmapApproxStep M dec enc gd)^[t] (x₀, z₀))

@[simp]
theorem jpmapApproxSeq_zero (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    jpmapApproxSeq M dec enc gd x₀ z₀ 0 = (x₀, z₀) := by
  rw [jpmapApproxSeq_def M dec enc gd x₀ z₀, Function.iterate_zero_apply]

@[simp]
theorem jpmapApproxSeq_succ (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    jpmapApproxSeq M dec enc gd x₀ z₀ (t + 1) =
      jpmapApproxStep M dec enc gd (jpmapApproxSeq M dec enc gd x₀ z₀ t) := by
  rw [jpmapApproxSeq_def M dec enc gd x₀ z₀, jpmapApproxSeq_def M dec enc gd x₀ z₀,
    Function.iterate_succ_apply']

end Algorithm2

/-! ### Algorithm 3: Approximate Case — Faster Version -/

section Algorithm3

variable {n m k : ℕ}

/-- Latent variable update $z_{t+1}$ in Steps 2–9 of **Algorithm 3** (`alg:JPMAP3`,
`body.tex` lines 227–235). -/
noncomputable def jpmapFastZUpdate (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  let z1 := zMin enc p.1
  let z0 := p.2
  let zStar := argminTwo (jpmapEnergy1 M dec p.1) z0 z1
  by classical exact
    (if jpmapEnergy1 M dec p.1 z1 > jpmapEnergy1 M dec p.1 p.2 ∨ iter > nMin then
      gd p.1 zStar
    else
      z1)

theorem jpmapFastZUpdate_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapFastZUpdate M dec enc gd nMin iter p =
      (let z1 := zMin enc p.1
       let z0 := p.2
       let zStar := argminTwo (jpmapEnergy1 M dec p.1) z0 z1
       by classical exact
         (if jpmapEnergy1 M dec p.1 z1 > jpmapEnergy1 M dec p.1 p.2 ∨ iter > nMin then
           gd p.1 zStar
         else
           z1)) := by
  unfold jpmapFastZUpdate; rfl

/-- Single iteration step of **Algorithm 3** (`alg:JPMAP3`, `body.tex` lines 219–241). -/
noncomputable def jpmapFastStep (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  let z' := jpmapFastZUpdate M dec enc gd nMin iter p
  (xMin M dec z', z')

theorem jpmapFastStep_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapFastStep M dec enc gd nMin iter p =
      (xMin M dec (jpmapFastZUpdate M dec enc gd nMin iter p),
        jpmapFastZUpdate M dec enc gd nMin iter p) := by
  unfold jpmapFastStep
  exact Eq.refl
    (xMin M dec (jpmapFastZUpdate M dec enc gd nMin iter p),
      jpmapFastZUpdate M dec enc gd nMin iter p)

@[simp]
theorem jpmapFastStep_fst (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    (jpmapFastStep M dec enc gd nMin iter p).1 =
      xMin M dec (jpmapFastZUpdate M dec enc gd nMin iter p) := by
  rw [jpmapFastStep_def M dec enc gd nMin iter p]

@[simp]
theorem jpmapFastStep_snd (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    (jpmapFastStep M dec enc gd nMin iter p).2 =
      jpmapFastZUpdate M dec enc gd nMin iter p := by
  rw [jpmapFastStep_def M dec enc gd nMin iter p]

/-- Iterate sequence $(x_t, z_t)_{t \in \mathbb{N}}$ of **Algorithm 3** (`alg:JPMAP3`,
`body.tex` lines 219–241) starting from $(x_0, z_0)$ with threshold iteration $n_{\min}$. -/
noncomputable def jpmapFastSeq (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)
  | 0 => (x₀, z₀)
  | t + 1 => jpmapFastStep M dec enc gd nMin t (jpmapFastSeq M dec enc gd nMin x₀ z₀ t)

@[simp]
theorem jpmapFastSeq_zero (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    jpmapFastSeq M dec enc gd nMin x₀ z₀ 0 = (x₀, z₀) := by
  show jpmapFastSeq M dec enc gd nMin x₀ z₀ 0 = (x₀, z₀)
  unfold jpmapFastSeq; rfl

@[simp]
theorem jpmapFastSeq_succ (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (nMin : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) (t : ℕ) :
    jpmapFastSeq M dec enc gd nMin x₀ z₀ (t + 1) =
      jpmapFastStep M dec enc gd nMin t (jpmapFastSeq M dec enc gd nMin x₀ z₀ t) := by
  show jpmapFastSeq M dec enc gd nMin x₀ z₀ (t + 1) =
    jpmapFastStep M dec enc gd nMin t (jpmapFastSeq M dec enc gd nMin x₀ z₀ t)
  conv_lhs => unfold jpmapFastSeq; rfl

end Algorithm3

/-! ### Assumption 2 and Lemma 4 -/

section Assumption2AndMonotonicity

variable {n m k : ℕ}

/-- **Assumption 2(A)** (`z-convexity1`, `body.tex` lines 248–249): for every
$x \in \mathbb{R}^n$ and any initialization $z_{\mathrm{init}} \in \mathbb{R}^k$ with
$J_1(x, z_{\mathrm{init}}) \le J_1(x, z_{\min}(x))$, `gd x zInit` is a global minimizer of
$z \mapsto J_1(x, z)$. -/
@[expose] def Assumption2A (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (zInit : EuclideanSpace ℝ (Fin k)),
    jpmapEnergy1 M dec x zInit ≤ jpmapEnergy1 M dec x (zMin enc x) →
      ∀ z : EuclideanSpace ℝ (Fin k), jpmapEnergy1 M dec x (gd x zInit) ≤ jpmapEnergy1 M dec x z

theorem assumption2A_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :
    Assumption2A M dec enc gd =
      (∀ (x : EuclideanSpace ℝ (Fin n)) (zInit : EuclideanSpace ℝ (Fin k)),
        jpmapEnergy1 M dec x zInit ≤ jpmapEnergy1 M dec x (zMin enc x) →
          ∀ z : EuclideanSpace ℝ (Fin k),
            jpmapEnergy1 M dec x (gd x zInit) ≤ jpmapEnergy1 M dec x z) := rfl

@[simp, grind =]
theorem assumption2A_iff (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
    (enc : GaussianEncoder n k)
    (gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :
    Assumption2A M dec enc gd ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (zInit : EuclideanSpace ℝ (Fin k)),
        jpmapEnergy1 M dec x zInit ≤ jpmapEnergy1 M dec x (zMin enc x) →
          ∀ z : EuclideanSpace ℝ (Fin k),
            jpmapEnergy1 M dec x (gd x zInit) ≤ jpmapEnergy1 M dec x z :=
  by rfl

/-- **Assumption 2(B)** (`z-convexity1`, `body.tex` line 250): for every
$x \in \mathbb{R}^n$, the map $z \mapsto J_1(x, z)$ has a unique global minimizer on
$\mathbb{R}^k$. -/
@[expose] def Assumption2B (M : LinearDegradationModel n m) (dec : GaussianDecoder n k) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), HasUniqueZMinOn (jpmapEnergy1Prod M dec) Set.univ x

theorem assumption2B_def (M : LinearDegradationModel n m) (dec : GaussianDecoder n k) :
    Assumption2B M dec =
      (∀ x : EuclideanSpace ℝ (Fin n), HasUniqueZMinOn (jpmapEnergy1Prod M dec) Set.univ x) := rfl

@[simp, grind =]
theorem assumption2B_iff (M : LinearDegradationModel n m) (dec : GaussianDecoder n k) :
    Assumption2B M dec ↔
      ∀ x : EuclideanSpace ℝ (Fin n), HasUniqueZMinOn (jpmapEnergy1Prod M dec) Set.univ x :=
  by rfl

/-- Assumption 1 (`ExactApproximation`) implies Assumption 2(B) (`Assumption2B`). -/
theorem ExactApproximation.assumption2B {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) :
    Assumption2B M dec :=
  fun x ↦ hExact.hasUniqueZMinOn_univ_jpmapEnergy1Prod x

/-- **Lemma 4 (Monotonicity of Algorithm 1)** (`monotonicity`, `newdemo.tex` lines 105–111):
under Assumption 1 (`ExactApproximation`), Algorithm 1 is energy non-increasing. -/
theorem antitone_jpmapEnergy1_jpmapExactSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeq M dec enc x₀ z₀ t)) :=
  (hExact.isACSSeqOn_jpmapExactSeq x₀ z₀).antitone

/-- **Lemma 4 (Monotonicity of Algorithm 1, `x₀`-only initialization)**: under Assumption 1,
`jpmapExactSeqInit` is energy non-increasing. -/
theorem antitone_jpmapEnergy1_jpmapExactSeqInit {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    (hExact : ExactApproximation M dec enc) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapExactSeqInit M dec enc x₀ t)) :=
  (hExact.isACSSeqOn_jpmapExactSeqInit x₀).antitone

/-- **Lemma 4 (Monotonicity of Algorithm 2 under non-increasing `gd`)** (`monotonicity`,
`newdemo.tex` lines 105, 112–114): whenever `gd` does not increase $J_1(x, \cdot)$ from its initial
point, Algorithm 2 is energy non-increasing. -/
theorem antitone_jpmapEnergy1_jpmapApproxSeq_of_descent {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hgd : ∀ x z, jpmapEnergy1 M dec x (gd x z) ≤ jpmapEnergy1 M dec x z)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapApproxSeq M dec enc gd x₀ z₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  set p := jpmapApproxSeq M dec enc gd x₀ z₀ t
  rw [jpmapApproxSeq_succ]
  simp only [jpmapApproxStep_def, jpmapEnergy1Prod_apply]
  calc
    jpmapEnergy1 M dec (xMin M dec (jpmapApproxZUpdate M dec enc gd p))
        (jpmapApproxZUpdate M dec enc gd p)
      ≤ jpmapEnergy1 M dec p.1 (jpmapApproxZUpdate M dec enc gd p) :=
        jpmapEnergy1_xMin_le M dec p.1 (jpmapApproxZUpdate M dec enc gd p)
    _ ≤ jpmapEnergy1 M dec p.1 (gd p.1 p.2) := by
        rw [jpmapApproxZUpdate_def]
        exact le_of_argminThree_fst (jpmapEnergy1 M dec p.1)
          (gd p.1 p.2) (zMin enc p.1) (gd p.1 (zMin enc p.1))
    _ ≤ jpmapEnergy1 M dec p.1 p.2 := hgd p.1 p.2

/-- Under Assumption 2(A), `jpmapApproxZUpdate M dec enc gd p` is a global minimizer of
$z \mapsto J_1(p_1, z)$ (`newdemo.tex` lines 164, 179). -/
theorem Assumption2A.jpmapEnergy1_jpmapApproxZUpdate_le {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec p.1 (jpmapApproxZUpdate M dec enc gd p) ≤ jpmapEnergy1 M dec p.1 z := by
  rw [jpmapApproxZUpdate_def]
  exact (le_of_argminThree_thd (jpmapEnergy1 M dec p.1)
    (gd p.1 p.2) (zMin enc p.1) (gd p.1 (zMin enc p.1))).trans
    (h2A p.1 (zMin enc p.1) le_rfl z)

/-- Under Assumption 2(A), Algorithm 2 generates an exact `z`-then-`x` Alternate Convex Search
sequence for $J_1$ on $\mathbb{R}^n \times \mathbb{R}^k$ (`newdemo.tex` line 164). -/
theorem Assumption2A.isACSSeqOn_jpmapApproxSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    IsACSSeqOn (jpmapEnergy1Prod M dec) Set.univ Set.univ (jpmapApproxSeq M dec enc gd x₀ z₀) := by
  rw [isACSSeqOn_iff]
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun t ↦ ?_⟩
  rw [isACSStepZXOn_iff, jpmapApproxSeq_succ]
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun z _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [jpmapApproxStep_snd, jpmapEnergy1Prod_apply]
    exact h2A.jpmapEnergy1_jpmapApproxZUpdate_le (jpmapApproxSeq M dec enc gd x₀ z₀ t) z
  · simp only [jpmapApproxStep_fst, jpmapApproxStep_snd, jpmapEnergy1Prod_apply]
    exact jpmapEnergy1_xMin_le M dec x
      (jpmapApproxZUpdate M dec enc gd (jpmapApproxSeq M dec enc gd x₀ z₀ t))

/-- **Lemma 4 (Monotonicity of Algorithm 2 under Assumption 2(A))** (`monotonicity`,
`newdemo.tex` lines 105, 112–114): under Assumption 2(A), Algorithm 2 is energy non-increasing. -/
theorem antitone_jpmapEnergy1_jpmapApproxSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapApproxSeq M dec enc gd x₀ z₀ t)) :=
  (h2A.isACSSeqOn_jpmapApproxSeq x₀ z₀).antitone

/-- Under Assumption 2(A), `jpmapFastZUpdate` never increases $J_1(p_1, \cdot)$ relative to $p_2$
(`newdemo.tex` line 116). -/
theorem Assumption2A.jpmapEnergy1_jpmapFastZUpdate_le_self {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (nMin iter : ℕ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec p.1 (jpmapFastZUpdate M dec enc gd nMin iter p) ≤
      jpmapEnergy1 M dec p.1 p.2 := by
  classical
  rw [jpmapFastZUpdate_def]
  dsimp only
  split_ifs with hcond
  · exact h2A p.1 (argminTwo (jpmapEnergy1 M dec p.1) p.2 (zMin enc p.1))
      (le_of_argminTwo_snd (jpmapEnergy1 M dec p.1) p.2 (zMin enc p.1)) p.2
  · push Not at hcond
    exact hcond.1

/-- Under Assumption 2(A), for every `iter > nMin`, `jpmapFastZUpdate` produces a global minimizer
of $z \mapsto J_1(p_1, z)$ (`newdemo.tex` lines 164, 179). -/
theorem Assumption2A.jpmapEnergy1_jpmapFastZUpdate_le_of_gt {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) {nMin iter : ℕ} (hiter : nMin < iter)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec p.1 (jpmapFastZUpdate M dec enc gd nMin iter p) ≤
      jpmapEnergy1 M dec p.1 z := by
  classical
  rw [jpmapFastZUpdate_def]
  dsimp only
  split_ifs with hcond
  · exact h2A p.1 (argminTwo (jpmapEnergy1 M dec p.1) p.2 (zMin enc p.1))
      (le_of_argminTwo_snd (jpmapEnergy1 M dec p.1) p.2 (zMin enc p.1)) z
  · exact False.elim (hcond (Or.inr hiter))

/-- **Lemma 4 (Monotonicity of Algorithm 3 under non-increasing `gd`)** (`monotonicity`,
`newdemo.tex` lines 105, 115–116): whenever `gd` does not increase $J_1(x, \cdot)$ from its initial
point, Algorithm 3 is energy non-increasing. -/
theorem antitone_jpmapEnergy1_jpmapFastSeq_of_descent {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hgd : ∀ x z, jpmapEnergy1 M dec x (gd x z) ≤ jpmapEnergy1 M dec x z)
    (nMin : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapFastSeq M dec enc gd nMin x₀ z₀ t)) := by
  classical
  refine antitone_nat_of_succ_le fun t ↦ ?_
  set p := jpmapFastSeq M dec enc gd nMin x₀ z₀ t
  rw [jpmapFastSeq_succ]
  simp only [jpmapFastStep_def, jpmapEnergy1Prod_apply]
  refine (jpmapEnergy1_xMin_le M dec p.1 (jpmapFastZUpdate M dec enc gd nMin t p)).trans ?_
  rw [jpmapFastZUpdate_def]
  dsimp only
  split_ifs with hcond
  · exact (hgd p.1 _).trans (le_of_argminTwo_fst (jpmapEnergy1 M dec p.1) p.2 (zMin enc p.1))
  · push Not at hcond
    exact hcond.1

/-- **Lemma 4 (Monotonicity of Algorithm 3 under Assumption 2(A))** (`monotonicity`,
`newdemo.tex` lines 105, 115–116): under Assumption 2(A), Algorithm 3 is energy non-increasing. -/
theorem antitone_jpmapEnergy1_jpmapFastSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (nMin : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    Antitone (fun t ↦ jpmapEnergy1Prod M dec (jpmapFastSeq M dec enc gd nMin x₀ z₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  set p := jpmapFastSeq M dec enc gd nMin x₀ z₀ t
  rw [jpmapFastSeq_succ]
  simp only [jpmapFastStep_def, jpmapEnergy1Prod_apply]
  exact (jpmapEnergy1_xMin_le M dec p.1 (jpmapFastZUpdate M dec enc gd nMin t p)).trans
    (h2A.jpmapEnergy1_jpmapFastZUpdate_le_self nMin t p)

/-- Under Assumption 2(A), Algorithm 3 generates an eventual monotone `z`-then-`x` Alternate Convex
Search sequence for $J_1$ on $\mathbb{R}^n \times \mathbb{R}^k$ (`newdemo.tex` line 164). -/
theorem Assumption2A.isEventuallyACSSeqOn_jpmapFastSeq {M : LinearDegradationModel n m}
    {dec : GaussianDecoder n k} {enc : GaussianEncoder n k}
    {gd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h2A : Assumption2A M dec enc gd) (nMin : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin k)) :
    IsEventuallyACSSeqOn (jpmapEnergy1Prod M dec) Set.univ Set.univ
      (jpmapFastSeq M dec enc gd nMin x₀ z₀) := by
  rw [isEventuallyACSSeqOn_iff]
  refine ⟨fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩,
    antitone_jpmapEnergy1_jpmapFastSeq h2A nMin x₀ z₀, nMin + 1, fun t ht ↦ ?_⟩
  rw [isACSStepZXOn_iff, jpmapFastSeq_succ]
  refine ⟨Set.mem_univ _, Set.mem_univ _, fun z _ ↦ ?_, fun x _ ↦ ?_⟩
  · simp only [jpmapFastStep_snd, jpmapEnergy1Prod_apply]
    exact h2A.jpmapEnergy1_jpmapFastZUpdate_le_of_gt (Nat.lt_of_succ_le ht)
      (jpmapFastSeq M dec enc gd nMin x₀ z₀ t) z
  · simp only [jpmapFastStep_fst, jpmapFastStep_snd, jpmapEnergy1Prod_apply]
    exact jpmapEnergy1_xMin_le M dec x
      (jpmapFastZUpdate M dec enc gd nMin t (jpmapFastSeq M dec enc gd nMin x₀ z₀ t))

end Assumption2AndMonotonicity

end Papers.arxiv_1911_06379
