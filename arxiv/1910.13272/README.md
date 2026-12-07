# Formalization of `arXiv:1910.13272`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Feedback Linearization for Unknown Systems via Reinforcement Learning*
- **Author(s)**: Tyler Westenbroek, David Fridovich-Keil, Eric Mazumdar, Shreyas Arora, Valmik Prabhu, S. Shankar Sastry, Claire J. Tomlin
- **Copyright**: Copyright © 2019 Tyler Westenbroek, David Fridovich-Keil, Eric Mazumdar, Shreyas Arora, Valmik Prabhu, S. Shankar Sastry, Claire J. Tomlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1910.13272 (`arXiv:1910.13272v2`); arXiv math.OC (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Note on source title and version*: `main.tex` uses the title *Feedback Linearization for Uncertain Systems via Reinforcement Learning* in `\title`, while the arXiv record (`SOURCE_LICENSE.txt`) lists *Feedback Linearization for Unknown Systems via Reinforcement Learning*. The staged source bundle (`arXiv:1910.13272`, dated `2019-10-29`) does not record a separate `vN` revision tag.

## Mathematical Scope

This Lean 4 formalization covers the mathematical definitions, lemmas, and theorems in Sections 2, 3, 3.1, 3.2, and Appendix A of `arXiv:1910.13272`, proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (MIMO Feedback Linearization)** — formalized in `Papers.arxiv_1910_13272.Mimo`:
  - MIMO control-affine trajectory chain rule (`hasDerivAt_comp_of_hasDerivAt_add_sum_smul`),
  - decoupling matrix (`mimoDecouplingMatrix`), normal drift (`mimoNormalDrift`), and vector relative degree (`HasVectorRelativeDegreeOn`, uniqueness via `HasVectorRelativeDegreeOn.unique`),
  - feedback-linearizing control law (`mimoFeedbackLinearizingInput`, cancellation identities),
  - normal output coordinates (`mimoNormalOutputCoord`) and block-diagonal Brunovsky canonical equivalence (`mimoBrunovskyA`, `mimoBrunovskyB`, `mimoBrunovskyC`, `hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing`).
- **Sections 3, 3.1 & Appendix A (Continuous-Time Learning Formulation)** — formalized in `Papers.arxiv_1910_13272.ContinuousOpt`:
  - Assumption 1 (`SameRelativeDegreeOn`), linearizing decomposition (`linearizingBeta`, `linearizingAlpha`), and learned controller $\hat{u}_\theta$ (`learnedController`),
  - normalized uniform measure $V$ on the closed Euclidean unit ball (`unitBallMeasure`, `isProbabilityMeasure_unitBallMeasure`, `support_unitBallMeasure`),
  - closed-loop input–output map $W_\theta$ (`closedLoopOutputMap`), pointwise loss $\ell$ (`pointwiseLoss`), and expected loss $L$ (`expectedLoss`),
  - Lemma 1 (`isMinOn_expectedLoss_of_eq_plant`),
  - Lemma 2 (`convexOn_expectedLoss_of_linParam`, `strongConvexOn_expectedLoss_of_linParam` via Gramian positive definiteness over `EuclideanSpace ℝ (Fin K₁ ⊕ Fin K₂)`),
  - Theorem 1 (`unique_minimizer_expectedLoss_of_linParam`: unique global and local minimizer $\theta^*$),
  - coupled relative-degree-$(2,2)$ MIMO witness (`witnessContinuousOpt_unique_minimizer`).
- **Section 3.2 (Discrete-Time ZOH Approximation & Reinforcement Learning)** — formalized in `Papers.arxiv_1910_13272.DiscreteRL`:
  - uniform sampling grid $t_k = k \Delta t$ (`sampleTime`), continuous-time ZOH plant step integral (`zohPlantStepIntegral`, `eq_add_zohPlantStepIntegral_of_hasDerivAt`), and discrete rollout (`discretePlantRollout`),
  - sampled-data Brunovsky reference matrices $\bar{A} = e^{A \Delta t}$ and $\bar{B} = \int_0^{\Delta t} e^{t A} B\,dt$ (`zohRefA`, `zohRefB`, `zohRefB_eq_integral`), variation-of-constants residual $H$ (`zohOutputResidual`), and pointwise discrete loss $\bar{\ell}$ (`discretePointwiseLoss`),
  - exact ZOH trajectory matching and loss vanishing under input–output linearization (`mimoNormalOutputCoord_eq_zohRefStep_of_linearized`, `zohOutputResidual_eq_zohRefB_of_linearized`, `discretePointwiseLoss_eq_zero_of_linearized`),
  - Gaussian exploration noise (`gaussianExplorationMeasure`), finite-horizon episode measure (`episodeMeasure`), closed-loop rollout (`closedLoopDiscreteRollout`), and RL objective (`discreteRLObjective`, `discreteRLObjective_nonneg`, `discreteRLObjective_eq_zero_of_exact_zoh`, `isMinOn_discreteRLObjective_of_exact_zoh`),
  - concrete ZOH MIMO trajectory and RL optimality witnesses (`witnessZOH_exact_trajectory`, `witnessZOH_discreteRL_minimizer`).

**Out of formalization scope**: Section 4 presents numerical simulations (double pendulum with RBFs and 14D quadrotor with neural networks trained via REINFORCE/PPO) and hardware experiments on a 7-DOF Baxter robotic arm; these empirical studies contain no formal mathematical theorems and are not formalized.

## Module Mapping

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers.arxiv_1910_13272.Mimo` | `HasVectorRelativeDegreeOn`, `mimoDecouplingMatrix`, `mimoFeedbackLinearizingInput`, `mimoNormalOutputCoord`, `mimoBrunovskyA`, `hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing` |
| Sections 3, 3.1 & Appendix A | `Papers.arxiv_1910_13272.ContinuousOpt` | `SameRelativeDegreeOn`, `unitBallMeasure`, `learnedController`, `expectedLoss`, `isMinOn_expectedLoss_of_eq_plant`, `strongConvexOn_expectedLoss_of_linParam`, `unique_minimizer_expectedLoss_of_linParam`, `witnessContinuousOpt_unique_minimizer` |
| Section 3.2 | `Papers.arxiv_1910_13272.DiscreteRL` | `sampleTime`, `zohPlantStepIntegral`, `zohRefA`, `zohRefB`, `zohOutputResidual`, `discretePointwiseLoss`, `discretePointwiseLoss_eq_zero_of_linearized`, `gaussianExplorationMeasure`, `discreteRLObjective`, `witnessZOH_exact_trajectory` |
| Paper umbrella | `Papers.arxiv_1910_13272` | Re-exports `Mimo`, `ContinuousOpt`, and `DiscreteRL` |
