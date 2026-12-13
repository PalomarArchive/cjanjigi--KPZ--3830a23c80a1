-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PathLaws.Markov.Provider.MaximumMoment

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Classical ENNReal NNReal
universe u v

theorem brownian_sup_moment_le_two_mul_terminal_moment :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ T : ℝ≥0, 0 < T → ∀ p : ℝ, 0 < p →
        Integrable (fun w : C(ℝ≥0, ℝ) => |w T| ^ p) (W : Measure C(ℝ≥0, ℝ)) ∧
        Integrable (fun w : C(ℝ≥0, ℝ) => ‖w.restrict (Set.Icc 0 T)‖ ^ p)
          (W : Measure C(ℝ≥0, ℝ)) ∧
        (∫ w : C(ℝ≥0, ℝ), ‖w.restrict (Set.Icc 0 T)‖ ^ p ∂(W : Measure C(ℝ≥0, ℝ))) ≤
          2 * ∫ w : C(ℝ≥0, ℝ), |w T| ^ p ∂(W : Measure C(ℝ≥0, ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.brownian_sup_moment_le_two_mul_terminal_moment_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
