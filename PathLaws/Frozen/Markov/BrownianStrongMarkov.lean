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
public import PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import PathLaws.Frozen.Markov.BrownianIncrementPath
import PathLaws.Markov.Provider.StrongMarkov

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Classical ENNReal NNReal
universe u v

theorem brownian_strong_markov :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ (τ : C(ℝ≥0, ℝ) → ℝ≥0)
        (hτ : IsStoppingTime brownianNaturalFiltration (fun w => (τ w : WithTop ℝ≥0))),
        HasLaw (fun w => brownianIncrementPath (τ w) w)
          (W : Measure C(ℝ≥0, ℝ)) (W : Measure C(ℝ≥0, ℝ)) ∧
        Indep hτ.measurableSpace
          (MeasurableSpace.comap (fun w => brownianIncrementPath (τ w) w)
            (borel C(ℝ≥0, ℝ))) (W : Measure C(ℝ≥0, ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.brownian_strong_markov_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
