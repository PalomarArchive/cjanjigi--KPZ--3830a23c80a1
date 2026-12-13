-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.GraphLaw
public import KPZErgodicity.Frozen.AppendixE.CocycleHasTrivialNoiseInvariantEvents

import KPZErgodicity.AppendixE.Provider.InvariantGraphLaw

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `lm:attr2.i`: an invariant graph gives an invariant joint law. A noise-measurable
graph gives ergodicity on the noise product field for every positive time; ambient
ergodicity at a specified time gives ergodicity on the ambient product field. -/
theorem invariant_graph_law
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f : Ω → X) (hf : D.is_invariant_graph f) :
    D.is_invariant (graphLaw 𝔓 f hf.1) ∧
    (Measurable[B.noiseField] f → ∀ t : ℝ≥0, 0 < t →
      D.has_trivial_noise_invariant_events t (graphLaw 𝔓 f hf.1)) ∧
    (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) 𝔓 →
      Ergodic (D.skewProduct t) (graphLaw 𝔓 f hf.1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.invariant_graph_law_provider D f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
