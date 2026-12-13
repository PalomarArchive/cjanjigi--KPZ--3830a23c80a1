-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.GraphLaw

import KPZErgodicity.AppendixE.Provider.InvariantGraphEqOfGraphLawEq

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `lm:attr2.ii`: invariant graphs with the same joint distribution agree almost surely.
The invariant-graph premise for the competitor is retained as printed. -/
theorem invariant_graph_eq_of_graphLaw_eq
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f g : Ω → X)
    (hf : D.is_invariant_graph f) (hg : D.is_invariant_graph g)
    (hLaw : graphLaw 𝔓 g hg.1 = graphLaw 𝔓 f hf.1) : f =ᵐ[𝔓] g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.invariant_graph_eq_of_graphLaw_eq_provider D f g hf hg hLaw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
