-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import KPZErgodicity.Frozen.AppendixE.CocycleIsTotallyErgodic

import KPZErgodicity.AppendixE.Provider.MarkovianInvariantGraph

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `lm:attr2.iii`: a Markovian invariant graph has a stationary, totally ergodic state law
and is unique among Markovian invariant graphs with that law. -/
theorem markovian_invariant_graph
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (hM : is_markovian_graph B f) (P : ProbabilityMeasure X)
    (hP : 𝔓.map f = (P : Measure X)) :
    D.is_stationary P ∧ D.is_totally_ergodic P ∧
      ∀ g : Ω → X, D.is_invariant_graph g → is_markovian_graph B g →
        𝔓.map g = (P : Measure X) → f =ᵐ[𝔓] g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.markovian_invariant_graph_provider D f hf hM P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
