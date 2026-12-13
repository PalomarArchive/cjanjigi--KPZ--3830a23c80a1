-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathToProduct
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathToProductMeasurable

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem continuousPathToProduct_measurable {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (continuousPathToProduct (E := E)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.continuousPathToProduct_measurable_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
