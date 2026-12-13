-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathShift
import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathShiftJointlyMeasurable

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

theorem continuousPathShift_jointly_measurable {E : Type*} [TopologicalSpace E]
    [PolishSpace E] :
    Measurable (fun z : ℝ × ContinuousMarkovPath E => continuousPathShift z.1 z.2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.continuousPathShift_jointly_measurable_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
