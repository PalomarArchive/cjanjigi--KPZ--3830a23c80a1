-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre
public import ExtremeDecomposition.Frozen.Core.Held.PointProbabilityToZeroOneLaws
import ExtremeDecomposition.Provider.Core.Held.ZeroOneRepresentationEqPointProbabilityLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem zeroOne_representation_eq_pointProbability_law {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (μ : ProbabilityMeasure (zeroOneLaws : Set (ProbabilityMeasure Ω)))
    (hP : IsBarycentre zeroOneLaws μ P) :
    (μ : Measure (zeroOneLaws : Set (ProbabilityMeasure Ω))) =
      Measure.map pointProbabilityToZeroOneLaws (P : Measure Ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.zeroOne_representation_eq_pointProbability_law_provider P μ hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
