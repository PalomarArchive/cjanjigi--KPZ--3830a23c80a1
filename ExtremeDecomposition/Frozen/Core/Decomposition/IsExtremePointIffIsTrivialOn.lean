-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsTrivialOn
import ExtremeDecomposition.Provider.Core.Decomposition.IsExtremePointIffIsTrivialOn

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

theorem isExtremePoint_iff_isTrivialOn {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (hsep : @IsSeparableClass Ω m M) (hsuff : @IsHSufficient Ω m M m₀)
    (P : @ProbabilityMeasure Ω m) (hP : P ∈ M) :
    @IsExtremePoint Ω m M P ↔ @IsTrivialOn Ω m P m₀ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.isExtremePoint_iff_isTrivialOn_provider (m := m) M m₀ hsep hsuff P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
