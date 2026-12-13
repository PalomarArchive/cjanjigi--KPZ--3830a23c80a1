-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAE
import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAEOfExtremePoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem kernelIntegralsTendstoMeanAE_of_extremePoint {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω)
    (hQn : IsAsymptoticallyHSufficient M Qn)
    (P : ProbabilityMeasure Ω) (hP : P ∈ extremePoints M)
    (f : Ω → ℝ) (hf : IsBoundedMeasurable m f) :
    KernelIntegralsTendstoMeanAE Qn P f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.kernelIntegralsTendstoMeanAE_of_extremePoint_provider M Qn hQn P hP f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
