-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoOnFamily
import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.ExistsRowLimitOfExtremePoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

theorem exists_row_limit_of_extremePoint {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω)
    (hQn : IsAsymptoticallyHSufficient M Qn) (W : Set (Ω → ℝ))
    (hW : W.Countable) (hWmeas : ∀ f ∈ W, IsBoundedMeasurable m f)
    (P : ProbabilityMeasure Ω) (hP : P ∈ extremePoints M) :
    ∃ ω : Ω, TendstoOnFamily W (fun n => kernelRow (Qn n) ω) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.exists_row_limit_of_extremePoint_provider M Qn hQn W hW hWmeas P hP
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
