-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.WeightedLaw
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PathLaws.Probability.ScalarLawsAux

@[expose] public section

open MeasureTheory Set NNReal

namespace PathLaws

theorem isFiniteMeasure_weightedLaw
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P)
    (hw : Integrable (fun ω => (w ω : ℝ)) P) :
    IsFiniteMeasure
      (weightedLaw P X w hX (aemeasurable_coe_nnreal_real_iff.mp hw.aemeasurable)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.isFiniteMeasure_weightedLaw_provider P X w hX hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
