-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.WeightedLaw
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PathLaws.Probability.ScalarLawsAux

@[expose] public section

open MeasureTheory Set ENNReal NNReal

namespace PathLaws

theorem weightedLaw_univ
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → S) (w : Ω → ℝ≥0)
    (hX : AEMeasurable X P) (hw : Integrable (fun ω => (w ω : ℝ)) P) :
    weightedLaw P X w hX (aemeasurable_coe_nnreal_real_iff.mp hw.aemeasurable) univ =
      ENNReal.ofReal (∫ ω, (w ω : ℝ) ∂P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.weightedLaw_univ_provider P X w hX hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
