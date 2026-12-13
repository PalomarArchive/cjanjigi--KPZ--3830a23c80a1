-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsOrderedKernel
import KPZHorizon.Provider.OCY.Chaos.SdChaosKernelMemLp

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem sdChaosKernel_memLp (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    ∃ hK : MemLp (sdChaosKernel k mn xy) 2
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      GaussianAnalysis.MultipleIntegral.is_ordered_kernel sdNoiseMeasure Prod.snd k
        (hK.toLp (sdChaosKernel k mn xy)) ∧
      Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.sdChaosKernel_memLp_provider k mn xy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
