module

public import KPZHorizon.OCY.ChaosVariance

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `OCYchaos`: the deterministic chaos kernel identity. -/
theorem sdChaosKernel_memLp_provider (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    ∃ hK : MemLp (sdChaosKernel k mn xy) 2
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
      GaussianAnalysis.MultipleIntegral.is_ordered_kernel sdNoiseMeasure Prod.snd k
        (hK.toLp (sdChaosKernel k mn xy)) ∧
      Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) :=
  ChaosBound.kernel_memLp k mn xy

end KPZHorizon

end
