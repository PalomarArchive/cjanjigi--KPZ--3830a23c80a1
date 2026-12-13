module

public import KPZHorizon.OCY.ChaosCompositionSum

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `IgammaL2bd`, KH-E39: the chaos variance bound. -/
theorem sdChaosKernel_variance_bound_provider :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (mn : LevelInterval), mn.1.1 < mn.1.2 →
      ∀ (xy : OrderedEndpoints), xy.1.1 < xy.1.2 →
        Integrable (fun z => sdChaosKernel k mn xy z ^ 2)
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
        (∫ z, sdChaosKernel k mn xy z ^ 2
          ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ≤
          C ^ k * (xy.1.2 - xy.1.1) ^ k *
              PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2 /
            ((mn.1.2 - mn.1.1 : ℝ) ^ ((k : ℝ) / 2) *
              Real.Gamma (((k : ℝ) + 1) / 2)) :=
  ChaosBound.kernel_variance_bound_impl

end KPZHorizon

end
