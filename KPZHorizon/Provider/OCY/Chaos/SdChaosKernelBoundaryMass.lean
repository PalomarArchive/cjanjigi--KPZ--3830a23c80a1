module

public import KPZHorizon.OCY.ChaosVariance

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `IgammaL2bd, KH-E39`: the deterministic chaos kernel identity. -/
theorem sdChaosKernel_boundary_mass_provider :
    (∀ (k : ℕ) (m : ℤ) (xy : OrderedEndpoints),
      Integrable (fun z => sdChaosKernel k ⟨(m, m), le_rfl⟩ xy z ^ 2)
        (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) ∧
      (∫ z, sdChaosKernel k ⟨(m, m), le_rfl⟩ xy z ^ 2
        ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure)) =
        PathLaws.Poisson.q 0 (xy.1.2 - xy.1.1) ^ 2 *
          (xy.1.2 - xy.1.1) ^ k / (k.factorial : ℝ)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (mn : LevelInterval) (x : ℝ),
      sdChaosKernel k mn ⟨(x, x), le_rfl⟩ = 0) ∧
    (∀ (mn : LevelInterval) (xy : OrderedEndpoints) (z : Fin 0 → ℤ × ℝ),
      sdChaosKernel 0 mn xy z =
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1)) :=
  ChaosBound.kernel_boundary_mass

end KPZHorizon

end
