-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure
public import PathLaws.Frozen.KH.PoissonSimplex.Q
import KPZHorizon.Provider.OCY.Chaos.SdChaosKernelBoundaryMass

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem sdChaosKernel_boundary_mass :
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.sdChaosKernel_boundary_mass_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
