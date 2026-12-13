-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure
public import PathLaws.Frozen.KH.PoissonSimplex.Q
import KPZHorizon.Provider.OCY.Chaos.SdChaosKernelVarianceBound

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem sdChaosKernel_variance_bound :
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
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.sdChaosKernel_variance_bound_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
