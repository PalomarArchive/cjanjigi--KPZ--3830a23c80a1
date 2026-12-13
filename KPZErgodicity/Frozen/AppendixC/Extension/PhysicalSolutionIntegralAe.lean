-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.PhysicalSolution

import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionIntegralAe

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `NEind`; companion `prop:IC:1`, `thm:rnreg`: the real superposition integrand
is integrable, and its integral agrees with the positive finite extended formula. -/
theorem physical_solution_integral_ae {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, ∀ S (f : Profile) t (h : S < t) x,
      Integrable (fun y => GreensCDRP.greenFunction (M.green ω) 1 S y t x h * f.1 y) ∧
      0 < physicalSolution M S ⟨t, h.le⟩ ω f x ∧
      physicalSolution M S ⟨t, h.le⟩ ω f x < ∞ ∧
      (physicalSolution M S ⟨t, h.le⟩ ω f x).toReal =
        ∫ y, GreensCDRP.greenFunction (M.green ω) 1 S y t x h * f.1 y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.physical_solution_integral_ae_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
