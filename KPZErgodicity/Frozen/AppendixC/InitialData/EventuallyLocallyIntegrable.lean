module

public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.NegativeInfinity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Filter

noncomputable section

/-- The eventual local-integrability condition on `𝔽_λ` in `def:initF`, added
by the author's Q7 ruling of 2026-12-10. Each sufficiently negative-time slice
is locally integrable on the whole real line. -/
def eventually_locally_integrable (f : InitialDatum) : Prop :=
  ∀ᶠ r : NegativeReal in negativeInfinity,
    LocallyIntegrable (fun x => (f ⟨r, r.property.le⟩ x : ℝ)) volume

end

end KPZErgodicity.AppendixC

end
