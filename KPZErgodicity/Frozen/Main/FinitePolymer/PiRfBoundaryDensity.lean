module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

noncomputable def piRfBoundaryDensity (z : GreensCDRP.NormalizedGreenFunction)
    (r s' : ℝ) (hrs' : r < s') (f : ↥GreensCDRP.icm) (w w' : ℝ)
    (_hden : Integrable (fun x => GreensCDRP.sheGreen z 1 ⟨(r, x, s', w'), hrs'⟩) f.1 ∧
      0 < GreensCDRP.superposition z 1 r s' w' hrs' f.1 ∧
      GreensCDRP.superposition z 1 r s' w' hrs' f.1 < ⊤) : ℝ :=
  GreensCDRP.sheGreen z 1 ⟨(r, w, s', w'), hrs'⟩ /
    (GreensCDRP.superposition z 1 r s' w' hrs' f.1).toReal

end KPZErgodicity

end
