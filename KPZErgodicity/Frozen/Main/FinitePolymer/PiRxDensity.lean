module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

noncomputable def piRxDensity (z : GreensCDRP.NormalizedGreenFunction)
    (r s s' : ℝ) (hrs : r < s) (hss' : s < s') (x w w' : ℝ)
    (_hden : 0 < GreensCDRP.sheGreen z 1 ⟨(r, x, s', w'), hrs.trans hss'⟩) : ℝ :=
  GreensCDRP.sheGreen z 1 ⟨(s, w, s', w'), hss'⟩ *
    GreensCDRP.sheGreen z 1 ⟨(r, x, s, w), hrs⟩ /
    GreensCDRP.sheGreen z 1 ⟨(r, x, s', w'), hrs.trans hss'⟩

end KPZErgodicity

end
