module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

noncomputable def piRfKernel (z : GreensCDRP.NormalizedGreenFunction)
    (r s s' : ℝ) (hrs : r ≤ s) (hss' : s < s') (f : ↥GreensCDRP.icm) (w' : ℝ)
    (_hden : Integrable (fun x => GreensCDRP.sheGreen z 1
        ⟨(r, x, s', w'), hrs.trans_lt hss'⟩) f.1 ∧
      0 < GreensCDRP.superposition z 1 r s' w' (hrs.trans_lt hss') f.1 ∧
      GreensCDRP.superposition z 1 r s' w' (hrs.trans_lt hss') f.1 < ⊤) : Measure ℝ := by
  classical
  exact if h : r = s then
    f.1.withDensity (fun w =>
      ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(r, w, s', w'), hrs.trans_lt hss'⟩) /
        GreensCDRP.superposition z 1 r s' w' (hrs.trans_lt hss') f.1)
  else volume.withDensity (fun w =>
    ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(s, w, s', w'), hss'⟩) *
      GreensCDRP.superposition z 1 r s w (lt_of_le_of_ne hrs h) f.1 /
      GreensCDRP.superposition z 1 r s' w' (hrs.trans_lt hss') f.1)

end KPZErgodicity

end
