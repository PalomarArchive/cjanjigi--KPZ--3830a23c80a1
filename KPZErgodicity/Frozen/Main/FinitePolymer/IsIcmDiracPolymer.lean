module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def is_icm_dirac_polymer (z : GreensCDRP.NormalizedGreenFunction)
    (r t : ℝ) (hrt : r < t) (f : Measure ℝ) (y : ℝ)
    (M : GreensCDRP.PathLaw r t) : Prop :=
  f ∈ GreensCDRP.icm ∧ ∃ Q : ℝ → ℝ → GreensCDRP.PathLaw r t,
    GreensCDRP.IsM2MPolymer z 1 r t hrt f (Measure.dirac y) Q M

end KPZErgodicity

end
