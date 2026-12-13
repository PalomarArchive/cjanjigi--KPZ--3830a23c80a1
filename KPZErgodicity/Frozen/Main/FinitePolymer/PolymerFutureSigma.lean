module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

@[instance_reducible]
def polymerFutureSigma (r s' t : ℝ) (hrs' : r ≤ s') :
    MeasurableSpace (GreensCDRP.Path r t) :=
  ⨆ u : ↥(Set.Icc s' t), (borel ℝ).comap (fun X : GreensCDRP.Path r t =>
    X ⟨u.1, hrs'.trans u.2.1, u.2.2⟩)

end KPZErgodicity

end
