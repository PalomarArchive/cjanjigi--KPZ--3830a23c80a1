module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Holder
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

@[instance_reducible]
def genericPolymerPast (t r : ℝ) (hrt : r ≤ t) : MeasurableSpace (BackwardPolymerPath t) :=
  MeasurableSpace.comap
    (fun X : BackwardPolymerPath t => fun u : Set.Iic r => X ⟨u.1, u.2.trans hrt⟩)
    inferInstance

end KPZErgodicity

end
