module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import KPZErgodicity.Frozen.AppendixC.InitialData.PositiveReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

def genericVelocityInterval (t : AppendixC.PositiveReal) (mu nu : ℝ) :
    Set (BackwardPolymerPath t.1) :=
  {X | mu * t.1 ≤ X ⟨0, t.2.le⟩ ∧ X ⟨0, t.2.le⟩ ≤ nu * t.1}

end KPZErgodicity

end
