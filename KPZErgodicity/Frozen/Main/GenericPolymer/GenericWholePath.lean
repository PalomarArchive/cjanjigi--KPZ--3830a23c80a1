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

def genericWholePath (t : ℝ) (X : BackwardPolymerPath t) : C(ℝ, ℝ) :=
  X.comp ⟨fun r => ⟨min r t, min_le_right r t⟩,
    (continuous_id.min continuous_const).subtype_mk _⟩

end KPZErgodicity

end
