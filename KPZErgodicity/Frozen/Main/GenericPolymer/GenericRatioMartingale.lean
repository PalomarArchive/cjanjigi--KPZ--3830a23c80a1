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
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericRatioTime
public import KPZErgodicity.Frozen.Main.GenericPolymer.GenericPointRatio

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

noncomputable def genericRatioMartingale (γ : AppendixCExtension.Gamma)
    (s x t y : ℝ) (r : GenericRatioTime γ s t y) (X : BackwardPolymerPath t) : ℝ :=
  genericPointRatio γ s x t y r (X ⟨r.1, r.2.2.1.le⟩)

end KPZErgodicity

end
