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
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericRecoveryIntegrand

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

noncomputable def genericPolymerDensity (γ : AppendixCExtension.Gamma)
    (r s : ℝ) (hrs : r < s) (z x : ℝ) : ℝ :=
  genericRecoveryIntegrand γ s x r s x hrs z

end KPZErgodicity

end
