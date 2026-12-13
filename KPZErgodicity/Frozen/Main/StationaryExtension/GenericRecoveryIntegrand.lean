module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericGreen
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def genericRecoveryIntegrand (γ : AppendixCExtension.Gamma)
    (s x r t y : ℝ) (hrt : r < t) (z : ℝ) : ℝ :=
  genericGreen γ r z t y hrt * Real.exp (genericCocycle γ s x r z)

end KPZErgodicity

end
