module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

def genericCocycle (γ : AppendixCExtension.Gamma) (s x t y : ℝ) : ℝ :=
  γ.2 (s,x,t,y)

end KPZErgodicity

end
