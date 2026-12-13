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

def genericGreen (γ : AppendixCExtension.Gamma) (r z t y : ℝ) (hrt : r < t) : ℝ :=
  γ.1 ⟨(r,z,t,y), hrt⟩

end KPZErgodicity

end
