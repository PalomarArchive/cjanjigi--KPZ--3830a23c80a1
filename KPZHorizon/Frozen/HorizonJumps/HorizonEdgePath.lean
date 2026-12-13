module

public import KPZHorizon.Frozen.Horizon.HorizonPath
public import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory

namespace KPZHorizon

def horizonEdgePath (F : HorizonPath) (x y : ℝ) :
    PathLaws.Cadlag.CadlagPath ℝ :=
  ⟨fun alpha => F.1 alpha y - F.1 alpha x,
    F.2.continuous_comp
      (show Continuous (fun f : C(ℝ, ℝ) => f y - f x) from by fun_prop)⟩

end KPZHorizon

end
