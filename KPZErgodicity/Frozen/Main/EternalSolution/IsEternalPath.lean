module

public import KPZErgodicity.Frozen.Main.EternalSolution.NormalizedEternalPath
public import KPZErgodicity.Frozen.Main.Evolution.SheDensity
public import GreensCDRP.Frozen.SHE.SheSolutionValue

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def is_eternal_path (z : GreensCDRP.NormalizedGreenFunction)
    (u : NormalizedEternalPath) : Prop :=
  ∀ (s t : ℝ) (hst : s ≤ t) (x : ℝ),
    sheDensity z t s hst (fun y => ENNReal.ofReal ((u.1 s).1 y)) x =
      ENNReal.ofReal ((u.1 t).1 x) ∧
    ∀ h : s < t,
      GreensCDRP.she_solution_value z 1 s t x h (u.1 s).1 ((u.1 t).1 x)

end KPZErgodicity

end
