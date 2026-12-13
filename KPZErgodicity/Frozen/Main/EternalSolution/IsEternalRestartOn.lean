module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase
public import KPZErgodicity.Frozen.AppendixC.Extension.InstBorelSpaceState
public import KPZErgodicity.Frozen.Main.EternalSolution.NormalizedEternalPath
public import GreensCDRP.Frozen.SHE.SheSolutionValue

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def is_eternal_restart_on {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (T : Set ℝ) (f : Ω → AppendixCExtension.State)
    (u : Ω → NormalizedEternalPath) (ω : Ω) : Prop :=
  ∀ s ∈ T, ∀ hs0 : s < 0, ∃ d : ℝ,
      GreensCDRP.she_solution_value (M.green ω) 1 s 0 0 hs0
        (f (B.theta s ω)).1.1 d ∧
      ∀ (t : ℝ) (hst : s < t) (x : ℝ), ∃ n : ℝ,
        GreensCDRP.she_solution_value (M.green ω) 1 s t x hst
          (f (B.theta s ω)).1.1 n ∧
        ((u ω).1 t).1 x = n / d

end KPZErgodicity

end
