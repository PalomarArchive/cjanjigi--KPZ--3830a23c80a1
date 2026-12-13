module

public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.EternalSolution.IsEternalPath
public import KPZErgodicity.Frozen.Main.EternalSolution.HasEternalShiftCovariance

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def is_eternal_solution {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (u : Ω → NormalizedEternalPath) : Prop :=
  Measurable u ∧ (∀ᵐ ω ∂M.probability, is_eternal_path (M.green ω) (u ω)) ∧
    has_eternal_shift_covariance B u

end KPZErgodicity

end
