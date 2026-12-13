module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.Environment

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

def sdRows {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ)) (mn : LevelInterval)
    (j : Set.Icc mn.1.1 mn.1.2) : Ω → C(ℝ, ℝ) :=
  B j.1

end KPZHorizon

end
