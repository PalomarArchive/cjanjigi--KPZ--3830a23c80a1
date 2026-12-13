module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.ZSd

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def ySd (B : Environment) (γ : InverseTemperature)
    (mn : LevelInterval) (xy : OrderedEndpoints) : ℝ :=
  Real.exp (-(xy.1.2 - xy.1.1) - γ.1 ^ 2 / 2 * (xy.1.2 - xy.1.1)) *
    (zSd B γ mn xy).1

end KPZHorizon

end
