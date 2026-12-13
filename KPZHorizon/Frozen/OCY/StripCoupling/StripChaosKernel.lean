module
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def stripChaosKernel (k : ℕ) (mn : LevelInterval)
    (xy : OrderedEndpoints) (z : Fin k → ℝ × ℝ) : ℝ :=
  sdChaosKernel k mn xy (fun i => (⌊(z i).1⌋, (z i).2))

end KPZHorizon

end
