module

public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun

@[expose] public section

open PathLaws.Queues

universe u

namespace KPZHorizon

abbrev pastOutputIncrementSigma {Ω : Type u} (R D : Ω → PinnedPath) (y : ℝ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun (ω : Ω) (x : Set.Iic y) =>
      (R ω (x : ℝ) - R ω y, D ω (x : ℝ) - D ω y))
    (inferInstance : MeasurableSpace (Set.Iic y → ℝ × ℝ))

end KPZHorizon

end
