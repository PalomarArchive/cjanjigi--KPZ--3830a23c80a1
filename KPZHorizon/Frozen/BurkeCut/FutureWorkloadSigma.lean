module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

universe u

namespace KPZHorizon

abbrev futureWorkloadSigma {Ω : Type u} (Q : Ω → C(ℝ, ℝ)) (y : ℝ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun (ω : Ω) (t : Set.Ici y) => Q ω (t : ℝ))
    (inferInstance : MeasurableSpace (Set.Ici y → ℝ))

end KPZHorizon

end
