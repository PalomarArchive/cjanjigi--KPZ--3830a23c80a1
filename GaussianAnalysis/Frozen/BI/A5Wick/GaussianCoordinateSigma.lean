module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section



namespace GaussianAnalysis

@[instance_reducible] def gaussianCoordinateSigma {H Ω : Type*} {ι : Type*} (W : H → Ω → ℝ)
    (e : ι → H) : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (W (e i)) (borel ℝ)

end GaussianAnalysis

end
