module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.ProbabilitySpace.NullSigma

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory

@[instance_reducible] def noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : L2 → Ω → ℝ) : MeasurableSpace Ω :=
  (⨆ f : L2, MeasurableSpace.comap (W f) (borel ℝ)) ⊔ nullSigma P

end HermiteSobolev

end

end
