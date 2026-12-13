module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

@[instance_reducible]
def initialPastSigma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (B : Ω → C(ℝ, ℝ))
    (s t : ℝ) (hst : s < t) : MeasurableSpace Ω :=
  MeasurableSpace.comap B inferInstance ⊔
    GreensCDRP.noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst)

end KPZInvariance
