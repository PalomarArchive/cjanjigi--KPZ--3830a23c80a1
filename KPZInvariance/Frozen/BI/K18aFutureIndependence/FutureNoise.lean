module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.TimeBandL2

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

def futureNoise {Ω : Type*} (W : GreensCDRP.SpaceTimeNoise Ω) (t : ℝ) :
    Ω → (↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) → ℝ) :=
  fun ω h => W h.1 ω

end KPZInvariance
