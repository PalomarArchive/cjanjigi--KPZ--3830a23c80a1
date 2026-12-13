module

public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import GreensCDRP.Frozen.Assumptions.TimeBandL2

@[expose] public section

namespace GreensCDRP

open MeasureTheory

@[instance_reducible]
def noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (a b : EReal) (hab : a < b) :
    MeasurableSpace Ω :=
  (⨆ f ∈ timeBandL2 a b hab, MeasurableSpace.comap (W f) inferInstance) ⊔
    nullSigmaAlgebra P

end GreensCDRP

end
