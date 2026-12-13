module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

@[instance_reducible]
noncomputable def initialFiltration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω)
    (X₀ : Ω → C(ℝ, ℝ)) (s : ℝ) :
    (t : ℝ) → s ≤ t → MeasurableSpace Ω :=
  fun t _ => if hst : s < t then
    MeasurableSpace.comap X₀ inferInstance ⊔
      GreensCDRP.noiseSigma P W (s : EReal) (t : EReal)
        (EReal.coe_lt_coe_iff.2 hst)
    else MeasurableSpace.comap X₀ inferInstance ⊔ GreensCDRP.nullSigmaAlgebra P

end KPZInvariance
