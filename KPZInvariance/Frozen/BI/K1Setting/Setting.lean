module

public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

structure Setting {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  W : GreensCDRP.SpaceTimeNoise Ω
  B : Ω → C(ℝ, ℝ)
  white_noise : GreensCDRP.IsWhiteNoise P W
  brownian : PathLaws.IsTwoSidedBrownianReal B P
  independent : IndepFun B (fun ω h => W h ω) P

end KPZInvariance
