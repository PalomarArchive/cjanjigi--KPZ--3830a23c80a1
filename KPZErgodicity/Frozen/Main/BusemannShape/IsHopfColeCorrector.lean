module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.CocycleDrift.CocycleTimeSlope

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def is_hopf_cole_corrector (z : GreensCDRP.NormalizedGreenFunction)
    (p : ℝ) (v : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ (s t y : ℝ) (hst : s < t),
    GreensCDRP.she_solution_value z 1 s t y hst
      (fun x => Real.exp (-v (s,x) - p * x + cocycleTimeSlope p * s))
      (Real.exp (-v (t,y) - p * y + cocycleTimeSlope p * t))

end KPZErgodicity

end
