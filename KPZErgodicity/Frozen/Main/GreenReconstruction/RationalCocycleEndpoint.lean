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
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def rationalCocycleEndpoint (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (((q.1.1 : ℝ), (q.1.2 : ℝ)), ((q.2.1 : ℝ), (q.2.2 : ℝ)))

end KPZErgodicity

end
