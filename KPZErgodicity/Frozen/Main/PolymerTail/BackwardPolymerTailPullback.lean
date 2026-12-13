module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Polymer.PathLaw
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPast
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerTailEvent

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def backwardPolymerTailPullback (r t : ℝ) (hrt : r ≤ t)
    (A : BackwardPolymerTailEvent r) : Set (BackwardPolymerPath t) :=
  backwardPolymerPast r t hrt ⁻¹' A.1

end KPZErgodicity

end
