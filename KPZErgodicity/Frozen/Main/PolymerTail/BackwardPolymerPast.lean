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

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def backwardPolymerPast (r t : ℝ) (hrt : r ≤ t) (X : BackwardPolymerPath t) :
    BackwardPolymerPath r :=
  X.comp ⟨fun u => ⟨u.1, u.2.trans hrt⟩, continuous_subtype_val.subtype_mk _⟩

end KPZErgodicity

end
