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
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerFamily
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerPastLaw
public import KPZErgodicity.Frozen.Main.PolymerTail.BackwardPolymerRootBox

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def backwardPolymerPastDiameter (Q : BackwardPolymerFamily)
    (C : ℝ≥0) (r : Set.Iic (-(C : ℝ))) : ℝ :=
  ⨆ p : BackwardPolymerRootBox C, ⨆ q : BackwardPolymerRootBox C,
    AppendixC.variationNorm
      (backwardPolymerPastLaw r.1 p.1.1 (r.2.trans p.1.2.1) (Q p.1.1 p.2.1))
      (backwardPolymerPastLaw r.1 q.1.1 (r.2.trans q.1.2.1) (Q q.1.1 q.2.1))

end KPZErgodicity

end
