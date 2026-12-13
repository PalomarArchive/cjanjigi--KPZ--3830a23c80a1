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
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerTime
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerTimeFilter

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def has_backward_slope (t : ℝ) (p : Set.Iic t → ℝ) (lam : ℝ) : Prop :=
  Tendsto (fun r : BackwardPolymerTime t => p ⟨r.1, r.2.1⟩ / r.1)
    (backwardPolymerTimeFilter t) (𝓝 (-lam))

end KPZErgodicity

end
