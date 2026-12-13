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
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerTime
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerTimeFilter

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def is_polymer_ratio_limit (z : GreensCDRP.NormalizedGreenFunction)
    (t y s x : ℝ) (X : BackwardPolymerPath t) (value : ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∀ᶠ r : BackwardPolymerTime t in backwardPolymerTimeFilter t,
    ∃ ratio : ℝ,
      is_point_source_ratio z r.1 (X ⟨r.1, r.2.1⟩) t y s x ratio ∧
      |ratio - value| < eps

end KPZErgodicity

end
