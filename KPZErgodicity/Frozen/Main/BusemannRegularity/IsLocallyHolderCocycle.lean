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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

def is_locally_holder_cocycle (b : ContinuousCocycle) (alpha gamma : ℝ) : Prop :=
  ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ r ∈ K,
      |b q - b r| ≤ C *
        (|q.1.1 - r.1.1| ^ alpha + |q.2.1 - r.2.1| ^ alpha +
          |q.1.2 - r.1.2| ^ gamma + |q.2.2 - r.2.2| ^ gamma)

end KPZErgodicity

end
