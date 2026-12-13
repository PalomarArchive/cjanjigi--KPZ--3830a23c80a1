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
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Frozen.Main.GreenReconstruction.RationalCocycleEndpoint

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def is_dense_green_ratio_limit (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℚ) (b : ContinuousCocycle) : Prop :=
  ∀ q : (ℚ × ℚ) × (ℚ × ℚ), ∃ v : ℕ → ℝ,
    (∀ᶠ (n : ℕ) in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) (q.1.1 : ℝ) (q.1.2 : ℝ)
        (q.2.1 : ℝ) (q.2.2 : ℝ) (v n)) ∧
    Tendsto v atTop (𝓝 (Real.exp (b (rationalCocycleEndpoint q))))

end KPZErgodicity

end
