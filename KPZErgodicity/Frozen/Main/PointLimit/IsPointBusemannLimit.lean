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
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def is_point_busemann_limit (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : equalSignDomain b) : Prop :=
  ∀ C eps : ℝ, 0 < C → 0 < eps →
    ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
      ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + lam.1| < delta →
        ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
          is_point_source_ratio z r w q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
          |ratio - Real.exp (unsignedBusemann b lam q)| < eps

end KPZErgodicity

end
