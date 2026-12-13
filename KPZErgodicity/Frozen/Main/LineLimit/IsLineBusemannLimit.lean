module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def is_line_busemann_limit (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : equalSignDomain b) (f : AppendixC.InitialDatum) : Prop :=
  ∀ C eps : ℝ, 0 < C → 0 < eps →
    ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
      ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
        is_line_source_ratio z f r q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
        |ratio - Real.exp (unsignedBusemann b lam q)| < eps

end KPZErgodicity

end
