module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixB.MF
public import KPZErgodicity.Frozen.AppendixB.IsCocycle
public import KPZErgodicity.Frozen.AppendixB.IsShiftCovariant
public import KPZErgodicity.Frozen.AppendixB.CellMoment
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.CocycleDrift.CocycleTimeEdge
public import KPZErgodicity.Frozen.Main.CocycleDrift.CocycleTimeInvariant

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

def is_conditional_time_drift
    {ι : HermiteSobolev.Inclusion} {V : HermiteSobolev.L2Actions} {D : Set ℝ}
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (R : HermiteSobolev.TestActions ι V)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle) (lam : ℝ)
    (a : ExtendedSpace HermiteSobolev.HDual D → ℝ) : Prop :=
  Integrable (cocycleTimeEdge F lam .minus) (extendedProbability ν) ∧
    a =ᵐ[extendedProbability ν]
      (extendedProbability ν)[cocycleTimeEdge F lam .minus | cocycleTimeInvariant ν R]

end KPZErgodicity

end
