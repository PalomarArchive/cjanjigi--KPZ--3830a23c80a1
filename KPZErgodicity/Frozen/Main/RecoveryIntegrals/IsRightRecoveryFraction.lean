module

public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpoint
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryCutoff
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsRightRecoveryIntegral

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

def is_right_recovery_fraction (z : GreensCDRP.NormalizedGreenFunction)
    (b : ContinuousCocycle) (M : ℝ≥0) (q : RecoveryEndpoint) (value : ℝ) : Prop :=
  let g := signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2
  AppendixC.positive_finite_integral g (Set.Ici q.1.2.1) ∧
  ∃ numerator denominator : ℝ,
    is_right_recovery_integral z b (M : RecoveryCutoff) q numerator ∧
    is_right_recovery_integral z b ⊤ q denominator ∧ value = numerator / denominator

end KPZErgodicity

end
