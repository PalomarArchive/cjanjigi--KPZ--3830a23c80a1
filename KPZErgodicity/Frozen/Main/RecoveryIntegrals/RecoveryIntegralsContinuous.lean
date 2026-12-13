-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpoint
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryCutoff
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsRightRecoveryIntegral
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsLeftRecoveryIntegral
public import KPZErgodicity.Main.Provider.RecoveryIntegrals.RecoveryIntegralsContinuous

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped NNReal

theorem recovery_integrals_continuous
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) (M : RecoveryCutoff) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : ℝ) (sig : BusemannSign),
      ∃ right left : C(RecoveryEndpoint, ℝ), ∀ q : RecoveryEndpoint,
        is_right_recovery_integral (Z p.1) (F p lam sig) M q (right q) ∧
        is_left_recovery_integral (Z p.1) (F p lam sig) M q (left q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.recovery_integrals_continuous_provider ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed F hF M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
