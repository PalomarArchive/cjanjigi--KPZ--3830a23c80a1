-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedSigma
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpointCompact
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedExceptionalSlopes
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox
public import KPZErgodicity.Frozen.Main.ExtendedLineLimit.IsLineSourceRatio
public import KPZErgodicity.Main.Provider.ExtendedLineLimit.ExtendedRatioLimits

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

theorem extended_ratio_limits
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
    (hF : is_dense_signed_extension ν F) :
    ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E,
        (∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
          (∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
            ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
              ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
                is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
                is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
                ratio ≤ (1 + eps) ^ 2 * upper ∧
                (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) ∧
          (∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
            ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
              ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
                is_line_source_ratio (Z p.1) f r q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
                is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
                ratio ≤ (1 + eps) ^ 3 * upper ∧
                (1 + eps) ^ (-4 : ℤ) * lower ≤ ratio)) ∧
        (∀ lam : ℝ, lam ∉ extendedExceptionalSlopes (F p) →
          ∃ hlam : lam ∈ equalSignDomain (F p),
            (∀ C eps : ℝ, 0 < C → 0 < eps →
              ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
                ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
                  ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                    is_point_source_ratio (Z p.1) r z q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                    |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps) ∧
            (∀ f : AppendixC.InitialDatum, f ∈ AppendixC.initialDataClass lam →
              ∀ C eps : ℝ, 0 < C → 0 < eps →
                ∃ R : ℝ, R < 0 ∧ ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R →
                  ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                    is_line_source_ratio (Z p.1) f r q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                    |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
