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
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBusemann
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpointCompact
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Main.Provider.CrossTimeBounds.CrossTimeFlankBounds

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

theorem cross_time_flank_bounds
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∃ delta : (kappa mu : D) → (kappa : ℝ) < mu →
        (eps C tau : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      ∀ᵐ p ∂extendedProbability ν,
        ∀ (kappa mu : D) (hkm : (kappa : ℝ) < mu)
          (eps C tau : Set.Ioi (0 : ℝ)),
          ∃ R : Set.Iio (-C.1),
            ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps.1) ((mu : ℝ) - eps.1),
              (∀ s ∈ Set.Icc (-C.1) C.1, ∀ x ∈ Set.Icc (-C.1) C.1,
                ∀ (t y : ℝ) (hst : s < t), ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C tau).1 →
                    ∃ ratio sum : ℝ,
                      is_point_source_ratio (Z p.1) r z s x t y ratio ∧
                      is_flank_recovery_sum (Z p.1)
                        (extendedBusemann p mu) (extendedBusemann p kappa)
                        ⟨(s,x,t,y),hst⟩ sum ∧ ratio ≤ (1 + eps.1) * sum) ∧
              (∀ q ∈ recoveryEndpointCompact C.1 tau.1,
                ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C tau).1 →
                    ∃ ratio sum : ℝ,
                      is_point_source_ratio (Z p.1) r z
                        q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                      is_flank_recovery_sum (Z p.1)
                        (extendedBusemann p kappa) (extendedBusemann p mu) q sum ∧
                      ((1 + eps.1) ^ 2)⁻¹ * sum ≤ ratio) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.cross_time_flank_bounds_provider ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
