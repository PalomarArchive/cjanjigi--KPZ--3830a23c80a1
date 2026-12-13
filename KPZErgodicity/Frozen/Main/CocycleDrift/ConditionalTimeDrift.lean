-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.CocycleDrift.CocycleTimeSlope
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsConditionalTimeDrift
public import KPZErgodicity.Main.Provider.CocycleDrift.ConditionalTimeDrift

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

theorem conditional_time_drift
    (ι : HermiteSobolev.Inclusion) (V : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι V) (P : HermiteSobolev.CanonicalMeasure ι)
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
    ∀ lam : ℝ, is_conditional_time_drift ν R F lam (fun _ => cocycleTimeSlope lam) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.conditional_time_drift_provider ι V R P W hW hrecall Z hZ BM hBM D hdense ν hconstructed F hF
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
