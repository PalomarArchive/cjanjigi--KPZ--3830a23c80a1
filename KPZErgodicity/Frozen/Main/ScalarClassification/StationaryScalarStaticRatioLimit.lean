-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import RandomDynamicalSystems
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import KPZErgodicity.Frozen.AppendixD.RadonQuotient
public import KPZErgodicity.Frozen.AppendixC.Extension.Profile
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.TupleClassification.IsErgodicTupleInitial
public import KPZErgodicity.Frozen.Main.TupleClassification.HasClassLogSlopes
public import KPZErgodicity.Frozen.Main.StationaryScalar.SingletonClassLaw
public import KPZErgodicity.Frozen.Main.ScalarClassification.PositiveStaticProfile
public import KPZErgodicity.Frozen.Main.ScalarClassification.IsClassificationSlope
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Main.Provider.ScalarClassification.StationaryScalarStaticRatioLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem stationary_scalar_static_ratio_limit
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ S : QuotientEvolution (NullMeasurableSpace HermiteSobolev.HDual P.1),
      (∀ ω st q q', is_quotient_evolution (Z ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : NullMeasurableSpace HermiteSobolev.HDual P.1 ×
        AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
        is_ergodic_tuple_initial
          (Ω := NullMeasurableSpace HermiteSobolev.HDual P.1)
          (HermiteSobolev.completedMeasure P.1) S (singletonClassLaw ν) →
        ν ≠ Measure.dirac cemeteryClass →
        ν continuousClasses = 1 ∧ ∃ am ap : ℝ, am ≤ ap ∧
          (∀ᵐ q ∂ν, has_class_log_slopes q am ap) ∧
          ((am ≠ -ap ∨ am = 0 ∧ ap = 0) →
            ∃ lam : ℝ, is_classification_slope am ap lam ∧
              ∀ᵐ p : NullMeasurableSpace HermiteSobolev.HDual P.1 × AppendixD.RadonQuotient
                ∂(@Measure.prod (NullMeasurableSpace HermiteSobolev.HDual P.1)
                  AppendixD.RadonQuotient inferInstance inferInstance
                  (HermiteSobolev.completedMeasure P.1) ν),
                ∃ hlam : lam ∈ equalSignDomain (B p.1),
                  ∀ f : AppendixCExtension.Profile,
                    continuousStateClass (AppendixCExtension.normalize f) = p.2 →
                    is_line_busemann_limit (Z p.1) (B p.1) ⟨lam,hlam⟩
                      (AppendixC.stationaryDatum (positiveStaticProfile f))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
