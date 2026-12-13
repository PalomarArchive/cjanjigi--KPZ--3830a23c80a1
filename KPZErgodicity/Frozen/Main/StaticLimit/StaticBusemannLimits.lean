-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.LineLimit.IsLineBusemannLimit
public import KPZErgodicity.Frozen.Main.StaticLimit.StaticInitialDataClass
public import KPZErgodicity.Main.Provider.StaticLimit.StaticBusemannLimits

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

theorem static_busemann_limits
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, ∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∃ hlam : lam ∈ equalSignDomain (B ω),
          ∀ g ∈ staticInitialDataClass lam,
            is_line_busemann_limit (Z ω) (B ω) ⟨lam,hlam⟩ (AppendixC.stationaryDatum g) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
