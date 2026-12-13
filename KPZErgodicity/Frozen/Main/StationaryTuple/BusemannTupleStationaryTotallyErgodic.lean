-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.Extension.InstMeasurableSpaceState
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Prod
public import ErgodicTheory.AEFactor
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleDomain
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleSampleMeasure
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTuplePathLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleProfilePathLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleStationaryTotallyErgodic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

theorem busemann_tuple_stationary_totally_ergodic
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
      {ω | B ω ∈ busemannTupleDomain lam} ∧
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (busemannTupleSampleMeasure P.1 B lam) ∧
    IsProbabilityMeasure (busemannTuplePathLaw P.1 B lam) ∧
    IsProbabilityMeasure (busemannTupleProfilePathLaw P.1 B lam) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) (busemannTuplePathLaw P.1 B lam)
      (busemannTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (busemannTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (busemannTupleProfilePathLaw P.1 B lam) (busemannTupleProfilePathLaw P.1 B lam)) ∧
    ∀ r : ℝ, r ≠ 0 →
      Ergodic (tupleTimeShift r) (busemannTupleProfilePathLaw P.1 B lam) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.busemann_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB n lam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
