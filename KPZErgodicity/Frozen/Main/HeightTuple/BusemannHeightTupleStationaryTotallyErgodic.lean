-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Topology.CKPZ.ExpLog
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Comap
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleDomain
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTuple
public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTuplePathLaw
public import KPZErgodicity.Frozen.Main.HeightTuple.IsInvariantHeightTupleInitial
public import KPZErgodicity.Frozen.Main.HeightTuple.BusemannHeightTuplePathLaw
public import KPZErgodicity.Frozen.Main.HeightTuple.BusemannHeightTupleLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Main.Provider.HeightTuple.BusemannHeightTupleStationaryTotallyErgodic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem busemann_height_tuple_stationary_totally_ergodic
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (n : ℕ) (lam : Fin n → ℝ) :
    (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam) ∧
    IsProbabilityMeasure (busemannHeightTupleLaw P.1 B lam 0) ∧
    IsProbabilityMeasure (busemannHeightTuplePathLaw P.1 B lam) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (busemannHeightTuplePathLaw P.1 B lam) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    (∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (busemannHeightTuplePathLaw P.1 B lam)) ∧
    ∃ M : AppendixCExtension.SHEModel (NullMeasurableSpace HermiteSobolev.HDual P.1),
      M.probability = HermiteSobolev.completedMeasure P.1 ∧ M.noise = W ∧ M.green = Z ∧
      is_invariant_height_tuple_initial M (busemannHeightTupleLaw P.1 B lam 0) ∧
      Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t)
        (busemannHeightTuplePathLaw P.1 B lam) =
          heightTuplePathLaw M (busemannHeightTupleLaw P.1 B lam 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
