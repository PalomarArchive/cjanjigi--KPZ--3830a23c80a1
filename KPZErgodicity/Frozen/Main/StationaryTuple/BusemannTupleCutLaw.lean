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
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleState
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleSample
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleSampleMeasure
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreenDomain
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleFutureGreen

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def busemannTupleCutLaw {n : ℕ} (P : Measure HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (lam : Fin n → ℝ) (T : ℝ) :
    Measure ((Fin n → AppendixCExtension.State) × C(TupleFutureGreenDomain T, ℝ)) :=
  Measure.map (fun ω : BusemannTupleSample P B lam =>
    (busemannTupleState lam ⟨B ω.1, ω.2⟩ T, tupleFutureGreen (Z ω.1) T))
    (busemannTupleSampleMeasure P B lam)

end KPZErgodicity

end
