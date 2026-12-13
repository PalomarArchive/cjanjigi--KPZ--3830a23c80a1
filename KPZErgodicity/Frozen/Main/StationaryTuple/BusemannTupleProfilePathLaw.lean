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
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTuplePathLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def busemannTupleProfilePathLaw {n : ℕ} (P : Measure HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle) (lam : Fin n → ℝ) :
    Measure (ℝ → Fin n → AppendixCExtension.Profile) :=
  Measure.map (fun p : ℝ → Fin n → AppendixCExtension.State =>
    fun t i => (p t i).1) (busemannTuplePathLaw P B lam)

end KPZErgodicity

end
