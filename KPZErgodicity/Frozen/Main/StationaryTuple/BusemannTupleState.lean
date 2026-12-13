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
public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleDomain

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def busemannTupleState {n : ℕ} (lam : Fin n → ℝ)
    (b : busemannTupleDomain lam) (t : ℝ) : Fin n → AppendixCExtension.State :=
  fun i => ⟨⟨fun x => Real.exp (b.1 (lam i) .minus ((t,0),(t,x))),
    (b.2.2 t i).1⟩, (b.2.2 t i).2⟩

end KPZErgodicity

end
