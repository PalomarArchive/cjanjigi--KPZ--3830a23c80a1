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
public import KPZErgodicity.Frozen.Main.SignedCocycle.EqualSignDomain

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def busemannTupleDomain {n : ℕ} (lam : Fin n → ℝ) : Set SignedCocycle :=
  {b | (∀ i, lam i ∈ equalSignDomain b) ∧
    ∀ (t : ℝ) (i : Fin n),
      (fun x => Real.exp (b (lam i) .minus ((t,0),(t,x)))) ∈ GreensCDRP.cicm ∧
      Real.exp (b (lam i) .minus ((t,0),(t,0))) = 1}

end KPZErgodicity

end
