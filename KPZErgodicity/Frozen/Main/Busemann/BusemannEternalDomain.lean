module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def busemannEternalDomain (z : GreensCDRP.NormalizedGreenFunction) : Set SignedCocycle :=
  {b | (∀ (lam : ℝ) (sig : BusemannSign), b lam sig ((0,0),(0,0)) = 0) ∧
    ∀ (lam : ℝ) (sig : BusemannSign) (s t x : ℝ) (hst : s < t),
      GreensCDRP.she_solution_value z 1 s t x hst
        (fun y => Real.exp (b lam sig ((0,0),(s,y))))
        (Real.exp (b lam sig ((0,0),(t,x))))}

end KPZErgodicity

end
