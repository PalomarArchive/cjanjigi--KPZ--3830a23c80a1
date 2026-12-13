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
public import KPZErgodicity.Frozen.Main.Busemann.BusemannEternalDomain

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable def busemannEternalSolution (z : GreensCDRP.NormalizedGreenFunction)
    (b : busemannEternalDomain z) (lam : ℝ) (sig : BusemannSign) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => Real.exp (b.1 lam sig ((0,0),p)),
    Real.continuous_exp.comp ((b.1 lam sig).continuous.comp (by fun_prop))⟩

end KPZErgodicity

end
