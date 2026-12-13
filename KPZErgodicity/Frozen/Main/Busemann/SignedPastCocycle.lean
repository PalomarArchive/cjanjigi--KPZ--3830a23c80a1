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
public import KPZErgodicity.Frozen.Main.Busemann.BusemannPastPoint

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def signedPastCocycle (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign)
    (T : ℝ) : C(BusemannPastPoint T × BusemannPastPoint T, ℝ) :=
  ⟨fun q => b lam sig ((q.1.1.1,q.1.2),(q.2.1.1,q.2.2)),
    (b lam sig).continuous.comp (by fun_prop)⟩

end KPZErgodicity

end
