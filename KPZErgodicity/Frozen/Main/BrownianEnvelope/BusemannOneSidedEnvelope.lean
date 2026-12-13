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
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def busemann_one_sided_envelope (b : SignedCocycle)
    (lam0 : {lam0 : ℝ // 0 < lam0}) : Prop :=
  ∀ lam : ℝ, lam0.1 ≤ lam → ∀ (sig : BusemannSign) (y : ℝ), 0 ≤ y →
    |b lam sig ((0,0),(0,y)) - lam * y| ≤ 1 + (Real.log lam + 1) * y

end KPZErgodicity

end
