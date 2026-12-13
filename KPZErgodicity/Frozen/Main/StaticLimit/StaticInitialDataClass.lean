module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.G1
public import KPZErgodicity.Frozen.AppendixC.InitialData.G2
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import KPZErgodicity.Frozen.Main.StaticData.LocallyBoundedAboveLog

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

def staticInitialDataClass (lam : ℝ) : Set (ℝ → AppendixC.PositiveReal) :=
  {g | Measurable g ∧ locally_bounded_above_log g ∧
    (0 < lam → AppendixC.g1 g lam) ∧
    (lam < 0 → AppendixC.g2 g lam) ∧
    (lam = 0 → AppendixC.g3 g)}

end KPZErgodicity

end
