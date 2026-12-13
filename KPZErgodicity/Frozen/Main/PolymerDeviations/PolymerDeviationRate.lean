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
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationMesh

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def polymerDeviationRate (k : ℕ) (τ : PolymerDeviationMesh k)
    (lam : ℝ) (u : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k,
    (((Fin.cons (α := fun _ => ℝ) 0 u i.succ -
      Fin.cons (α := fun _ => ℝ) 0 u i.castSucc) /
      (τ.1 i.succ - τ.1 i.castSucc) + lam) ^ 2 *
        (τ.1 i.succ - τ.1 i.castSucc))

end KPZErgodicity

end
