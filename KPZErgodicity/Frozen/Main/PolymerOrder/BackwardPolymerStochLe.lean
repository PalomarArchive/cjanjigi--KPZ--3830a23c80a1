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
public import GreensCDRP.Frozen.Assumptions.StochLE
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerPath
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.PolymerOrder.IncreasingBorelBackwardPathTest

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def backward_polymer_stoch_le (t : ℝ) (Q R : BackwardPolymerLaw t) : Prop :=
  ∀ F : BackwardPolymerPath t → ℝ, increasing_borel_backward_path_test t F →
    Integrable F Q.toMeasure ∧ Integrable F R.toMeasure ∧
      (∫ X, F X ∂Q.toMeasure) ≤ ∫ X, F X ∂(R.toMeasure)

end KPZErgodicity

end
