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
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationMesh
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationRate
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationScaleFilter
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationLogProbability

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

def polymer_finite_dimensional_ldp (t : ℝ) (k : ℕ) (τ : PolymerDeviationMesh k)
    (lam : ℝ) (Q : BackwardPolymerLaw t) : Prop :=
  (∀ A : Set (Fin k → ℝ), IsOpen A →
    -(⨅ u ∈ A, (polymerDeviationRate k τ lam u : EReal)) ≤
      Filter.liminf (fun r => polymerDeviationLogProbability t k τ r Q A)
        (polymerDeviationScaleFilter t k τ)) ∧
  (∀ A : Set (Fin k → ℝ), IsClosed A →
    Filter.limsup (fun r => polymerDeviationLogProbability t k τ r Q A)
      (polymerDeviationScaleFilter t k τ) ≤
        -(⨅ u ∈ A, (polymerDeviationRate k τ lam u : EReal)))

end KPZErgodicity

end
