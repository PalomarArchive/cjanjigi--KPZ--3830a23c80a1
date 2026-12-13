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
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationScale
public import KPZErgodicity.Frozen.Main.PolymerDeviations.PolymerDeviationLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

noncomputable def polymerDeviationLogProbability (t : ℝ) (k : ℕ)
    (τ : PolymerDeviationMesh k) (r : PolymerDeviationScale t k τ)
    (Q : BackwardPolymerLaw t) (A : Set (Fin k → ℝ)) : EReal :=
  ((|r.1|⁻¹ : ℝ) : EReal) * ENNReal.log ((polymerDeviationLaw t k τ r Q).toMeasure A)

end KPZErgodicity

end
