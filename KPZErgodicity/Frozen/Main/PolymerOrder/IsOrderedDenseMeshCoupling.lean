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
public import KPZErgodicity.Frozen.Main.PolymerOrder.BackwardPolymerDenseMesh

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def is_ordered_dense_mesh_coupling (t : ℝ) (D : BackwardPolymerDenseMesh t)
    (Q R : BackwardPolymerLaw t)
    (Γ : ProbabilityMeasure (BackwardPolymerPath t × BackwardPolymerPath t)) : Prop :=
  Γ.toMeasure.map Prod.fst = Q.toMeasure ∧
    Γ.toMeasure.map Prod.snd = R.toMeasure ∧
      ∀ᵐ p ∂Γ.toMeasure, ∀ r ∈ D.1, p.1 r ≤ p.2 r

end KPZErgodicity

end
