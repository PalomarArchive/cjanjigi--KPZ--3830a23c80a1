module

public import GreensCDRP.Polymer.PathLaw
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
public import KPZErgodicity.Frozen.Main.PolymerOrder.IncreasingBorelPathTest

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def polymer_path_stoch_le (s t : ℝ) (Q R : GreensCDRP.PathLaw s t) : Prop :=
  GreensCDRP.StochLE Q.toMeasure R.toMeasure ∧
    ∀ F : GreensCDRP.Path s t → ℝ, increasing_borel_path_test s t F →
      Integrable F Q.toMeasure ∧ Integrable F R.toMeasure ∧
        (∫ X, F X ∂Q.toMeasure) ≤ ∫ X, F X ∂(R.toMeasure)

end KPZErgodicity

end
