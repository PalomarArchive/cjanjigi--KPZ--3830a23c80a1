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
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import KPZErgodicity.Frozen.AppendixC.InitialData.NonpositiveTime
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum
public import KPZErgodicity.Frozen.Main.StaticData.InitialDatumSliceMeasure
public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw
public import KPZErgodicity.Frozen.Main.PolymerLimits.FinitePolymerWindowLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def line_polymer_window_limit (z : GreensCDRP.NormalizedGreenFunction)
    (s t y : ℝ) (hst : s < t) (f : AppendixC.InitialDatum)
    (Q : BackwardPolymerLaw t) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ R : ℝ, R < min s 0 ∧
    ∀ r : AppendixC.NonpositiveTime, r.1 ≤ R → ∃ hrs : r.1 < s,
      ∃ M : GreensCDRP.PathLaw r.1 t,
        is_icm_dirac_polymer z r.1 t (hrs.trans hst) (initialDatumSliceMeasure f r) y M ∧
        AppendixC.variationNorm (finitePolymerWindowLaw r.1 s t hrs.le M)
          (backwardPolymerWindowLaw s t Q) < eps

end KPZErgodicity

end
