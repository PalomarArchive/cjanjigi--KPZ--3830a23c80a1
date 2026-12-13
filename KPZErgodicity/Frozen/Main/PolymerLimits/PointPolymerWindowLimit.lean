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
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw
public import KPZErgodicity.Frozen.Main.PolymerLimits.FinitePolymerWindowLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def point_polymer_window_limit (z : GreensCDRP.NormalizedGreenFunction)
    (s t y : ℝ) (hst : s < t) (p : Set.Iic t → ℝ)
    (Q : BackwardPolymerLaw t) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ R : ℝ, R < s ∧
    ∀ r : Set.Iio s, r.1 ≤ R → ∃ M : GreensCDRP.PathLaw r.1 t,
      GreensCDRP.IsP2PPolymer z 1 r.1 (p ⟨r.1, (r.2.trans hst).le⟩) t y
        (r.2.trans hst) M ∧
      AppendixC.variationNorm (finitePolymerWindowLaw r.1 s t r.2.le M)
        (backwardPolymerWindowLaw s t Q) < eps

end KPZErgodicity

end
