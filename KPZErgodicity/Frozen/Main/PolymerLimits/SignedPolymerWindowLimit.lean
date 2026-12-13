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
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

def signed_polymer_window_limit (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (s t y lam : ℝ) (side : BusemannSign)
    (Q : BackwardPolymerLaw t) : Prop :=
  ∀ (sig : BusemannSign) (eps : ℝ), 0 < eps →
    ∀ᶠ mu : ℝ in (match side with | .minus => 𝓝[<] lam | .plus => 𝓝[>] lam),
      ∀ R : BackwardPolymerLaw t, is_backward_polymer z b mu sig t y R →
        AppendixC.variationNorm (backwardPolymerWindowLaw s t R)
          (backwardPolymerWindowLaw s t Q) < eps

end KPZErgodicity

end
