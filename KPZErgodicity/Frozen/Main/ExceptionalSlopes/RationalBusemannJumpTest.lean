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
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

def rational_busemann_jump_test (b : SignedCocycle) (kappa mu : ℝ) : Prop :=
  ∃ ell : ℕ+, ∀ m : ℕ+, ∃ p q : ℚ,
    kappa - 1 / (m : ℝ) < (p : ℝ) ∧ p < q ∧
    (q : ℝ) < mu + 1 / (m : ℝ) ∧ (q : ℝ) - (p : ℝ) < 1 / (m : ℝ) ∧
    b (q : ℝ) .minus ((0,0),(0,1)) - b (p : ℝ) .plus ((0,0),(0,1)) >
      1 / (ell : ℝ)

end KPZErgodicity

end
