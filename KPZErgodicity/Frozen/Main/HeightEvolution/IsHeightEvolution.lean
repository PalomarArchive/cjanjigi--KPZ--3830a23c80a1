module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import GreensCDRP.Frozen.Assumptions.CKPZ
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import KPZErgodicity.Frozen.Main.HeightEvolution.BorelHeight
public import KPZErgodicity.Frozen.Main.HeightEvolution.IsHeightEvolutionAt

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

def is_height_evolution (z : GreensCDRP.NormalizedGreenFunction)
    (t s : ℝ) (hst : s ≤ t) (f : BorelHeight) (g : ℝ → ℝ) : Prop :=
  ∀ y : ℝ, is_height_evolution_at z t y s hst f (g y)

end KPZErgodicity

end
