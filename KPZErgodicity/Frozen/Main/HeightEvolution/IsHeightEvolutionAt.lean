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
public import GreensCDRP.Frozen.SHE.SheGreen
public import KPZErgodicity.Frozen.Main.HeightEvolution.BorelHeight
public import KPZErgodicity.Frozen.Main.HeightEvolution.HeightInitialMeasure

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

noncomputable def is_height_evolution_at (z : GreensCDRP.NormalizedGreenFunction)
    (t y s : ℝ) (hst : s ≤ t) (f : BorelHeight) (hgt : ℝ) : Prop := by
  classical
  exact if h : s = t then hgt = f.val y else
    Integrable (fun x => GreensCDRP.sheGreen z 1
      ⟨(s, x, t, y), lt_of_le_of_ne hst h⟩ *
      Real.exp (f.val x)) ∧
    0 < GreensCDRP.superposition z 1 s t y (lt_of_le_of_ne hst h)
      (heightInitialMeasure f) ∧
    GreensCDRP.superposition z 1 s t y (lt_of_le_of_ne hst h)
      (heightInitialMeasure f) < ⊤ ∧
    hgt = Real.log (GreensCDRP.superposition z 1 s t y
      (lt_of_le_of_ne hst h) (heightInitialMeasure f)).toReal

end KPZErgodicity

end
