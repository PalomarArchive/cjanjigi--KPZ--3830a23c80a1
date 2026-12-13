module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.ICM
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianTiltFamily
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

def is_brownian_start_solution (z : GreensCDRP.NormalizedGreenFunction)
    (B : C(ℝ, ℝ)) (lam S : ℝ) (u : BrownianStartSolution) : Prop :=
  (∀ x : ℝ, u.1 (⟨0, le_rfl⟩, x) = (brownianTiltFamily B lam).1 x) ∧
  ∀ (r : ℝ) (hr : 0 < r) (x : ℝ),
    GreensCDRP.she_solution_value z 1 S (S + r) x (lt_add_of_pos_right S hr)
      (brownianTiltFamily B lam).1 (u.1 (⟨r, hr.le⟩, x))

end KPZErgodicity

end
