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
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrementPath
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartValue

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

noncomputable def finiteStartIncrements (S T : ℝ) (hst : S ≤ T)
    (u : BrownianStartSolution) : FiniteStartIncrementPath T where
  toFun p := Real.log (brownianStartValue S u p.2.1 (hst.trans p.2.1.2) p.2.2) -
    Real.log (brownianStartValue S u p.1.1 (hst.trans p.1.1.2) p.1.2)
  continuous_toFun := by
    apply Continuous.sub
    · exact (u.1.continuous.comp (by fun_prop)).log (fun p => (u.2
        (⟨p.2.1.1 - S, sub_nonneg.mpr (hst.trans p.2.1.2)⟩, p.2.2)).ne')
    · exact (u.1.continuous.comp (by fun_prop)).log (fun p => (u.2
        (⟨p.1.1.1 - S, sub_nonneg.mpr (hst.trans p.1.1.2)⟩, p.1.2)).ne')

end KPZErgodicity

end
