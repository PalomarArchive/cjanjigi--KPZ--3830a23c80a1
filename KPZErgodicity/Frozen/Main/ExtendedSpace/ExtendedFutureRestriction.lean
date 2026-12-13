module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawSpace
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

def extendedFutureRestriction {Ω : Type*} (D : Set ℝ) (T : ℝ)
    (p : ExtendedSpace Ω D) : FiniteStartLawSpace Ω D T :=
  (p.1, fun lam => ⟨fun q => p.2 lam ((q.1.1.1,q.1.2),(q.2.1.1,q.2.2)),
    (p.2 lam).continuous.comp (by fun_prop)⟩)

end KPZErgodicity

end
