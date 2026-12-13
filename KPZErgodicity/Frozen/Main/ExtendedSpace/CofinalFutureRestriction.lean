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
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawRestriction
public import KPZErgodicity.Frozen.Main.ExtendedSpace.CofinalFutureCut

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

def cofinalFutureRestriction {Ω : Type*} (D : Set ℝ) (m n : ℕ) (hmn : m ≤ n) :
    FiniteStartLawSpace Ω D (cofinalFutureCut n) →
      FiniteStartLawSpace Ω D (cofinalFutureCut m) :=
  finiteStartLawRestriction D (cofinalFutureCut n) (cofinalFutureCut m)
    (neg_le_neg (Nat.cast_le.mpr hmn))

end KPZErgodicity

end
