module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixB.MF
public import KPZErgodicity.Frozen.AppendixB.IsCocycle
public import KPZErgodicity.Frozen.AppendixB.IsShiftCovariant
public import KPZErgodicity.Frozen.AppendixB.CellMoment
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import KPZErgodicity.Frozen.Main.CocycleShape.CocycleExpandingBox
public import KPZErgodicity.Frozen.Main.CocycleShape.CocycleShapeError

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable def cocycleExpandingBoxError (b : ContinuousCocycle)
    (lam C : ℝ) (n : ℕ+) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ)⁻¹) *
    ⨆ q : ↥(cocycleExpandingBox C n), ENNReal.ofReal |cocycleShapeError b lam q.1|

end KPZErgodicity

end
