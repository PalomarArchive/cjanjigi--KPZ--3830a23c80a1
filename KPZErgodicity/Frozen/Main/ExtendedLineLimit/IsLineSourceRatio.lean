module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

def is_line_source_ratio (G : GreensCDRP.NormalizedGreenFunction)
    (f : AppendixC.InitialDatum) (r : AppendixC.NonpositiveTime)
    (s x t y value : ℝ) : Prop :=
  ∃ (hrs : r.1 < s) (hrt : r.1 < t),
    let numerator := fun z => AppendixC.green G r.1 z t y hrt * (f r z : ℝ)
    let denominator := fun z => AppendixC.green G r.1 z s x hrs * (f r z : ℝ)
    AppendixC.positive_finite_integral numerator Set.univ ∧
    AppendixC.positive_finite_integral denominator Set.univ ∧
    value = (∫ z in Set.univ, numerator z) / (∫ z in Set.univ, denominator z)

end KPZErgodicity

end
