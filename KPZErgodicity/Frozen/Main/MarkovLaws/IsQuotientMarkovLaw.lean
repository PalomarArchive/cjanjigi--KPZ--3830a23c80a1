module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotient
public import KPZErgodicity.Frozen.AppendixD.AllQuotientProjection
public import KPZErgodicity.Frozen.AppendixD.ZeroRadon
public import KPZErgodicity.Frozen.AppendixD.PositiveContinuousDensityClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.SheKernel
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import KPZErgodicity.Frozen.AppendixC.Extension.IsBoundedBorelTest
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import KPZErgodicity.Frozen.Main.MarkovLaws.QuotientPathPast
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def is_quotient_markov_law (ν : Measure AppendixD.RadonQuotient)
    (π : ℝ≥0 → Kernel AppendixD.RadonQuotient AppendixD.RadonQuotient)
    (Q : Measure (ℝ≥0 → AppendixD.RadonQuotient)) : Prop :=
  IsProbabilityMeasure Q ∧ Measure.map (fun p => p 0) Q = ν ∧
    ∀ (s t : ℝ≥0), s ≤ t → ∀ Φ : AppendixD.RadonQuotient → ℝ,
      AppendixCExtension.IsBoundedBorelTest Φ →
      (∀ q, Integrable Φ (π (t - s) q)) ∧
      Integrable (fun p => Φ (p t)) Q ∧
      Integrable (fun p => ∫ q, Φ q ∂π (t - s) (p s)) Q ∧
      Q[fun p => Φ (p t) | quotientPathPast s] =ᵐ[Q]
        fun p => ∫ q, Φ q ∂π (t - s) (p s)

end KPZErgodicity

end
