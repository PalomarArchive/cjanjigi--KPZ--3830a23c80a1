-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightStateEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightTransitionLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Main.Provider.MarkovLaws.HeightMarkovContinuousPaths

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem height_markov_continuous_paths
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (s : ℝ) (h : HeightState) :
    (∀ ω : AppendixCExtension.Sample M,
      Continuous (fun t : Set.Ici s => heightStateEvolution M s t ω h)) ∧
      ∀ t : Set.Ici s,
        Measure.map (fun ω : AppendixCExtension.Sample M => heightStateEvolution M s t ω h)
          (AppendixCExtension.sampleProbability M) = heightTransitionLaw M s t h :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.height_markov_continuous_paths_provider M s h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
