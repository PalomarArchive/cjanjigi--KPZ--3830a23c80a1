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
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import KPZErgodicity.Frozen.Main.StateSpaces.ExpHeightState
public import KPZErgodicity.Frozen.Main.MarkovEvolution.HeightStateEvolution
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Main.Provider.MarkovEvolution.HeightStateEvolutionLogFormula

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

theorem height_state_evolution_log_formula
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∀ᵐ ω : AppendixCExtension.Sample M ∂(AppendixCExtension.sampleProbability M),
      ∀ (s : ℝ) (t : Set.Ici s) (hst : s < t.1) (h : HeightState) (x : ℝ),
    Integrable (fun y => GreensCDRP.greenFunction (M.green ω.1) 1 s y t.1 x hst *
      Real.exp (h.1.1 y)) ∧
    Integrable (fun y => GreensCDRP.greenFunction (M.green ω.1) 1 s y t.1 0 hst *
      Real.exp (h.1.1 y)) ∧
    0 < GreensCDRP.superposition (M.green ω.1) 1 s t.1 x hst
      (AppendixCExtension.density (expHeightState h).1) ∧
    GreensCDRP.superposition (M.green ω.1) 1 s t.1 x hst
      (AppendixCExtension.density (expHeightState h).1) < ⊤ ∧
    0 < GreensCDRP.superposition (M.green ω.1) 1 s t.1 0 hst
      (AppendixCExtension.density (expHeightState h).1) ∧
    GreensCDRP.superposition (M.green ω.1) 1 s t.1 0 hst
      (AppendixCExtension.density (expHeightState h).1) < ⊤ ∧
    (heightStateEvolution M s t ω h).1.1 x =
      Real.log (GreensCDRP.superposition (M.green ω.1) 1 s t.1 x hst
        (AppendixCExtension.density (expHeightState h).1)).toReal -
      Real.log (GreensCDRP.superposition (M.green ω.1) 1 s t.1 0 hst
        (AppendixCExtension.density (expHeightState h).1)).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.height_state_evolution_log_formula_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
