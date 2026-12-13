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
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Defs
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawSpace
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

noncomputable def finiteStartLawKernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (BM : Measure C(ℝ, ℝ))
    (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω)
    (hreadout : ∀ S : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM))
    (h : Measurable (fun S => finiteStartLaw P BM D T U S (hreadout S))) :
    Kernel (Set.Iic T) (FiniteStartLawSpace Ω D T) where
  toFun := fun S => finiteStartLaw P BM D T U S (hreadout S)
  measurable' := h

end KPZErgodicity

end
