module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import RandomDynamicalSystems
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.Main.ScalarClassification.ScalarRatioWindow
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

def is_generic_ratio_window (γ : AppendixCExtension.Gamma) (r m : ℝ)
    (F : C(ScalarRatioWindow m, ℝ)) : Prop :=
  ∀ q : ScalarRatioWindow m, ∃ (hrs : r < q.1.1.1) (hrt : r < q.1.2.1),
    let numerator := fun z => γ.1 ⟨(r,z,q.1.2.1,q.1.2.2), hrt⟩ *
      Real.exp (γ.2 (r,0,r,z))
    let denominator := fun z => γ.1 ⟨(r,z,q.1.1.1,q.1.1.2), hrs⟩ *
      Real.exp (γ.2 (r,0,r,z))
    Integrable numerator volume ∧ Integrable denominator volume ∧
    0 < ∫ z, numerator z ∧ 0 < ∫ z, denominator z ∧
    F q = (∫ z, numerator z) / (∫ z, denominator z)

end KPZErgodicity

end
