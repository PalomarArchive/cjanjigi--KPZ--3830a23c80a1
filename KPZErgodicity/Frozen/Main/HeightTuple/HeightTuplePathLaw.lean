module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Topology.CKPZ.ExpLog
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Comap
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixC.Extension.Sample
public import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbabilityDefinition
public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTuple
public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTupleEvolution
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

noncomputable def heightTuplePathLaw {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) :
    Measure (Set.Ici (0 : ℝ) → HeightTuple n) :=
  Measure.map (fun p : AppendixCExtension.Sample M × HeightTuple n =>
    fun t => heightTupleEvolution M 0 t p.1 p.2)
    ((AppendixCExtension.sampleProbability M).prod ν)

end KPZErgodicity

end
