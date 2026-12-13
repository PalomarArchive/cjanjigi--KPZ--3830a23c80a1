module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.AppendixC.Extension.Gamma
public import KPZErgodicity.Frozen.Main.GreenReconstruction.CountableGreenReadoutType
public import KPZErgodicity.Frozen.Main.StationaryExtension.GenericGreen

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable def genericCountableGreenReadout (γ : AppendixCExtension.Gamma) :
    CountableGreenReadout :=
  fun q => genericGreen γ (q.1.1.1 : ℝ) (q.1.1.2 : ℝ)
    (q.1.2.1 : ℝ) (q.1.2.2 : ℝ) (Rat.cast_lt.mpr q.2)

end KPZErgodicity

end
