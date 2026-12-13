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
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import KPZErgodicity.Frozen.Main.TupleClassification.IsTupleShiftErgodic
public import KPZErgodicity.Frozen.Main.HeightClassification.HeightStateClass
public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTuple
public import KPZErgodicity.Frozen.Main.HeightTuple.HeightTuplePathLaw
public import KPZErgodicity.Frozen.Main.HeightTuple.IsInvariantHeightTupleInitial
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

def is_ergodic_height_tuple_initial {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) {n : ℕ} (ν : Measure (HeightTuple n)) : Prop :=
  is_invariant_height_tuple_initial M ν ∧
  ∃ R : Measure (ℝ → HeightTuple n), IsProbabilityMeasure R ∧
    (∀ r : ℝ, Measure.map (tupleTimeShift r) R = R) ∧
    Measure.map (fun p : ℝ → HeightTuple n => fun t : Set.Ici (0 : ℝ) => p t) R =
      heightTuplePathLaw M ν ∧
    is_tuple_shift_ergodic (Measure.map
      (fun p : ℝ → HeightTuple n => fun t i => heightStateClass (p t i)) R)

end KPZErgodicity

end
