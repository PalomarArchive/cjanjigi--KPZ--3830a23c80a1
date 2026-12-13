-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import KPZErgodicity.Frozen.Main.HeightClassification.BrownianHeightLaw
public import KPZErgodicity.Frozen.Main.HeightClassification.IsInvariantHeightInitial
public import KPZErgodicity.Frozen.Main.HeightClassification.HeightPathLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Main.Provider.HeightClassification.BrownianHeightStationaryTotallyErgodic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem brownian_height_stationary_totally_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    IsProbabilityMeasure (brownianHeightLaw Q lam) ∧
    is_invariant_height_initial M (brownianHeightLaw Q lam) ∧
    ∃ R : Measure (ℝ → HeightState), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianHeightLaw Q lam ∧
      Measure.map (fun p : ℝ → HeightState => fun t : Set.Ici (0 : ℝ) => p t) R =
        heightPathLaw M (brownianHeightLaw Q lam) ∧
      (∀ r : ℝ, MeasurePreserving (tupleTimeShift r) R R) ∧
      ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) R :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
