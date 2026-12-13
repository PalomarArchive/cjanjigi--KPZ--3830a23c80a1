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
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.HeightState
public import KPZErgodicity.Frozen.Main.StateSpaces.NormalizeHeight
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

def has_height_slopes (h : HeightState) (am ap : ℝ) : Prop :=
  ∀ f : HeightProfile, normalizeHeight f = h →
    Tendsto (fun x : Set.Iio (0 : ℝ) => (x : ℝ)⁻¹ * f.1 x)
      (Filter.comap (Subtype.val : Set.Iio (0 : ℝ) → ℝ) atBot) (𝓝 am) ∧
    Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)⁻¹ * f.1 x)
      (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop) (𝓝 ap)

end KPZErgodicity

end
