module

public import GreensCDRP.KMG.Provider.KMG
public import GreensCDRP.Frozen.KMG.IsCoordinatewiseOrdered
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Frozen.KMG.KmgForwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgBackwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory Set
open scoped ENNReal

universe u

/-- Strict total positivity in `thm:strpos` follows on the common event
of `prop:KMG`(iii). -/
theorem greenFunction_strict_total_positivity_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, HasStrictlyTotallyPositiveGreenFunction (Z ω) := by
  -- Project part (iii) on the common KMG event.
  filter_upwards [karlin_mcgregor_and_strict_total_positivity_ae Ω P W hW Z hZ] with ω hω
  exact hω.2.2

end GreensCDRP.Provider

end
