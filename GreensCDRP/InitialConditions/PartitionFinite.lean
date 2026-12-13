module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnPolynomialReadouts
import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.InitialConditions.PartitionBounds
import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

/-- `prop:IC:1`: the partition function is positive and finite on one event for all admissible data. -/
theorem isRnField_measurePartition_pos_lt_top :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, (μ, ζ) ∈ icmm 4 →
        ∀ (s t β : ℝ) (h : s < t),
          0 < measureToMeasurePartitionFunction (Z ω) β s t h μ ζ ∧
          measureToMeasurePartitionFunction (Z ω) β s t h μ ζ < ∞ := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ] with ω hg
  have hp := (Continuity.polynomial_bounds_readout (Z ω) hg).1
  have hu := Continuity.polynomial_upper_bound_all_windows (Z ω) hg
  intro μ ζ hμζ s t β h
  obtain ⟨C, hC⟩ := hu (max |s| |t|) |β|
  refine measurePartition_pos_lt_top_of_bounds (Z ω) hp s t β h ⟨C, fun x y => ?_⟩ μ ζ hμζ
  have hz := hC s y t x β h.le (le_max_left _ _) (le_max_right _ _) le_rfl
  calc Z ω (⟨(s, y, t, x), h.le⟩, β)
      ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := hz
    _ = C * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ)) := by ring

end GreensCDRP
end
