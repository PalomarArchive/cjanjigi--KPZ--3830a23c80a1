module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.InitialConditions.PartitionFinite
import GreensCDRP.InitialConditions.SuperpositionHolder
import GreensCDRP.InitialConditions.ContinuousFromHolder
import Mathlib.Tactic

public section
namespace GreensCDRP
open MeasureTheory Filter Topology
open scoped ENNReal
universe u

theorem isRnField_superposition_finite_icm : ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z → ∀ (s β : ℝ),
    ∀ X : Measure ℝ, X ∈ icm →
    (∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ), superposition (Z ω) β s t x h X < ⊤) := by
  intro Ω _ P _ W hW Z hZ s β X hX
  filter_upwards [isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ] with ω hω
  intro t h x
  have h1 := (hω X (Measure.dirac x) (GreensCDRP.Provider.dirac_endpoints_mem_icmm x x X X hX hX 4).1 s t β h).2
  rwa [measureToMeasurePartitionFunction, lintegral_dirac] at h1

/-- A6 (iv), the exact shape: continuity on `(s, ∞) × ℝ` from IC4 (b). -/
theorem isRnField_superposition_continuous_icm : ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z → ∀ (s β : ℝ),
    ∀ X : Measure ℝ, X ∈ icm → ∀ V : ℝ → ℝ → Ω → ℝ,
    (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
      V t x ω = (superposition (Z ω) β s t x h X).toReal) →
    (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) := by
  intro Ω _ P _ W hW Z hZ s β X hX V hV
  filter_upwards [isRnField_superposition_holder_lt_top Ω P W hW Z hZ] with ω hω
  refine continuousOn_superposition_of_holder (Z ω) X
    (fun δ B K T hδ hB hK hT α γ η hα hγ hη => ?_) s β (fun t x => V t x ω)
    (fun t h x => hV t h x ω)
  exact ((hω X X hX hX).2 δ B K T hδ hB hK hT α γ η hα hγ hη).1

/-- A7 (ii), the exact shape: the random measure `X₀(ω)(z) dz` substituted on IC1's event. -/
theorem isRnField_superposition_finite_bg : ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z → ∀ (s β : ℝ) (X₀ : Ω → C(ℝ, ℝ)),
    (∀ᵐ ω ∂P, (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)) ∈ icm) →
    (∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
      superposition (Z ω) β s t x h
        ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z))) < ⊤) := by
  intro Ω _ P _ W hW Z hZ s β X₀ hX
  filter_upwards [isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ, hX] with ω hω hXω
  intro t h x
  have h1 := (hω _ (Measure.dirac x) (GreensCDRP.Provider.dirac_endpoints_mem_icmm x x _ _ hXω hXω 4).1 s t β h).2
  rwa [measureToMeasurePartitionFunction, lintegral_dirac] at h1

/-- A7 (iv), the exact shape: continuity on `(s, ∞) × ℝ` from IC4 (b), with the random
measure substituted on the event. -/
theorem isRnField_superposition_continuous_bg : ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z → ∀ (s β : ℝ) (X₀ : Ω → C(ℝ, ℝ)),
    (∀ᵐ ω ∂P, (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)) ∈ icm) →
    ∀ V : ℝ → ℝ → Ω → ℝ,
      (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
        V t x ω = (superposition (Z ω) β s t x h
          ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)))).toReal) →
      (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) := by
  intro Ω _ P _ W hW Z hZ s β X₀ hX V hV
  filter_upwards [isRnField_superposition_holder_lt_top Ω P W hW Z hZ, hX] with ω hω hXω
  refine continuousOn_superposition_of_holder (Z ω) _
    (fun δ B K T hδ hB hK hT α γ η hα hγ hη => ?_) s β (fun t x => V t x ω)
    (fun t h x => hV t h x ω)
  exact ((hω _ _ hXω hXω).2 δ B K T hδ hB hK hT α γ η hα hγ hη).1


end GreensCDRP
end
