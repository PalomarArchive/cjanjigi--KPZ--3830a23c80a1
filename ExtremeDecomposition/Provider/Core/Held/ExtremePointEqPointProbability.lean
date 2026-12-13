module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsExtremePoint
public import ExtremeDecomposition.Frozen.Core.Barycentre.PointProbability
import ExtremeDecomposition.Provider.Core.Held.IsExtremePointAllProbabilitiesIffMemZeroOneLaws
import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.3(iv): on a countably generated measurable space, an extreme
probability is the point probability of some point. -/
theorem extremePoint_eq_pointProbability_provider {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (P : ProbabilityMeasure Ω)
    (hP : IsExtremePoint Set.univ P) :
    ∃ ω : Ω, P = pointProbability ω := by
  classical
  -- Extremality gives zero-one evaluations, and countable generation gives determining tests.
  have hzeroOne :=
    (isExtremePoint_all_probabilities_iff_mem_zeroOneLaws_provider P).1 hP
  obtain ⟨𝒜, hcount, hmeas, hdet⟩ :=
    all_probabilities_isSeparableClass_provider (Ω := Ω)
  let : Countable 𝒜 := hcount.to_subtype
  -- Choose the mass-one side of each determining event.
  have htest (A : 𝒜) : ∀ᵐ ω ∂(P : Measure Ω),
      (P : Measure Ω) A.val = (pointProbability ω : Measure Ω) A.val := by
    have hA := hmeas A.val A.property
    rcases hzeroOne.2 A.val hA with hz | ho
    · have hmem : ∀ᵐ ω ∂(P : Measure Ω), ω ∉ A.val :=
        measure_eq_zero_iff_ae_notMem.1 hz
      filter_upwards [hmem] with ω hω
      change (P : Measure Ω) A.val = Measure.dirac ω A.val
      simp only [hz, Measure.dirac_apply' _ hA,
        Set.indicator_of_notMem hω]
    · have hmem : ∀ᵐ ω ∂(P : Measure Ω), ω ∈ A.val :=
        (mem_ae_iff_prob_eq_one hA).2 ho
      filter_upwards [hmem] with ω hω
      change (P : Measure Ω) A.val = Measure.dirac ω A.val
      simp only [ho, Measure.dirac_apply' _ hA,
        Set.indicator_of_mem hω, Pi.one_apply]
  -- Intersect countably many full events and choose a point in the intersection.
  have hall : ∀ᵐ ω ∂(P : Measure Ω), ∀ A : 𝒜,
      (P : Measure Ω) A.val = (pointProbability ω : Measure Ω) A.val :=
    ae_all_iff.2 htest
  obtain ⟨ω, hω⟩ := hall.exists
  -- The determining evaluations identify the law with that point probability.
  exact ⟨ω, hdet P (Set.mem_univ _) (pointProbability ω) (Set.mem_univ _)
    (fun A hA => hω ⟨A, hA⟩)⟩

end ExtremeDecomposition

end
