module

public import KPZInvariance.StateSpace.Slice

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- The guarded normalized Brownian superposition determines its continuous
profile uniquely; [BI-7.3]. -/
theorem normalizedBrownianSuperpositionProfile_unique
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam s t : ℝ) (hst : s < t) (U V : C(ℝ, ℝ))
    (hU : IsNormalizedBrownianSuperpositionProfile z B lam s t hst U)
    (hV : IsNormalizedBrownianSuperpositionProfile z B lam s t hst V) :
    U = V := by
  apply ContinuousMap.ext
  intro x
  exact (hU.2 x).trans (hV.2 x).symm

/-- The initial Brownian profile has a measurable slice version, obtained
from a measurable extension of the inverse inclusion; [BI-7.3]. -/
theorem exists_brownian_initial_cicmSlice_version
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (S : Setting P) (lam : ℝ) :
    ∃ F : Ω → CicmSlice, Measurable F ∧
      ∀ᵐ ω ∂P, cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam := by
  -- Use the same retraction as the joint slice versions.
  obtain ⟨r, hr, hrid, _⟩ := exists_measurable_cicmSlice_retraction
  have hmB : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  refine ⟨fun ω => r (initialProfile (S.B ω) lam),
    hr.comp ((continuous_initialProfile lam).measurable.comp hmB), ?_⟩
  filter_upwards [initialProfile_ae_mem_cicmSlice_provider P S lam] with ω hω
  obtain ⟨u, hu⟩ := hω
  rw [← hu, hrid]

end KPZInvariance
