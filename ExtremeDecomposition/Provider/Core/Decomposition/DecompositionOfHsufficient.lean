module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionWithCommonKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsSimplex

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1: an H-sufficient field gives a measurable extreme class
and unique extreme representations; a convex class is consequently a simplex. -/
theorem decomposition_of_hsufficient_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (hsep : @IsSeparableClass Ω m M) (hsuff : @IsHSufficient Ω m M m₀) :
    MeasurableSet {P : M | P.val ∈ @extremePoints Ω m M} ∧
      (∀ P : M, ∃! μ : ProbabilityMeasure M,
        @IsBarycentre Ω m M μ P.val ∧ IsConcentratedOn μ {R : M | R.val ∈ @extremePoints Ω m M}) ∧
      (@IsConvexClass Ω m M → @IsSimplex Ω m M) := by
  let : MeasurableSpace Ω := m
  -- Conditions (3.1)–(3.2) supply the common kernel used in the proof.
  obtain ⟨Q, hcond, hrows⟩ := hsuff
  have hdecomp := decomposition_with_common_kernel_provider M m₀ Q hsep hcond hrows
  -- Steps 4°–7° give existence and uniqueness of the extreme representation.
  have hrepresentation : ∀ P : M, ∃! μ : ProbabilityMeasure M,
      IsBarycentre M μ P.val ∧ IsConcentratedOn μ {R : M | R.val ∈ extremePoints M} := by
    intro P
    obtain ⟨μ, hbary, hconcentrated, _, hunique⟩ := hdecomp.2.2.1 P
    exact ⟨μ, ⟨hbary, hconcentrated⟩, fun ν hν => hunique ν hν.1 hν.2⟩
  -- The conditional simplex assertion is the definition from §2.2.
  exact ⟨hdecomp.1, hrepresentation, fun hconvex =>
    ⟨hconvex, hdecomp.1, hrepresentation⟩⟩

end ExtremeDecomposition

end
