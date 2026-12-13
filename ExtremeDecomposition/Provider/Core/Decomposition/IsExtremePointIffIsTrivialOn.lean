module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Proofs.ExtremeTrivialRows

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, steps 1° and 6°–7°: a law in a separable class
with an H-sufficient field is extreme exactly when it is trivial on that field. -/
theorem isExtremePoint_iff_isTrivialOn_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (hsep : @IsSeparableClass Ω m M) (hsuff : @IsHSufficient Ω m M m₀)
    (P : @ProbabilityMeasure Ω m) (hP : P ∈ M) :
    @IsExtremePoint Ω m M P ↔ @IsTrivialOn Ω m P m₀ := by
  let : MeasurableSpace Ω := m
  -- H-sufficiency supplies one common conditional kernel with rows in M.
  obtain ⟨Q, hcond, hrows⟩ := hsuff
  -- Steps 6°–7° apply the trivial-field criterion to this same kernel at P.
  have hcriterion :=
    isExtremePoint_iff_trivial_of_common_kernel M m₀ Q hsep hcond hrows ⟨P, hP⟩
  exact hcriterion

end ExtremeDecomposition

end
