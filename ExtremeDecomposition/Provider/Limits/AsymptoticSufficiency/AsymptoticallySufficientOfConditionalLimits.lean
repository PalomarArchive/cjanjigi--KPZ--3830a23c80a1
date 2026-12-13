module

public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallySufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
public import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.ExistsSufficientKernelOfConditionalLimits
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin's Lemma 4.1: conditional limits give asymptotic sufficiency and a
sufficient field, witnessed by the same limiting kernel. -/
theorem asymptoticallySufficient_of_conditional_limits_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (Qn : ℕ → @MarkovKernel Ω m) (hΩ : @IsBSpace Ω m) (hm₀ : m₀ ≤ m)
    (hlim : ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      @HasConditionalKernelLimit Ω m M m₀ Qn f) :
    @IsAsymptoticallySufficient Ω m M Qn ∧ @IsSufficient Ω m M m₀ := by
  -- Reconstruct the limiting kernel and its conditional action as in (4.3).
  obtain ⟨Q, hQ, hconverges⟩ :=
    exists_sufficient_kernel_of_conditional_limits_provider (m := m) M m₀ Qn hΩ hm₀ hlim
  -- The same kernel witnesses both forms of sufficiency.
  exact ⟨⟨Q, ⟨m₀, hQ⟩, hconverges⟩,
    ⟨Q, (sufficientStatisticFor_iff_commonConditionalKernel_provider (m := m) M m₀ Q).mp hQ⟩⟩

end ExtremeDecomposition

end
