module

public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsHSufficientStatistic
public import ExtremeDecomposition.Provider.Core.KernelInvariance.IsSufficientStatisticOfEquivalentOperator
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §3.3, with the countable-generation condition of DY-E31:
an equivalent operator retains H-sufficiency because its rows agree almost surely. -/
theorem IsHSufficientStatistic.of_equivalentOperator_provider {Ω : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (Q Q' : @MarkovKernel Ω m)
    (h : @IsHSufficientStatistic Ω m M Q) (heq : @AreMEquivalentOperators Ω m M Q Q') :
    @IsHSufficientStatistic Ω m M Q' := by
  classical
  -- Retain the sufficient field by equivalence of the operators.
  refine ⟨IsSufficientStatistic.of_equivalentOperator_provider M Q Q' h.1 heq, ?_⟩
  obtain ⟨𝒜, hcount, hmeas, hseparate⟩ :=
    all_probabilities_isSeparableClass_provider (Ω := Ω)
  intro P hP
  -- Each determining indicator gives equality of the corresponding row masses.
  have heval : ∀ A ∈ 𝒜, ∀ᵐ ω ∂(P : Measure Ω), Q.val ω A = Q'.val ω A := by
    intro A hA
    have hbounded : IsBoundedMeasurable m (A.indicator (fun _ : Ω => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator (hmeas A hA), 1, ?_⟩
      intro ω
      by_cases hω : ω ∈ A <;> simp [hω]
    obtain ⟨Qf, Q'f, hQf, hQ'f, hagree⟩ := heq _ hbounded
    filter_upwards [hagree P hP] with ω hω
    let := Q.property.isProbabilityMeasure ω
    let := Q'.property.isProbabilityMeasure ω
    have hintegral : (∫ x, A.indicator (fun _ : Ω => (1 : ℝ)) x ∂(Q.val ω)) =
        ∫ x, A.indicator (fun _ : Ω => (1 : ℝ)) x ∂(Q'.val ω) :=
      (hQf ω).2.symm.trans (hω.trans (hQ'f ω).2)
    have hreal : (Q.val ω A).toReal = (Q'.val ω A).toReal := by
      simpa only [integral_indicator (hmeas A hA), setIntegral_const, smul_eq_mul,
        mul_one, Measure.real] using hintegral
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  -- Intersect the countably many full events and identify the probability rows.
  have hrows : ∀ᵐ ω ∂(P : Measure Ω), kernelRow Q ω = kernelRow Q' ω := by
    filter_upwards [(ae_ball_iff hcount).2 heval] with ω hω
    exact hseparate _ (mem_univ _) _ (mem_univ _) hω
  -- Transfer membership in M on this same full event.
  filter_upwards [h.2 P hP, hrows] with ω hmem hequal
  exact hequal ▸ hmem

end ExtremeDecomposition

end
