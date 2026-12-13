module

public import ExtremeDecomposition.Proofs.AveragingStatisticPatch
public import ExtremeDecomposition.Proofs.TraceKernelLaw
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.3, steps 1°–2°: patch an H-sufficient statistic to an
averaging statistic whose invariant laws are exactly the convex class M.
The nonempty class and common full set are the approved patch premises. -/
theorem exists_averaging_hsufficient_statistic_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (hconv : @IsConvexClass Ω m M)
    (hsep : @IsSeparableClass Ω m M) (hne : M.Nonempty)
    (hstat : ∃ Q : @MarkovKernel Ω m, @IsHSufficientStatistic Ω m M Q ∧
      @HasCommonFullSetOfRowsInClass Ω m M Q) :
    ∃ Q : @MarkovKernel Ω m, @IsHSufficientStatistic Ω m M Q ∧ @HasAveragingProperty Ω m Q ∧
      M = @invariantMeasures Ω m Q := by
  -- Step 1° supplies averaging and rows in M at every point.
  obtain ⟨Q₀, hQ₀, hfull⟩ := hstat
  obtain ⟨Q, hQ, havg, hrows⟩ :=
    exists_patched_averaging_statistic M hsep hne Q₀ hQ₀ hfull
  refine ⟨Q, hQ, havg, ?_⟩
  let : IsMarkovKernel Q.val := Q.property
  obtain ⟨m₀, hstatQ⟩ := hQ.1
  let : MeasurableSpace Ω := m
  have hcond :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider M m₀ Q).mp hstatQ
  apply Set.ext
  intro P
  constructor
  · -- Step 2°: integrate (3.20), tested on each measurable indicator.
    intro hP A hA
    refine ⟨Q.val.measurable_coe hA, ?_⟩
    have hfinite : (∫⁻ ω, Q.val ω A ∂(P : Measure Ω)) ≠ ∞ := by
      have hle : (∫⁻ ω, Q.val ω A ∂(P : Measure Ω)) ≤ 1 := by
        calc
          _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂(P : Measure Ω) :=
            lintegral_mono (fun ω => prob_le_one)
          _ = 1 := by simp only [lintegral_const, measure_univ, mul_one]
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (P : Measure Ω) A)
      hfinite).mp
    calc
      ((P : Measure Ω) A).toReal = ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω
          ∂(P : Measure Ω) := (integral_indicator_one hA).symm
      _ = ∫ ω, (P : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] ω
          ∂(P : Measure Ω) := (integral_condExp hcond.1).symm
      _ = ∫ ω, (Q.val ω A).toReal ∂(P : Measure Ω) :=
        integral_congr_ae (hcond.2 P hP A hA).2
      _ = (∫⁻ ω, Q.val ω A ∂(P : Measure Ω)).toReal :=
        integral_toReal (Q.val.measurable_coe hA).aemeasurable
          (ae_of_all _ (fun ω => measure_lt_top (Q.val ω) A))
  · intro hP
    -- Push the invariant law through the globally M-valued rows.
    obtain ⟨μ, R, _, hbary, hbind⟩ :=
      exists_kernelLaw_bind M Q P (ae_of_all _ hrows)
    have hRP : R = P := by
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext
      intro A hA
      rw [hbind, Measure.bind_apply hA Q.val.aemeasurable]
      exact (hP A hA).2.symm
    -- Convexity places the barycentre, which is P, in M.
    obtain ⟨S, hS⟩ := hconv μ
    have hSR : S.val = R := by
      apply ProbabilityMeasure.toMeasure_injective
      exact ((isBarycentre_iff_eq_bind_provider M μ S.val).mp hS).trans
        ((isBarycentre_iff_eq_bind_provider M μ R).mp hbary).symm
    exact hRP ▸ hSR ▸ S.property

end ExtremeDecomposition

end
