module

public import ExtremeDecomposition.Proofs.TraceKernelLaw
public import ExtremeDecomposition.Proofs.RowsTrivialOnField
public import ExtremeDecomposition.Proofs.TrivialRowsCriterion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, step 4°: the law of the conditional rows represents
P and is concentrated on laws trivial on the sufficient field. -/
theorem exists_trivial_row_representation {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) (P : M) :
    ∃ μ : ProbabilityMeasure M, @IsKernelLaw Ω m M Q P.val μ ∧ @IsBarycentre Ω m M μ P.val ∧
      (∀ᵐ R ∂(μ : Measure M), @IsTrivialOn Ω m R.val m₀) := by
  let : MeasurableSpace Ω := m
  -- Construct the trace pushforward and its mixture, as in (3.12).
  obtain ⟨μ, R, hlaw, hbary, hbind⟩ := exists_kernelLaw_bind M Q P.val (hrows P.val P.property)
  let : IsProbabilityMeasure (R : Measure Ω) := R.property
  let : IsProbabilityMeasure (P.val : Measure Ω) := P.val.property
  let : IsMarkovKernel Q.val := Q.property
  -- Integrating each conditional probability identifies the mixture with P.
  have hRP : R = P.val := by
    apply Subtype.ext
    apply Measure.ext
    intro A hA
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (R : Measure Ω) A) (measure_ne_top (P.val : Measure Ω) A)).mp
    calc
      ((R : Measure Ω) A).toReal = (∫⁻ ω, Q.val ω A ∂(P.val : Measure Ω)).toReal := by
        rw [hbind, Measure.bind_apply hA Q.val.aemeasurable]
      _ = ∫ ω, (Q.val ω A).toReal ∂(P.val : Measure Ω) :=
        (integral_toReal (Q.val.measurable_coe hA).aemeasurable
          (ae_of_all _ (fun ω => measure_lt_top (Q.val ω) A))).symm
      _ = ∫ ω, (P.val : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] ω
          ∂(P.val : Measure Ω) :=
        (integral_congr_ae (hcond.2 P.val P.property A hA).2).symm
      _ = ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂(P.val : Measure Ω) :=
        integral_condExp hcond.1
      _ = (P.val : Measure Ω).real A := integral_indicator_one hA
  refine ⟨μ, hlaw, hRP ▸ hbary, ?_⟩
  -- Step 3° makes the inverse image of the nontrivial trace class null.
  have hmeas := (trivial_rows_criterion M m₀ Q hsep hcond hrows).1
  have hnull : (P.val : Measure Ω)
      {ω : Ω | ∃ S : M, S ∈ {S : M | IsTrivialOn S.val m₀}ᶜ ∧
        kernelRow Q ω = S.val} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_rows_trivial M m₀ Q hsep hcond hrows P.val P.property] with ω hω
    rintro ⟨S, hS, heq⟩
    apply hS
    change IsTrivialOn S.val m₀
    rw [← heq]
    exact hω.2
  rw [ae_iff]
  exact (hlaw _ hmeas.compl).2.trans hnull

end ExtremeDecomposition

end
