module

public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.PreservesConditionalExpectations
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import Mathlib.Probability.Kernel.Integral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Conditional expectation preservation makes the conditional probability rows invariant,
as in Dynkin Theorem 3.4, equation (3.23). -/
theorem ae_invariant_rows_of_preservesConditionalExpectations {Ω : Type*}
    [m : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (M : Set (ProbabilityMeasure Ω)) (m₀ : MeasurableSpace Ω) (Q V : @MarkovKernel Ω m)
    (hQ : @IsSufficientStatisticFor Ω m M m₀ Q) (P : @ProbabilityMeasure Ω m) (hP : P ∈ M)
    (hV : @PreservesConditionalExpectations Ω m m₀ P V) :
    ∀ᵐ ω ∂(P : @Measure Ω m), @IsInvariantMeasure Ω m V (@kernelRow Ω m Q ω) := by
  let : MeasurableSpace Ω := m
  classical
  let : IsMarkovKernel Q.val := Q.property
  let : IsMarkovKernel V.val := V.property
  obtain ⟨C, hcount, hmeas, hsep⟩ :=
    all_probabilities_isSeparableClass_provider (Ω := Ω)
  -- Apply (3.19) and (3.20) to each determining indicator.
  have htest : ∀ A ∈ C, ∀ᵐ ω ∂(P : Measure Ω),
      (Q.val ω) A = ((Q.val ω).bind V.val) A := by
    intro A hA
    have hAm := hmeas A hA
    let f : Ω → ℝ := A.indicator (fun _ => 1)
    have hf : IsBoundedMeasurable m f := by
      refine ⟨measurable_const.indicator hAm, 1, ?_⟩
      intro x
      by_cases hx : x ∈ A <;> simp [f, hx]
    obtain ⟨Vf, hVf, _, _, hce⟩ := hV.2 f hf
    have hVf_eq : Vf = fun x => (V.val x).real A := by
      funext x
      rw [(hVf x).2]
      simp [f, integral_indicator hAm]
    have hVfb : IsBoundedMeasurable m Vf := by
      rw [hVf_eq]
      refine ⟨(V.val.measurable_coe hAm).ennreal_toReal, 1, ?_⟩
      intro x
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    obtain ⟨Qf, hQf, hQce⟩ := hQ.2 f hf
    obtain ⟨QVf, hQVf, hQVce⟩ := hQ.2 Vf hVfb
    have heq : Qf =ᵐ[(P : Measure Ω)] QVf :=
      (hQce P hP).2.symm.trans (hce.trans (hQVce P hP).2)
    filter_upwards [heq] with x hx
    let : IsProbabilityMeasure ((Q.val x).bind V.val) :=
      isProbabilityMeasure_bind V.val.aemeasurable
        (ae_of_all _ (fun y => V.property.isProbabilityMeasure y))
    have hreal : ((Q.val x) A).toReal = (((Q.val x).bind V.val) A).toReal := by
      calc
        ((Q.val x) A).toReal = Qf x := by
          rw [(hQf x).2]
          simp [f, integral_indicator hAm, measureReal_def]
        _ = QVf x := hx
        _ = ∫ y, ((V.val y) A).toReal ∂(Q.val x) := by
          rw [(hQVf x).2, hVf_eq]
          rfl
        _ = (((Q.val x).bind V.val) A).toReal := by
          rw [integral_toReal (V.val.measurable_coe hAm).aemeasurable
            (ae_of_all _ (fun y => measure_lt_top (V.val y) A))]
          rw [Measure.bind_apply hAm V.val.aemeasurable]
    calc
      (Q.val x) A = ENNReal.ofReal (((Q.val x) A).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal ((((Q.val x).bind V.val) A).toReal) := congrArg ENNReal.ofReal hreal
      _ = ((Q.val x).bind V.val) A := ENNReal.ofReal_toReal (measure_ne_top _ _)
  -- Intersect the countable family and identify the two probability measures.
  have hall := (ae_ball_iff hcount).2 htest
  filter_upwards [hall] with x hx
  let : IsProbabilityMeasure ((Q.val x).bind V.val) :=
    isProbabilityMeasure_bind V.val.aemeasurable
      (ae_of_all _ (fun y => V.property.isProbabilityMeasure y))
  let R : @ProbabilityMeasure Ω m := ⟨(Q.val x).bind V.val, inferInstance⟩
  have hrow : kernelRow Q x = R :=
    hsep (kernelRow Q x) (mem_univ _) R (mem_univ _) hx
  intro A hA
  refine ⟨V.val.measurable_coe hA, ?_⟩
  change (Q.val x) A = ∫⁻ y, V.val y A ∂(Q.val x)
  exact (congrArg (fun R : ProbabilityMeasure Ω => (R : Measure Ω) A) hrow).trans
    (Measure.bind_apply hA V.val.aemeasurable)

end ExtremeDecomposition

end
