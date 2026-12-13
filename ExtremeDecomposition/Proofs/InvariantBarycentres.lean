module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures
public import ExtremeDecomposition.Proofs.BarycentreBind

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin §2.2 and (3.17): a mixture of probabilities invariant under every
kernel in a family is again invariant under that family. -/
theorem familyInvariantMeasures_isConvexClass {Ω T : Type*} [MeasurableSpace Ω]
    (V : T → MarkovKernel Ω) : IsConvexClass (familyInvariantMeasures V) := by
  intro μ
  let M := familyInvariantMeasures V
  let f : M → Measure Ω := fun R => (R.val : Measure Ω)
  have hf : Measurable f := measurable_subtype_coe.comp measurable_subtype_coe
  -- The mixture in §2.2 is a probability, since every component has mass one.
  have hmass : (μ : Measure M).bind f univ = 1 := by
    rw [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]
    simp only [f, measure_univ, lintegral_const, mul_one]
  let P : ProbabilityMeasure Ω := ⟨(μ : Measure M).bind f, ⟨hmass⟩⟩
  -- Associativity of (3.17) and component invariance preserve the mixture.
  have hinvariant : P ∈ M := by
    intro t
    have hV : Measurable (fun ω => (V t).val ω) := (V t).val.measurable
    have hcomponent (R : M) : (f R).bind (V t).val = f R := by
      apply Measure.ext
      intro A hA
      rw [Measure.bind_apply hA hV.aemeasurable]
      exact ((R.property t A hA).2).symm
    have hbind : (P : Measure Ω).bind (V t).val = (P : Measure Ω) := by
      change ((μ : Measure M).bind f).bind (V t).val = (μ : Measure M).bind f
      rw [Measure.bind_bind hf.aemeasurable hV.aemeasurable]
      exact congrArg ((μ : Measure M).bind) (funext hcomponent)
    intro A hA
    refine ⟨(V t).val.measurable_coe hA, ?_⟩
    rw [← Measure.bind_apply hA hV.aemeasurable, hbind]
  -- The bind characterization identifies this probability with the barycentre.
  exact ⟨⟨P, hinvariant⟩, (isBarycentre_iff_eq_bind_provider M μ P).2 rfl⟩

end ExtremeDecomposition

end
