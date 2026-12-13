module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovGroup
public import ExtremeDecomposition.Proofs.JointInvariantRows
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

private theorem invariant_iff_comp_eq {Ω : Type*} [MeasurableSpace Ω]
    (V : MarkovKernel Ω) (P : ProbabilityMeasure Ω) :
    IsInvariantMeasure V P ↔ V.val ∘ₘ (P : Measure Ω) = (P : Measure Ω) := by
  constructor
  · intro h
    ext A hA
    exact (Measure.bind_apply hA V.val.aemeasurable).trans (h A hA).2.symm
  · intro h A hA
    refine ⟨V.val.measurable_coe hA, ?_⟩
    exact (congrArg (fun μ : Measure Ω => μ A) h).symm.trans
      (Measure.bind_apply hA V.val.aemeasurable)

/-- Dynkin Theorem 3.4: a sufficient field for a measurable real group is
H-sufficient, by Fubini and translation of the conull set of invariant times. -/
theorem hsufficient_of_measurable_markov_group_provider {Ω : Type*}
    [m : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (V : ℝ → (@MarkovKernel Ω m)) (hV : @IsMeasurableMarkovGroup Ω m V) (m₀ : MeasurableSpace Ω)
    (hsuff : @IsSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀)
    (hcond : ∀ P ∈ @familyInvariantMeasures Ω _ m V, ∀ t : ℝ,
      @PreservesConditionalExpectations Ω m m₀ P (V t)) :
    @IsHSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀ := by
  let : MeasurableSpace Ω := m
  obtain ⟨Q, hQ⟩ := hsuff
  refine ⟨Q, hQ, ?_⟩
  intro P hP
  -- Equation (3.20) supplies the same sufficient kernel to the Fubini argument.
  have hstat := (sufficientStatisticFor_iff_commonConditionalKernel_provider
    (familyInvariantMeasures V) m₀ Q).mpr hQ
  have htimes := ae_ae_invariant_rows_of_joint_action volume
    (familyInvariantMeasures V) m₀ Q V hstat P hP (hcond P hP) hV.2
  -- On each good row, translate its conull set of times by any real s.
  filter_upwards [htimes] with ω hω
  intro s
  have htranslate : ∀ᵐ t : ℝ ∂volume, IsInvariantMeasure (V (t + s)) (kernelRow Q ω) :=
    (measurePreserving_add_right volume s).quasiMeasurePreserving.ae hω
  obtain ⟨t, ht, hts⟩ := (hω.and htranslate).exists
  -- The group law cancels a good time without any sign restriction on s.
  have ht' := (invariant_iff_comp_eq (V t) (kernelRow Q ω)).mp ht
  have hts' := (invariant_iff_comp_eq (V (t + s)) (kernelRow Q ω)).mp hts
  apply (invariant_iff_comp_eq (V s) (kernelRow Q ω)).mpr
  calc
    (V s).val ∘ₘ (kernelRow Q ω : Measure Ω) =
        (V s).val ∘ₘ ((V t).val ∘ₘ (kernelRow Q ω : Measure Ω)) := by rw [ht']
    _ = ((V s).val ∘ₖ (V t).val) ∘ₘ (kernelRow Q ω : Measure Ω) := Measure.comp_assoc
    _ = (V (t + s)).val ∘ₘ (kernelRow Q ω : Measure Ω) := by rw [hV.1 t s]
    _ = (kernelRow Q ω : Measure Ω) := hts'

end ExtremeDecomposition

end
