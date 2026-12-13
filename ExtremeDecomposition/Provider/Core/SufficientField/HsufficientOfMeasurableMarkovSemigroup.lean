module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSufficient
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Frozen.Core.SufficientField.FamilyInvariantMeasures
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Proofs.JointInvariantRows
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.4: for a measurable semigroup, sufficiency together with
preservation of conditional expectations implies H-sufficiency. -/
theorem hsufficient_of_measurable_markov_semigroup_provider {Ω : Type*}
    [m : MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (V : ℝ≥0 → (@MarkovKernel Ω m)) (hV : @IsMeasurableMarkovSemigroup Ω m V)
    (m₀ : MeasurableSpace Ω)
    (hsuff : @IsSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀)
    (hcond : ∀ P ∈ @familyInvariantMeasures Ω _ m V, ∀ t : ℝ≥0,
      @PreservesConditionalExpectations Ω m m₀ P (V t)) :
    @IsHSufficient Ω m (@familyInvariantMeasures Ω _ m V) m₀ := by
  let : MeasurableSpace Ω := m
  obtain ⟨Q, hQ⟩ := hsuff
  -- Keep the sufficient kernel and express its action as (3.20).
  have hstat : IsSufficientStatisticFor (familyInvariantMeasures V) m₀ Q :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider _ _ _).mpr hQ
  refine ⟨Q, hQ, ?_⟩
  intro P hP
  -- Compose time with Real.toNNReal to apply the joint-action Fubini result.
  have hjoint : ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      ∃ Vf : ℝ → Ω → ℝ,
        (∀ t, KernelActsOnFunction (V t.toNNReal) f (Vf t)) ∧
        Measurable (fun p : ℝ × Ω => Vf p.1 p.2) := by
    intro f hf
    obtain ⟨Vf, haction, hmeas⟩ := hV.2 f hf
    exact ⟨fun t => Vf t.toNNReal, fun t => haction t.toNNReal,
      hmeas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)⟩
  have hrows := ae_ae_invariant_rows_of_joint_action (volume : Measure ℝ)
    (familyInvariantMeasures V) m₀ Q (fun t : ℝ => V t.toNNReal)
    hstat P hP (fun t => hcond P hP t.toNNReal) hjoint
  filter_upwards [hrows] with ω hω
  intro s
  -- Translation preserves conull sets, so choose positive t with t and t+s good.
  have hshift : ∀ᵐ t ∂(volume : Measure ℝ),
      IsInvariantMeasure (V (t + (s : ℝ)).toNNReal) (kernelRow Q ω) :=
    (measurePreserving_add_right (volume : Measure ℝ) (s : ℝ)).quasiMeasurePreserving.ae hω
  obtain ⟨t, ht, htgood, htsgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioi]; exact ENNReal.top_ne_zero : volume (Ioi (0 : ℝ)) ≠ 0)
    (ae_restrict_of_ae (hω.and hshift))
  have htime : (t + (s : ℝ)).toNNReal = t.toNNReal + s := by
    rw [Real.toNNReal_add ht.le s.coe_nonneg, Real.toNNReal_coe]
  -- Event invariance is equivalently equality of the row with its kernel image.
  have hbind (u : ℝ≥0) (hu : IsInvariantMeasure (V u) (kernelRow Q ω)) :
      (Q.val ω).bind (V u).val = Q.val ω := by
    ext A hA
    exact (Measure.bind_apply hA (V u).val.aemeasurable).trans (hu A hA).2.symm
  have htbind := hbind t.toNNReal htgood
  have htsbind : (Q.val ω).bind (V (t.toNNReal + s)).val = Q.val ω :=
    htime ▸ hbind (t + (s : ℝ)).toNNReal htsgood
  -- The semigroup law turns invariance at these two times into invariance at s.
  have hsbind : (Q.val ω).bind (V s).val = Q.val ω := calc
    (Q.val ω).bind (V s).val = ((Q.val ω).bind (V t.toNNReal).val).bind (V s).val :=
      congrArg (fun μ : Measure Ω => μ.bind (V s).val) htbind.symm
    _ = (Q.val ω).bind (V (t.toNNReal + s)).val := by
      rw [hV.1 t.toNNReal s]
      exact Measure.bind_bind (V t.toNNReal).val.aemeasurable (V s).val.aemeasurable
    _ = Q.val ω := htsbind
  intro A hA
  exact ⟨(V s).val.measurable_coe hA,
    (congrArg (fun μ : Measure Ω => μ A) hsbind).symm.trans
      (Measure.bind_apply hA (V s).val.aemeasurable)⟩

end ExtremeDecomposition

end
