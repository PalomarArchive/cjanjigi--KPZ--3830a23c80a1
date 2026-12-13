module

public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Provider.Spec.Specification.IsGibbsStateIffForallIsInvariantMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §5.1 after (5.1): invariance along a cofinal sequence characterizes
Gibbs states, by the absorption identity 5.1.B (with DY-E34). -/
theorem isGibbsState_iff_cofinal_isInvariantMeasure_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (Λn : ℕ → L) (hcofinal : IsCofinalSequence Λn) (P : ProbabilityMeasure Ω) :
    IsGibbsState spec P ↔ ∀ n : ℕ, IsInvariantMeasure (spec.kernel (Λn n)) P := by
  constructor
  · intro hG n
    -- Gibbs states are invariant at every index, hence at the cofinal indices.
    exact (isGibbsState_iff_forall_isInvariantMeasure_provider spec P).mp hG (Λn n)
  · intro hinv
    apply (isGibbsState_iff_forall_isInvariantMeasure_provider spec P).mpr
    intro Λ
    -- Choose one cofinal index above Λ and express its invariance as a bind identity.
    obtain ⟨n, hΛ⟩ := hcofinal Λ
    have hbind : (P : Measure Ω).bind (spec.kernel (Λn n)).val = (P : Measure Ω) := by
      ext A hA
      rw [Measure.bind_apply hA (spec.kernel (Λn n)).val.aemeasurable]
      exact ((hinv n A hA).2).symm
    -- Apply 5.1.B to the successive actions, as in Dynkin's displayed calculation.
    have habsorb : (P : Measure Ω).bind (spec.kernel Λ).val = (P : Measure Ω) := by
      calc
        (P : Measure Ω).bind (spec.kernel Λ).val =
            ((P : Measure Ω).bind (spec.kernel (Λn n)).val).bind
              (spec.kernel Λ).val := congrArg (fun μ => μ.bind (spec.kernel Λ).val) hbind.symm
        _ = (P : Measure Ω).bind
            (fun ω => ((spec.kernel (Λn n)).val ω).bind (spec.kernel Λ).val) :=
          Measure.bind_bind (spec.kernel (Λn n)).val.aemeasurable
            (spec.kernel Λ).val.aemeasurable
        _ = (P : Measure Ω).bind (spec.kernel (Λn n)).val := by
          change (P : Measure Ω).bind
            ((spec.kernel Λ).val ∘ₖ (spec.kernel (Λn n)).val) = _
          rw [spec.absorption Λ (Λn n) hΛ]
        _ = (P : Measure Ω) := hbind
    -- Return from the measure identity to invariance on each measurable event.
    intro A hA
    refine ⟨(spec.kernel Λ).val.measurable_coe hA, ?_⟩
    calc
      (P : Measure Ω) A = ((P : Measure Ω).bind (spec.kernel Λ).val) A :=
        congrArg (fun μ : Measure Ω => μ A) habsorb.symm
      _ = ∫⁻ ω, (spec.kernel Λ).val ω A ∂(P : Measure Ω) :=
        Measure.bind_apply hA (spec.kernel Λ).val.aemeasurable

end ExtremeDecomposition

end
