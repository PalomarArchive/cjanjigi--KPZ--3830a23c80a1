module

public import ExtremeDecomposition.Frozen.Spec.Specification.Specification
public import ExtremeDecomposition.Frozen.Spec.Specification.IsCofinalSequence
public import ExtremeDecomposition.Frozen.Spec.Specification.SpecificationTailField
public import ExtremeDecomposition.Provider.ReverseMartingale.TendstoAeCondExpOfAntitone

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin (5.2): conditional expectations along a monotone cofinal sequence of
specification fields converge almost surely to conditioning on the tail field. -/
theorem Specification.tendsto_condExp_tailField_provider {L Ω : Type*}
    [PartialOrder L] [MeasurableSpace Ω] (spec : Specification L Ω)
    (Λn : ℕ → L) (hmonotone : Monotone Λn) (hcofinal : IsCofinalSequence Λn)
    (P : ProbabilityMeasure Ω) (f : Ω → ℝ) (hf : Integrable f (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n => (P : Measure Ω)[f | spec.field (Λn n)] ω) atTop
        (𝓝 ((P : Measure Ω)[f | spec.tailField] ω)) := by
  -- Monotonicity of the indices makes the specification fields decrease.
  have hfields : Antitone (fun n => spec.field (Λn n)) :=
    fun _ _ h => spec.decreasing _ _ (hmonotone h)
  -- Cofinality identifies the intersection of these fields with the raw tail.
  have htail : (⨅ n, spec.field (Λn n)) = spec.tailField := by
    apply le_antisymm
    · apply le_iInf
      intro Λ
      obtain ⟨n, hn⟩ := hcofinal Λ
      exact (iInf_le (fun n => spec.field (Λn n)) n).trans (spec.decreasing _ _ hn)
    · exact le_iInf (fun n => iInf_le spec.field (Λn n))
  -- Apply the reverse martingale theorem, as in Dynkin's proof of (5.2).
  have hlimit := tendsto_ae_condExp_of_antitone_provider (P : Measure Ω)
    (fun n => spec.field (Λn n)) hfields (fun n => spec.field_le (Λn n)) f hf
  rw [htail] at hlimit
  exact hlimit

end ExtremeDecomposition

end
