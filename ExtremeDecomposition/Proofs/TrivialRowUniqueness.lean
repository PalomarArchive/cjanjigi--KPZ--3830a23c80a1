module

public import ExtremeDecomposition.Proofs.TrivialRowsCriterion
public import ExtremeDecomposition.Frozen.Core.Decomposition.IsKernelLaw
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsBarycentre

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, step 5°, (3.13): a barycentric representation
concentrated on laws trivial on the sufficient field equals the kernel row law. -/
theorem eq_kernelLaw_of_trivial_representation {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) (P : M) (μ ν : ProbabilityMeasure M)
    (hμ : @IsKernelLaw Ω m M Q P.val μ) (hν : @IsBarycentre Ω m M ν P.val)
    (htriv : ∀ᵐ R ∂(ν : Measure M), @IsTrivialOn Ω m R.val m₀) : ν = μ := by
  classical
  let : MeasurableSpace Ω := m
  apply Subtype.ext
  apply Measure.ext
  intro Γ hΓ
  -- Represent the trace event by an ambient Giry event and take its row preimage.
  obtain ⟨B, hB, hBΓ⟩ := MeasurableSpace.measurableSet_comap.mp hΓ
  have hmem (R : M) : R.val ∈ B ↔ R ∈ Γ := by
    change R ∈ Subtype.val ⁻¹' B ↔ R ∈ Γ
    rw [hBΓ]
  let A : Set Ω := kernelRow Q ⁻¹' B
  have hrow : Measurable (kernelRow Q) := Q.val.measurable.subtype_mk
  have hA : MeasurableSet A := hrow hB
  -- Almost-sure membership identifies this preimage with the trace event under P.
  have htrace : A =ᵐ[(P.val : Measure Ω)]
      {ω : Ω | ∃ R : M, R ∈ Γ ∧ kernelRow Q ω = R.val} := by
    filter_upwards [hrows P.val P.property] with ω hω
    apply propext
    constructor
    · intro hωB
      exact ⟨⟨kernelRow Q ω, hω⟩, (hmem ⟨kernelRow Q ω, hω⟩).mp hωB, rfl⟩
    · rintro ⟨R, hR, heq⟩
      change kernelRow Q ω ∈ B
      rw [heq]
      exact (hmem R).mpr hR
  have hμA : (μ : Measure M) Γ = (P.val : Measure Ω) A :=
    (hμ Γ hΓ).2.trans (measure_congr htrace).symm
  -- By (3.7), each trivial component gives the indicator of Γ.
  have hcomponent : ∀ᵐ R ∂(ν : Measure M),
      (R.val : Measure Ω) A = Γ.indicator (fun _ => (1 : ℝ≥0∞)) R := by
    filter_upwards [htriv] with R hR
    have heq := (trivialOn_iff_ae_kernelRow_eq M m₀ Q hsep hcond hrows
      R.val R.property).mp hR
    have hconstant : A =ᵐ[(R.val : Measure Ω)] {ω : Ω | R ∈ Γ} := by
      filter_upwards [heq] with ω hω
      apply propext
      change kernelRow Q ω ∈ B ↔ R ∈ Γ
      rw [hω]
      exact hmem R
    rw [measure_congr hconstant]
    by_cases hRΓ : R ∈ Γ <;> simp [hRΓ]
  -- The barycentre equation (3.13) now integrates that indicator.
  calc
    (ν : Measure M) Γ = ∫⁻ R : M, Γ.indicator (fun _ => (1 : ℝ≥0∞)) R
        ∂(ν : Measure M) := (lintegral_indicator_one hΓ).symm
    _ = ∫⁻ R : M, (R.val : Measure Ω) A ∂(ν : Measure M) :=
      (lintegral_congr_ae hcomponent).symm
    _ = (P.val : Measure Ω) A := (hν A hA).2.symm
    _ = (μ : Measure M) Γ := hμA.symm

end ExtremeDecomposition

end
