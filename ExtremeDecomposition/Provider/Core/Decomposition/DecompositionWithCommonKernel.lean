module

public import ExtremeDecomposition.Proofs.ExtremeTrivialRows
public import ExtremeDecomposition.Proofs.TrivialRowUniqueness
public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConcentratedOn

@[expose] public section

open MeasureTheory Set

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, (3.3)–(3.4): the common conditional kernel gives
unique representations on the measurable extreme class and contains every extreme law. -/
theorem decomposition_with_common_kernel_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) :
    MeasurableSet {P : M | P.val ∈ @extremePoints Ω m M} ∧
      (@extremePoints Ω m M ⊆ Set.range (@kernelRow Ω m Q)) ∧
      (∀ P : M, ∃ μ : ProbabilityMeasure M,
        @IsBarycentre Ω m M μ P.val ∧
        IsConcentratedOn μ {R : M | R.val ∈ @extremePoints Ω m M} ∧
        @IsKernelLaw Ω m M Q P.val μ ∧
        ∀ ν : ProbabilityMeasure M,
          @IsBarycentre Ω m M ν P.val →
          IsConcentratedOn ν {R : M | R.val ∈ @extremePoints Ω m M} → ν = μ) ∧
      (∀ P ∈ M, @IsExtremePoint Ω m M P ↔
        ∀ᵐ ω ∂(P : @Measure Ω m), @kernelRow Ω m Q ω = P) :=
by
  let : MeasurableSpace Ω := m
  -- Steps 6°–7° identify the trivial laws of step 2° with the extreme laws.
  have hext (P : M) : P.val ∈ extremePoints M ↔ IsTrivialOn P.val m₀ :=
    isExtremePoint_iff_trivial_of_common_kernel M m₀ Q hsep hcond hrows P
  have hclass : {P : M | P.val ∈ extremePoints M} =
      {P : M | IsTrivialOn P.val m₀} := by
    ext P
    exact hext P
  have hcriterion := trivial_rows_criterion M m₀ Q hsep hcond hrows
  refine ⟨hclass ▸ hcriterion.1, ?_, ?_, ?_⟩
  · -- Step 2°: a full row-equality event supplies a point realizing each extreme law.
    intro P hP
    have hmem : P ∈ M := hP.1
    have htriv := (hext ⟨P, hmem⟩).mp hP
    obtain ⟨ω, hω⟩ := ((hcriterion.2 P hmem).mp htriv).exists
    exact ⟨ω, hω⟩
  · intro P
    -- Step 4° constructs the row law and its barycentre.
    obtain ⟨μ, hlaw, hbary, htriv⟩ :=
      exists_trivial_row_representation M m₀ Q hsep hcond hrows P
    have hconcentrated : IsConcentratedOn μ {R : M | R.val ∈ extremePoints M} := by
      exact htriv.mono (fun R hR => (hext R).mpr hR)
    refine ⟨μ, hbary, hconcentrated, hlaw, ?_⟩
    -- Step 5° identifies every competing extreme representation with this row law.
    intro ν hν hνext
    have hνtriv : ∀ᵐ R ∂(ν : Measure M), IsTrivialOn R.val m₀ :=
      hνext.mono (fun R hR => (hext R).mp hR)
    exact eq_kernelLaw_of_trivial_representation M m₀ Q hsep hcond hrows
      P μ ν hlaw hν hνtriv
  · -- Combining steps 2° and 6°–7° gives (3.4).
    intro P hP
    exact (hext ⟨P, hP⟩).trans (hcriterion.2 P hP)

end ExtremeDecomposition

end
