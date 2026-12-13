module

public import ExtremeDecomposition.Proofs.TraceKernelLaw
public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexClass
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsInvariantMeasure
public import Mathlib.Probability.Kernel.Composition.Comp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin's Corollary to Lemma 6.1, with DY-E27: composing with a kernel
whose rows lie in a barycentrically convex class preserves row membership
almost surely under a probability preserved by the first kernel. -/
theorem ae_comp_rows_mem_of_convexClass {Ω : Type*} [MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Q R K : MarkovKernel Ω)
    (hK : K.val = R.val ∘ₖ Q.val) (P : ProbabilityMeasure Ω)
    (hPQ : IsInvariantMeasure Q P)
    (hR : ∀ᵐ ω ∂(P : Measure Ω), kernelRow R ω ∈ M)
    (hM : IsConvexClass M) :
    ∀ᵐ ω ∂(P : Measure Ω), kernelRow K ω ∈ M := by
  -- Preservation of P transports the full membership event to almost every row.
  have hpreserve : (P : Measure Ω).bind Q.val = (P : Measure Ω) := by
    apply Measure.ext
    intro A hA
    rw [Measure.bind_apply hA Q.val.aemeasurable]
    exact (hPQ A hA).2.symm
  have hrows : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ᵐ x ∂(Q.val ω), kernelRow R x ∈ M := by
    apply Measure.ae_ae_of_ae_bind Q.val.aemeasurable
    rwa [hpreserve]
  filter_upwards [hrows] with ω hω
  -- The trace law represents the composed row as a barycentre of rows in M.
  obtain ⟨μ, S, _, hS, hbind⟩ := exists_kernelLaw_bind M R (kernelRow Q ω) hω
  obtain ⟨T, hT⟩ := hM μ
  have hST : S = T.val := by
    apply Subtype.ext
    exact ((isBarycentre_iff_eq_bind_provider M μ S).1 hS).trans
      ((isBarycentre_iff_eq_bind_provider M μ T.val).1 hT).symm
  -- DY-E27 puts the barycentre, and hence the composed row, in M.
  have hKS : kernelRow K ω = S := by
    apply Subtype.ext
    change K.val ω = (S : Measure Ω)
    rw [hK, Kernel.comp_apply]
    exact hbind.symm
  rw [hKS, hST]
  exact T.property

end ExtremeDecomposition

end
