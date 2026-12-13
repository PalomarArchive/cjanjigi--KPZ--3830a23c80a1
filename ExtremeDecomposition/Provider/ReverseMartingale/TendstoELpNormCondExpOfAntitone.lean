module

public import ExtremeDecomposition.ReverseMartingaleAux

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal MeasureTheory Topology

namespace ExtremeDecomposition

/-- Conditional expectations of an integrable real function on decreasing σ-algebras
converge in L¹ to the conditional expectation on their intersection.
This is the standard L¹ companion to the almost-sure reverse martingale limit used
in Dynkin's Corollary to Lemma 4.2, (5.2), Theorem 7.1(c), and (9.6). -/
theorem tendsto_eLpNorm_condExp_of_antitone_provider {Ω : Type*} [m0 : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : Antitone ℱ) (hℱ_le : ∀ n, ℱ n ≤ m0) (f : Ω → ℝ) (hf : Integrable f P) :
    Tendsto (fun n => eLpNorm (P[f|ℱ n] - P[f|⨅ n, ℱ n]) 1 P) atTop (𝓝 0) := by
  exact tendsto_eLpNorm_condExp_of_antitone_integrable P ℱ hℱ hℱ_le f hf

end ExtremeDecomposition
