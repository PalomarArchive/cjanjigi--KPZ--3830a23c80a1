module
public import GaussianAnalysis.Isonormal.ProductGaussian
import GaussianAnalysis.Isonormal.HilbertBasis

/-!
# Product-Gaussian realization of a separable Hilbert space
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- A separable Hilbert space admits the standard isonormal construction
(Nualart 2006, Definition 1.1.1) on a countable product of standard Gaussians. -/
theorem exists_productGaussian_isometry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ Φ : H →ₗᵢ[ℝ] Lp ℝ 2 (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)),
      (∀ f, Integrable (Φ f : (ℕ → ℝ) → ℝ)
        (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) ∧
        ∫ ω, (Φ f : (ℕ → ℝ) → ℝ) ω
          ∂(Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) = 0) ∧
      IsGaussianProcess (fun f => (Φ f : (ℕ → ℝ) → ℝ))
        (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) := by
  -- Choose a countable Hilbert basis and embed its index in the coordinates.
  obtain ⟨ι, hι, ⟨b⟩⟩ := exists_countable_hilbertBasis (H := H)
  let := hι
  obtain ⟨e, he⟩ := exists_injective_nat ι
  exact exists_productGaussian_isometry_of_hilbertBasis b e he

end GaussianAnalysis
end
