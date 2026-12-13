module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.Isonormal.ProductGaussian
import GaussianAnalysis.Isonormal.LinearIsometry

/-!
# White noise on an arbitrary measure space
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

universe v

/-- Every measure admits white noise indexed by its L² space (Nualart 2006, §1.1.2).
The probability space lies in the same universe as the original measure space. -/
theorem exists_isWhiteNoise_of_measure {T : Type v} [MeasurableSpace T]
    (μ : Measure T) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 μ → Ω → ℝ), IsProbabilityMeasure P ∧ IsWhiteNoise μ P W := by
  -- Use a Hilbert basis of L²(μ), with its own index as the Gaussian coordinates.
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  obtain ⟨Φ, hmean, hG⟩ :=
    exists_productGaussian_isometry_of_hilbertBasis b (id : w → w) Function.injective_id
  -- The isometry supplies the covariance and a.e. linearity of white noise.
  refine ⟨w → ℝ, inferInstance, Measure.infinitePi (fun _ : w => gaussianReal 0 1),
    (fun f => (Φ f : (w → ℝ) → ℝ)), inferInstance, ?_⟩
  exact isIsonormalProcess_of_linearIsometry _ Φ hmean hG

end GaussianAnalysis
end
