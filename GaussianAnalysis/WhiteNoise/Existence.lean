module
public import GaussianAnalysis.WhiteNoise.Defs
import GaussianAnalysis.Isonormal.Existence
import GaussianAnalysis.Isonormal.LinearIsometry
import GaussianAnalysis.Isonormal.MeasurePreserving

/-!
# Run 080 intake: ga_W

Conditional calibration: a proof modulo the interface of an unproved predecessor; not a calibration of this item. Module `GaussianAnalysis.WhiteNoise.Existence`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-W), with T : Type* (audit fix); the conditional calibration is a proof modulo the interface of ga_W2
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

universe u

theorem exists_isWhiteNoise {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SeparableSpace (Lp ℝ 2 μ)] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 μ → Ω → ℝ), IsProbabilityMeasure P ∧ IsWhiteNoise μ P W := by
  obtain ⟨Φ, hmean, hG⟩ :=
    exists_productGaussian_isometry (H := Lp ℝ 2 μ)
  exact exists_isIsonormalProcess_in_universe (ℕ → ℝ)
    (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1))
    (fun f => (Φ f : (ℕ → ℝ) → ℝ))
    (isIsonormalProcess_of_linearIsometry _ Φ hmean hG)

end GaussianAnalysis
end
