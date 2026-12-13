module
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GaussianAnalysis.WhiteNoise.Existence
import GreensCDRP.GaussianAdapters.PlaneSeparability
import GreensCDRP.GaussianAdapters.Predicates

/-!
# Run 080 intake: greens_cdrp_white_noise_exists_v1

Conditional calibration: a proof modulo the interface of an unproved predecessor; not a calibration of this item. Module `GreensCDRP.External.Provider.WhiteNoiseExists`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-W); the assembly is a proof modulo the interface of ga_W2
-/

public section
namespace GreensCDRP.Provider
open MeasureTheory
universe u

theorem exists_isWhiteNoise :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsWhiteNoise P W := by
  let := GreensCDRP.GaussianAdapters.separableSpace_plane_L2
  obtain ⟨Ω, m, P, W, hP, hW⟩ :=
    GaussianAnalysis.exists_isWhiteNoise.{u} (volume : Measure (ℝ × ℝ))
  let : MeasurableSpace Ω := m
  exact ⟨Ω, m, P, W, hP, (GreensCDRP.GaussianAdapters.isWhiteNoise_iff P W).mpr hW⟩

end GreensCDRP.Provider
end

