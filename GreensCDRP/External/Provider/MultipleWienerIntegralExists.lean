module
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GaussianAnalysis.MultipleIntegral.Zero
import GaussianAnalysis.MultipleIntegral.Extension
import GreensCDRP.GaussianAdapters.Predicates
import GreensCDRP.GaussianAdapters.PlaneSplitting

/-!
# Run 080 intake: greens_cdrp_multiple_wiener_integral_exists_v1

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.External.Provider.MultipleWienerIntegralExists`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-I)
-/

public section
namespace GreensCDRP.Provider
open MeasureTheory
universe u

theorem exists_isMultipleWienerIntegral :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ k : ℕ, ∃ I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      IsMultipleWienerIntegral P W k I := by
  intro Ω _ P _ W hW k
  cases k with
  | zero =>
    obtain ⟨I, hI⟩ :=
      GaussianAnalysis.exists_isOffDiagonalMultipleWienerIntegral_zero volume P W
    exact ⟨I,
      (GreensCDRP.GaussianAdapters.isMultipleWienerIntegral_iff P W 0 I).mpr hI⟩
  | succ k =>
    obtain ⟨I, hI, _⟩ :=
      GaussianAnalysis.exists_isOffDiagonalMultipleWienerIntegral_succ volume
        GreensCDRP.GaussianAdapters.volume_plane_splits P W
        ((GreensCDRP.GaussianAdapters.isWhiteNoise_iff P W).mp hW) k
    exact ⟨I,
      (GreensCDRP.GaussianAdapters.isMultipleWienerIntegral_iff P W (k + 1) I).mpr hI⟩

end GreensCDRP.Provider
end

