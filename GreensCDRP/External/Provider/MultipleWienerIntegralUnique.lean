module

public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GaussianAnalysis.MultipleIntegral.Uniqueness
import GreensCDRP.GaussianAdapters.Predicates
import GreensCDRP.GaussianAdapters.PlaneSplitting

/-!
# Run 080 intake: greens_cdrp_multiple_wiener_integral_unique_v1

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.External.Provider.MultipleWienerIntegralUnique`.

Origin: Run 077 (drafting), audited in Run 080 (group ADP-U)
-/

public section
namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem isMultipleWienerIntegral_unique :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ (k : ℕ) (I J : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      IsMultipleWienerIntegral P W k I → IsMultipleWienerIntegral P W k J → I = J := by
  intro Ω _ P _ W _hW k I J hI hJ
  exact GaussianAnalysis.isOffDiagonalMultipleWienerIntegral_unique volume
    GaussianAdapters.volume_plane_splits P W k I J
    ((GaussianAdapters.isMultipleWienerIntegral_iff P W k I).mp hI)
    ((GaussianAdapters.isMultipleWienerIntegral_iff P W k J).mp hJ)

end GreensCDRP.Provider
end
