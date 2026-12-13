module

public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral

/-!
# Run 080 intake: adp_A

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.GaussianAdapters.Predicates`.

Origin: Run 077 (drafting), audited in Run 080 (group ADP-U)
-/

public section
namespace GreensCDRP.GaussianAdapters

open MeasureTheory
open scoped ENNReal

theorem isWhiteNoise_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) :
    GreensCDRP.IsWhiteNoise P W ↔ GaussianAnalysis.IsWhiteNoise volume P W := by
  exact Iff.rfl

theorem isMultipleWienerIntegral_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P) :
    GreensCDRP.IsMultipleWienerIntegral P W k I ↔
      GaussianAnalysis.IsOffDiagonalMultipleWienerIntegral volume P W k I := by
  exact Iff.rfl

end GreensCDRP.GaussianAdapters
end
