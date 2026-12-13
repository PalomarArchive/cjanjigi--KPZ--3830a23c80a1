module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic

/-!
# Run 080 intake: adp_AS_sep

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.GaussianAdapters.PlaneSeparability`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-W)
-/

public section
namespace GreensCDRP.GaussianAdapters
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

theorem separableSpace_plane_L2 :
    SeparableSpace (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := by
  let : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (volume : Measure (ℝ × ℝ)) :=
    MeasureTheory.isSeparable_of_sigmaFinite volume
  let : SecondCountableTopology (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) := inferInstance
  infer_instance

end GreensCDRP.GaussianAdapters
end

