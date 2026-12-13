module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Run 057 item CM: measurability of continuous-function-valued maps on the ordered quadruples

The set `timeOrderedQuadruples` of quadruples `(s, y, t, x)` with `s ≤ t` is closed, and a map into the
continuous functions on `timeOrderedQuadruples × ℝ` is measurable exactly when each of its evaluations is.

Origin: Run 055 (R3, field assembly); intake audit T (Run 057), which narrowed the imports and
proposed the name.
-/

public section

namespace GreensCDRP

open MeasureTheory

theorem isClosed_orderedQuad : IsClosed timeOrderedQuadruples := by
  exact isClosed_le continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))

theorem measurable_continuousMap_orderedQuad_iff_eval {Ω : Type*} {m : MeasurableSpace Ω}
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) :
    Measurable[m] Z ↔ ∀ q : ↥timeOrderedQuadruples × ℝ, Measurable[m] (fun ω => Z ω q) := by
  have : LocallyCompactSpace ↥timeOrderedQuadruples := isClosed_orderedQuad.locallyCompactSpace
  exact ContinuousMap.measurable_iff_eval

end GreensCDRP

end
