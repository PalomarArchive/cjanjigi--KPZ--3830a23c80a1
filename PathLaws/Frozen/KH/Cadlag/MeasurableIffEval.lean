-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.Eval
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem measurable_iff_eval {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] (X : Ω → CadlagPath E) :
    Measurable X ↔ ∀ t : ℝ, Measurable (fun ω => eval t (X ω)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.measurable_iff_eval_provider X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
