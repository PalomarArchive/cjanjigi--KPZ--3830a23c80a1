-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.IncrementLe
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem dist_le_increment_gap (f g : C(ℝ, ℝ))
    (hf : f 0 = 0) (hg : g 0 = 0) (hfg : increment_le f g)
    (A B x : ℝ) (hA : A ≤ 0) (hB : 0 ≤ B) (hx : x ∈ Icc A B) :
    dist (f x) (g x) ≤ (g B - g A) - (f B - f A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.dist_le_increment_gap_provider f g hf hg hfg A B x hA hB hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
