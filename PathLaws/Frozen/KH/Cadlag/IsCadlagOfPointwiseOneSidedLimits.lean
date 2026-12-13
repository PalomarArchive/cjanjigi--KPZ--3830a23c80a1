-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem isCadlag_of_pointwise_one_sided_limits
    (f L : ℝ → C(ℝ, ℝ)) (hpin : pinned_profiles f)
    (hmono : monotone_increments f)
    (hright : ∀ l x : ℝ,
      Tendsto (fun α : ℝ => f α x) (𝓝[>] l) (𝓝 (f l x)))
    (hleft : ∀ l x : ℝ,
      Tendsto (fun α : ℝ => f α x) (𝓝[<] l) (𝓝 (L l x))) :
    IsCadlag f ∧ ∀ l : ℝ, Tendsto f (𝓝[<] l) (𝓝 (L l)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.isCadlag_of_pointwise_one_sided_limits_provider f L hpin hmono hright hleft
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
