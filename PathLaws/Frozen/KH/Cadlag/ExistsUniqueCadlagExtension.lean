-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.IncrementLe
public import PathLaws.Frozen.KH.Cadlag.PinnedProfiles
public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import PathLaws.Frozen.KH.Cadlag.RationalAbove
public import PathLaws.Frozen.KH.Cadlag.RationalBelow
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.Paths

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem existsUnique_cadlag_extension (f : ℚ → C(ℝ, ℝ))
    (hpin : pinned_profiles f) (hmono : monotone_increments f) :
    ∃! F : CadlagPath C(ℝ, ℝ),
      (∀ l : ℝ, Tendsto f (rationalAbove l) (𝓝 (F.1 l))) ∧
      pinned_profiles F.1 ∧ monotone_increments F.1 ∧
      (∀ (l : ℝ) (a b : ℚ), (a : ℝ) < l → l < (b : ℝ) →
        increment_le (f a) (F.1 l) ∧ increment_le (F.1 l) (f b)) ∧
      (∀ l : ℝ, ∃ L : C(ℝ, ℝ), L 0 = 0 ∧
        Tendsto f (rationalBelow l) (𝓝 L) ∧
        Tendsto F.1 (𝓝[<] l) (𝓝 L) ∧
        increment_le L (F.1 l) ∧
        ∀ q : ℚ, (q : ℝ) = l →
          increment_le L (f q) ∧ increment_le (f q) (F.1 l)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.existsUnique_cadlag_extension_provider f hpin hmono
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
