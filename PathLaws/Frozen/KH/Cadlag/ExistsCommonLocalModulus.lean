-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.MonotoneIncrements
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem exists_common_local_modulus (f : ℚ → C(ℝ, ℝ))
    (hmono : monotone_increments f) (a b : ℚ) (hab : a ≤ b)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, a ≤ q → q ≤ b →
      ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (f q x) (f q y) < ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.exists_common_local_modulus_provider f hmono a b hab K hK ε hε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
