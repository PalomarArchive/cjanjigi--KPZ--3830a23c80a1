-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.RationalFiniteEval
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.Topology.Instances.Rat
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem eq_of_rationalFiniteEval_map_eq
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (CadlagPath E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Finset ℚ,
      μ.map (rationalFiniteEval A) = ν.map (rationalFiniteEval A)) : μ = ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.eq_of_rationalFiniteEval_map_eq_provider μ ν h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
