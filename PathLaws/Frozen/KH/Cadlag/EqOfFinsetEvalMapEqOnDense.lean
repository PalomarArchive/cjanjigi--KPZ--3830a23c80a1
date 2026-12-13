-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem eq_of_finset_eval_map_eq_on_dense
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure (CadlagPath E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Set ℝ) (hD : Dense D)
    (h : ∀ A : Finset D,
      μ.map (fun F (t : A) => F.1 t.1.1) =
        ν.map (fun F (t : A) => F.1 t.1.1)) : μ = ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.eq_of_finset_eval_map_eq_on_dense_provider μ ν D hD h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
