-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.CadlagPath
public import PathLaws.Frozen.KH.Cadlag.DenseRestriction
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem measurableSpace_eq_comap_denseRestriction
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (D : Set ℝ) (hD : Dense D) :
    (inferInstance : MeasurableSpace (CadlagPath E)) =
      MeasurableSpace.comap (denseRestriction (E := E) D) MeasurableSpace.pi :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.measurableSpace_eq_comap_denseRestriction_provider D hD
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
