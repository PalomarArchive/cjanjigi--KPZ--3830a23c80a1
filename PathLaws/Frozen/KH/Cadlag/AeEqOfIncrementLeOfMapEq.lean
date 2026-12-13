-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Cadlag.IncrementLe
public import PathLaws.Frozen.KH.Cadlag.CoordinateMeasurableSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PathLaws.Cadlag.PathsAux

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped Topology
universe u

namespace PathLaws.Cadlag

theorem ae_eq_of_increment_le_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → C(ℝ, ℝ))
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hpin : ∀ᵐ ω ∂μ, X ω 0 = 0 ∧ Y ω 0 = 0)
    (horder : ∀ᵐ ω ∂μ, increment_le (X ω) (Y ω))
    (hlaw : μ.map X = μ.map Y) : X =ᵐ[μ] Y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Cadlag.ae_eq_of_increment_le_of_map_eq_provider μ X Y hX hY hpin horder hlaw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Cadlag

end
-- FROZEN_ANCHOR_SUFFIX_END
