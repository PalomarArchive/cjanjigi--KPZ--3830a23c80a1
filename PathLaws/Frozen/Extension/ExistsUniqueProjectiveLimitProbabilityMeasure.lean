-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PathLaws.Extension.Provider.KolmogorovExtension

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Classical ENNReal NNReal
universe u v

theorem existsUnique_projective_limit_probability_measure :
    ∀ (ι : Type u) (α : ι → Type v) [∀ i, MeasurableSpace (α i)]
      [∀ i, StandardBorelSpace (α i)],
    ∀ (P : ∀ F : Finset ι, Measure (∀ i : F, α i)) [∀ F, IsProbabilityMeasure (P F)],
      IsProjectiveMeasureFamily P →
      ∃! μ : Measure (∀ i, α i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.existsUnique_projective_limit_probability_measure_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
