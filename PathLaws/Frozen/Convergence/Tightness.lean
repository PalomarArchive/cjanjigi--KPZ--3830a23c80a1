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
import PathLaws.Convergence.Provider.Tightness

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Classical ENNReal NNReal
universe u v

theorem isTightMeasureSet_continuousMap_Icc_iff :
    ∀ (a b : ℝ) (hab : a ≤ b) (S : Set (ProbabilityMeasure C(Icc a b, ℝ))),
      IsTightMeasureSet ((fun P : ProbabilityMeasure C(Icc a b, ℝ) ↦
          (P : Measure C(Icc a b, ℝ))) '' S) ↔
        (∀ ρ : ℝ≥0∞, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧ ∀ P ∈ S,
          (P : Measure C(Icc a b, ℝ)) {f | M < |f ⟨a, le_rfl, hab⟩|} ≤ ρ) ∧
        (∀ ε : ℝ, 0 < ε → ∀ ρ : ℝ≥0∞, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ S,
          (P : Measure C(Icc a b, ℝ))
            {f | ∃ u v : Icc a b, dist u v ≤ δ ∧ ε < dist (f u) (f v)} ≤ ρ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.isTightMeasureSet_continuousMap_Icc_iff_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
