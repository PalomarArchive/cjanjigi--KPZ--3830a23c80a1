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
import PathLaws.Convergence.Provider.WeakIdentification

@[expose] public section

namespace PathLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Classical ENNReal NNReal
universe u v

theorem tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals :
    ∀ (a b : ℝ) (Q : ℕ → ProbabilityMeasure C(Icc a b, ℝ))
      (P : ProbabilityMeasure C(Icc a b, ℝ)),
      IsTightMeasureSet (range (fun n ↦ (Q n : Measure C(Icc a b, ℝ)))) →
      (∀ A : Finset (Icc a b),
        Tendsto (fun n ↦ (Q n).map (fun f (u : A) ↦ f u)) atTop
          (𝓝 (P.map (fun f (u : A) ↦ f u)))) →
      Tendsto Q atTop (𝓝 P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact PathLaws.tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
