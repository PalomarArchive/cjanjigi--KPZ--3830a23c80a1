-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.IsReciprocalExponentialFunctional
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
import PathLaws.KH.Provider.StationaryOCYBurke.ReciprocalExponentialFunctionalGammaOfFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem reciprocal_exponential_functional_gamma_of_full {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (β : Queues.PositiveTemperature) (lam : ℝ) (hlam : 0 < lam) :
    ∃ X : Ω → ℝ,
      (∀ᵐ ω ∂P, Queues.is_reciprocal_exponential_functional β lam (B ω) (X ω)) ∧
      HasLaw X (gammaMeasure (lam * β.val⁻¹) (β.val ^ 2)⁻¹) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.reciprocal_exponential_functional_gamma_of_full_provider P B hB β lam hlam
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
