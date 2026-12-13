-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.RF
public import PathLaws.Frozen.KH.StationaryOCYBurke.RL
public import PathLaws.Frozen.KH.StationaryOCYBurke.RModel
public import PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit
import PathLaws.KH.Provider.StationaryOCYBurke.RFreeEnergyMixedSecondMomentsZeroTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

theorem free_energy_mixed_second_moments_zero_temperature (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P) (u v : ℝ) :
    (∀ β : PositiveReal, Integrable (fun M => F M β u * F M β v) P) ∧
      Integrable (fun M => L M u * L M v) P ∧
      Filter.Tendsto (fun β : PositiveReal => ∫ M, F M β u * F M β v ∂P)
        zeroTemperatureLimit (𝓝 (∫ M, L M u * L M v ∂P)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.R.free_energy_mixed_second_moments_zero_temperature_provider n α P hB hind u v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY.R

end
-- FROZEN_ANCHOR_SUFFIX_END
