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
public import PathLaws.Frozen.KH.StationaryOCYBurke.RModel
public import PathLaws.Frozen.KH.StationaryOCYBurke.RUniformError
public import PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit
import PathLaws.KH.Provider.StationaryOCYBurke.RShiftedFreeEnergyZeroTemperature

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

theorem shifted_free_energy_zero_temperature (n : ℕ+)
    (P : Measure (Model 1 n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model 1 n.val => M.val i) P)
    (k : Fin (n.val + 1)) (J : Set ℝ) (hJ : IsCompact J) (p : ℝ) (hp : 0 < p) :
    (∀ β : PositiveReal,
      AEMeasurable (fun M => uniformError M β k J ^ p) P ∧
        (∫⁻ M, uniformError M β k J ^ p ∂P) < ∞) ∧
      Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β k J ^ p ∂P)
        zeroTemperatureLimit (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.R.shifted_free_energy_zero_temperature_provider n P hB hind k J hJ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY.R

end
-- FROZEN_ANCHOR_SUFFIX_END
