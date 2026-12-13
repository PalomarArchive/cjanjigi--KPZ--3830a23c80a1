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
import PathLaws.KH.Provider.StationaryOCYBurke.RFreeEnergyZeroTemperatureAe

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

theorem free_energy_zero_temperature_ae (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) (hJi : OrdConnected J) :
    ∀ᵐ M ∂P, Filter.Tendsto (fun β : PositiveReal => uniformError M β 0 J)
      zeroTemperatureLimit (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.R.free_energy_zero_temperature_ae_provider n α P hB hind J hJ hJi
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY.R

end
-- FROZEN_ANCHOR_SUFFIX_END
