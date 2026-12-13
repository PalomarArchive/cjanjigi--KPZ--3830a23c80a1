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
public import PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import PathLaws.Frozen.KH.StationaryOCYBurke.FreeEnergyOutput
public import PathLaws.Frozen.KH.StationaryOCYBurke.G
public import PathLaws.Frozen.KH.StationaryOCYBurke.Horizontal
public import PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval
public import PathLaws.Frozen.KH.StationaryOCYBurke.IsStandardBrownianOn
public import PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpaceMeasurable
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.ScaledLogGammaLaw
public import PathLaws.Frozen.KH.StationaryOCYBurke.V
import PathLaws.KH.Provider.StationaryOCYBurke.BurkeFullFreeEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem burke_full_free_energy (n : ℕ+) (β : PositiveReal)
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (freeEnergyOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => V M (x.val i) i) (scaledLogGammaLaw β) P) ∧
      (∀ᵐ M ∂P, (∀ k, Continuous (horizontal M x k)) ∧
        ∀ i, 0 < G M (x.val i) i ∧ V M (x.val i) i = β.val⁻¹ * Real.log (G M (x.val i) i)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.burke_full_free_energy_provider n β P hB hind x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
