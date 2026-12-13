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
public import PathLaws.Frozen.KH.StationaryOneLevel.G
public import PathLaws.Frozen.KH.StationaryOneLevel.Hamiltonian
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
import PathLaws.KH.Provider.StationaryOCYBurke.GammaLawZhangOfFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem gamma_law_zhang_of_full {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ) :
    HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      (∀ᵐ M ∂P,
        IntegrableOn (fun γ => Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
          StationaryOneLevel.originalPath M 1 c - γ))) (Ioi 0) ∧
        0 < (∫ γ in Ioi 0, Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
          StationaryOneLevel.originalPath M 1 c - γ))) ∧
        StationaryOneLevel.G M 0 c = (∫ γ in Ioi 0,
          Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
            StationaryOneLevel.originalPath M 1 c - γ)))⁻¹) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.gamma_law_zhang_of_full_provider P hB hind c
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
