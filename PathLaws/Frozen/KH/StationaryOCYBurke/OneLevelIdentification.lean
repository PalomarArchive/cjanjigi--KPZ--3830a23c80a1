-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PathLaws.Frozen.KH.StationaryOCYBurke.F
public import PathLaws.Frozen.KH.StationaryOCYBurke.G
public import PathLaws.Frozen.KH.StationaryOCYBurke.IntegralDomain
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Q
public import PathLaws.Frozen.KH.StationaryOCYBurke.V
public import PathLaws.Frozen.KH.StationaryOCYBurke.Z
public import PathLaws.Frozen.KH.StationaryOneLevel.F
public import PathLaws.Frozen.KH.StationaryOneLevel.G
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.Q
public import PathLaws.Frozen.KH.StationaryOneLevel.V
public import PathLaws.Frozen.KH.StationaryOneLevel.Z
import PathLaws.Polymer.StationaryOCY.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem one_level_identification {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) :
    ∃ h : integral_domain β (fun i => StationaryOneLevel.originalPath M i),
      (∀ (u : ℝ) (k : Fin 2),
        Z ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u k = StationaryOneLevel.Z M 0 u k ∧
        F ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u k = StationaryOneLevel.F M 0 u k ∧
        Q ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u k =
          (StationaryOneLevel.Q M 0 u k).map (fun γ _ => γ)) ∧
      (∀ u, V ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u 0 = StationaryOneLevel.V M 0 u ∧
        G ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u 0 = StationaryOneLevel.G M 0 u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.one_level_identification_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
