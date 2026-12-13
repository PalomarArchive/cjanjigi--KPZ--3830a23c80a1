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
public import PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Frozen.KH.StationaryOCYBurke.Q
public import PathLaws.Frozen.KH.StationaryOCYBurke.Z
import PathLaws.Polymer.StationaryOCY.Burke

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

theorem terminal_level {β : PositiveReal} {n : ℕ} (M : Model β n) (x : ℝ) :
    Z M x (Fin.last n) = Real.exp (β.val * M.val (Fin.last n) x) ∧
      F M x (Fin.last n) = M.val (Fin.last n) x ∧
      Q M x (Fin.last n) = Measure.dirac (fun _ => 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StationaryOCY.terminal_level_provider M x
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StationaryOCY

end
-- FROZEN_ANCHOR_SUFFIX_END
