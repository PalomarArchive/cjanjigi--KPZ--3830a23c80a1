-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedIntervalTest
public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import KPZHorizon.Frozen.ZhangModel.OneLevelNoise
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.EnvironmentAtScale
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.Noise
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.ModelIBP

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem exists_isonormal_environment {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∃ W : OneLevelNoise → Model β φ.toFun → ℝ, IsIsonormalProcess P W ∧
      (∀ (i : Fin 2) (t : ℝ), ∀ᵐ M ∂P,
        W (PiLp.single 2 i (orientedIntervalTest t)) M = M.val i t) ∧
      (∀ (ε : PositiveReal) (i : Fin 2) (t : ℝ), ∀ᵐ M ∂P,
        W (PiLp.single 2 i (φ.slopeTest ε t)) M = noise M ε i t ∧
        W (PiLp.single 2 i (φ.intervalTest ε t)) M =
          environment M ⟨ε.val, ε.property.le⟩ i t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.exists_isonormal_environment_provider P hB hind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
