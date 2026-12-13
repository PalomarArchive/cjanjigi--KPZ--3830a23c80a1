-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
import GreensCDRP.Bridge.Provider.SupMoment

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem brownianBridge_sup_moment_le :
    ∀ p : ℝ, 1 < p →
      ∃ C : ℝ, 0 < C ∧
        ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
          IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
          ∀ {s t : ℝ} (h : s < t) (y x : ℝ),
            let ν := (brownianBridgeLaw h y x W : Measure (Path s t))
            Integrable (fun w : Path s t => ‖w‖ ^ p) ν ∧
              (∫ w : Path s t, ‖w‖ ^ p ∂ν) ^ (1 / p) ≤
                C * (|t - s| ^ (1 / 2 : ℝ) + |y| + |x - y|) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.brownianBridge_sup_moment_le_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
