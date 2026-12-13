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
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
import GreensCDRP.Bridge.Provider.FiniteDimIncrementMoment

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem brownianBridgeFiniteDim_increment_moment_le :
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (τ : Fin 4 → ℝ) (hτ : StrictMono τ) (y x : ℝ),
        let L := |τ 3 - τ 0|
        let d := |τ 2 - τ 1|
        let BB := p2pFiniteDimLaw (k := 2) 1 0 y x τ hτ
          (by simp) (by intro w i; simp)
        let moment := fun (w : Fin 2 → ℝ) => |w 0 - w 1| ^ p
        Integrable moment BB ∧
          (∫ w, moment w ∂BB) ≤ C * (d ^ (p / 2) + d ^ p / L ^ p *
            (L ^ (p / 2) + |x - y| ^ p)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.brownianBridgeFiniteDim_increment_moment_le_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
