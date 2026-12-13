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
import GreensCDRP.Bridge.Provider.FiniteDimIncrementLaw

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem brownianBridgeFiniteDim_map_increment_eq_gaussianReal :
    ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ)
      (i j : Fin (k + 2)), i < j →
      let L := τ (Fin.last (k + 1)) - τ 0
      let d := τ j - τ i
      let variance := d * (L - d) / L
      let z := fun (w : Fin k → ℝ) => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
      let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
      0 ≤ variance ∧
        BB.map (fun w => z w j - z w i) =
          gaussianReal (d / L * (x - y)) variance.toNNReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.brownianBridgeFiniteDim_map_increment_eq_gaussianReal_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
