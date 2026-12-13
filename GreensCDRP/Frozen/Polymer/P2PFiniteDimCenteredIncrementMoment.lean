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
import GreensCDRP.Polymer.Provider.P2PFiniteDimCenteredIncrementMoment

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem p2pFiniteDim_centered_increment_moment_le_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B γ : ℝ, 1 < T → 1 < B → 1 < γ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
          τ 0 ∈ Set.Icc (-T) T → τ (Fin.last (k + 1)) ∈ Set.Icc (-T) T →
        ∀ (y x β : ℝ), β ∈ Set.Icc (-B) B →
          ∃ hden hstep,
            let Q := p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep
            let s := τ 0
            let t := τ (Fin.last (k + 1))
            let mean := fun u : ℝ => (t - u) / (t - s) * y + (u - s) / (t - s) * x
            ∀ (i j : Fin (k + 2)), i < j →
              let z := fun (w : Fin k → ℝ) =>
                (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)
              let moment := fun (w : Fin k → ℝ) =>
                |(z w j - mean (τ j)) - (z w i - mean (τ i))| ^ γ
              Integrable moment Q ∧
                (∫ w, moment w ∂Q) ≤
                  C * |τ j - τ i| ^ (γ / 2) * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.p2pFiniteDim_centered_increment_moment_le_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
