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
import GreensCDRP.Polymer.Provider.P2PFiniteDimRNBounds

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem p2pFiniteDim_rnDeriv_bounds_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B : ℝ, 1 < T → 1 < B → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
        τ 0 ∈ Set.Icc (-T) T → τ (Fin.last (k + 1)) ∈ Set.Icc (-T) T →
      ∀ (y x β : ℝ), β ∈ Set.Icc (-B) B →
        ∃ hden hstep,
          let Q := p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep
          let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
          Q ≪ BB ∧ ∀ᵐ w ∂BB,
            let z : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
            let ratio :=
              (∏ i : Fin (k + 1),
                Z ω (⟨(τ i.castSucc, z i.castSucc, τ i.succ, z i.succ),
                  (hτ Fin.castSucc_lt_succ).le⟩, β)) /
              Z ω (⟨(τ 0, y, τ (Fin.last (k + 1)), x),
                hτ.monotone (Fin.zero_le _)⟩, β)
            let weight := ∏ i : Fin (k + 1),
              (1 + |z i.succ| ^ (4 : ℝ) + |z i.castSucc| ^ (4 : ℝ))
            let r := Q.rnDeriv BB w
            0 < ratio ∧ r = ENNReal.ofReal ratio ∧ r < ∞ ∧
              C⁻¹ * weight⁻¹ ≤ r.toReal ∧ r.toReal ≤ C * weight :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.p2pFiniteDim_rnDeriv_bounds_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
