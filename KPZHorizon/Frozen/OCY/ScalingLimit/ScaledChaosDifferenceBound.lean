-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosTerm
public import KPZHorizon.Frozen.OCY.ScalingLimit.GreenChaosTerm
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
import KPZHorizon.Provider.OCY.ScalingLimit.ScaledChaosDifferenceBound

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon

theorem scaled_chaos_difference_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W k I)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ hK : MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume,
      Integrable (fun ω => ((scaledChaosTerm P k I N p hK -
        greenChaosTerm P k I p hR : Lp ℝ 2 P) ω) ^ 2) P ∧
      Integrable (fun z => (scaledChaosKernel k N p z -
        GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2) volume ∧
      (∫ ω, ((scaledChaosTerm P k I N p hK -
        greenChaosTerm P k I p hR : Lp ℝ 2 P) ω) ^ 2 ∂P) ≤
        (k.factorial : ℝ) * ∫ z, (scaledChaosKernel k N p z -
          GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 z) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.scaled_chaos_difference_bound_provider P W hW k I hI N p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
