-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.StripCoupling.SignedSdRowInterval
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledStripLift
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosTerm
public import KPZHorizon.Frozen.OCY.ScalingLimit.GreenChaosTerm
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZHorizon.Provider.OCY.ScalingLimit.ExistsOcyScalingCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem exists_ocy_scaling_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (β : ℝ) (hβ : 0 < β) (βN : ℕ+ → InverseTemperature)
    (hβN : Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) atTop (𝓝 β)) :
    ∃ S : (N : ℕ+) → Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ]
        Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (∀ (N : ℕ+) (f : Lp ℝ 2 sdNoiseMeasure),
        (S N f : ℝ × ℝ → ℝ) =ᵐ[volume] scaledStripLift N (f : ℤ × ℝ → ℝ)) ∧
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ (N : ℕ+) (r : ℤ), Measurable (B N r)) ∧
      (∀ (N : ℕ+) (r : ℤ), PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N : ℕ+, iIndepFun (B N) P) ∧
      (∀ (N : ℕ+) (r : ℤ) (u : ℝ),
        (fun ω => B N r ω u) =ᵐ[P] W (S N (signedSdRowInterval r u))) ∧
      (∀ (N : ℕ+) (r : ℤ) (a b : ℝ), a ≤ b →
        W (S N (sdRowInterval r a b)) =ᵐ[P] fun ω => B N r ω b - B N r ω a) ∧
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        GreensCDRP.sheGreen (Z q.2) β q.1) ∧
      (∀ N : ℕ+, Measurable
        (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
          scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1)) ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ hK : ∀ (k : ℕ) (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples),
        MemLp (scaledChaosKernel k N p) 2 volume,
    ∃ hR : ∀ (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples),
        MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume,
      (∀ (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples),
        scaledChaosTerm P 0 (I 0) N p (hK 0 N p) =
          pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 • Lp.const 2 P (1 : ℝ)) ∧
      (∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        greenChaosTerm P 0 (I 0) p (hR 0 p) =
          GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) •
            Lp.const 2 P (1 : ℝ)) ∧
      ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        (∀ N : ℕ+,
          ∃ hZN : MemLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) 2 P,
            HasSum (fun k => ((N : ℝ) ^ (1 / 4 : ℝ) * (βN N).1) ^ k •
              scaledChaosTerm P k (I k) N p (hK k N p))
              (hZN.toLp (fun ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p))) ∧
        (∃ hZ : MemLp (fun ω => GreensCDRP.sheGreen (Z ω) β p) 2 P,
          HasSum (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k p))
            (hZ.toLp (fun ω => GreensCDRP.sheGreen (Z ω) β p))) ∧
        (∀ k : ℕ,
          (∀ N : ℕ+, Integrable (fun ω =>
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ((scaledChaosTerm P k (I k) N p (hK k N p) -
              greenChaosTerm P k (I k) p (hR k p) : Lp ℝ 2 P) ω) ^ 2 ∂P) atTop (𝓝 0)) ∧
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun (N : ℕ+) ω => scaledOcyKernel (fun r => B N r ω) (βN N) N p) atTop
          (fun ω => GreensCDRP.sheGreen (Z ω) β p) (fun _ => P) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_ocy_scaling_coupling_provider P W hW β hβ βN hβN
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
