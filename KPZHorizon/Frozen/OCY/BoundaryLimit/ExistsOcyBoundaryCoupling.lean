-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import KPZHorizon.Frozen.OCY.StripCoupling.SignedSdRowInterval
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledStripLift
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import KPZHorizon.Frozen.OCY.BoundaryLimit.BoundaryMeanGrowth
public import KPZHorizon.Frozen.OCY.BoundaryLimit.ScaledOcyBoundaryValue
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import KPZHorizon.Provider.OCY.BoundaryLimit.ExistsOcyBoundaryCoupling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem exists_ocy_boundary_coupling {Ω : Type*} [MeasurableSpace Ω]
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
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        GreensCDRP.sheGreen (Z q.2) β q.1) ∧
      (∀ N : ℕ+, Measurable
        (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
          scaledOcyKernel (fun r => B N r q.2) (βN N) N q.1)) ∧
      (∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        (∀ N : ℕ+, Integrable (fun ω =>
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |scaledOcyKernel (fun r => B N r ω) (βN N) N p -
            GreensCDRP.sheGreen (Z ω) β p| ^ 2 ∂P) atTop (𝓝 0)) ∧
      (∀ f : Ω → ℝ → ℝ,
        Measurable (Function.uncurry f) → (∀ (ω : Ω) (x : ℝ), 0 < f ω x) →
        boundary_mean_growth P f →
        (∀ N : ℕ+, IndepFun f (fun ω p =>
          scaledOcyKernel (fun r => B N r ω) (βN N) N p) P) →
        IndepFun f (fun ω => GreensCDRP.sheGreen (Z ω) β) P →
        ∀ (t y : ℝ) (ht : 0 < t),
        ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → ℝ, ∃ V : Ω → ℝ,
          (∀ N : ℕ+, AEMeasurable (U N) P) ∧ Integrable V P ∧
          (∀ᵐ ω ∂P, GreensCDRP.she_solution_value (Z ω) β 0 t y ht (f ω) (V ω)) ∧
          (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N →
            scaled_ocy_boundary_value (fun r => B N r ω) (βN N) N t y ht (f ω) (U N ω)) ∧
          (∀ N : ℕ+, N₀ ≤ N → Integrable (U N) P ∧
            Integrable (fun ω => |U N ω - V ω|) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω, |U N ω - V ω| ∂P) atTop (𝓝 0)) ∧
      (∀ (k : ℕ) (f : Fin k → Ω → ℝ → ℝ),
        (∀ i : Fin k, Measurable (Function.uncurry (f i))) →
        (∀ (i : Fin k) (ω : Ω) (x : ℝ), 0 < f i ω x) →
        (∀ i : Fin k, boundary_mean_growth P (f i)) →
        (∀ (i : Fin k) (N : ℕ+), IndepFun (f i) (fun ω p =>
          scaledOcyKernel (fun r => B N r ω) (βN N) N p) P) →
        (∀ i : Fin k, IndepFun (f i) (fun ω => GreensCDRP.sheGreen (Z ω) β) P) →
        ∀ (t : ℝ) (ht : 0 < t) (m : ℕ) (y : Fin m → ℝ),
        ∃ N₀ : ℕ+, ∃ U : ℕ+ → Ω → Fin k → Fin m → ℝ,
        ∃ V : Ω → Fin k → Fin m → ℝ,
          (∀ N : ℕ+, AEMeasurable (U N) P) ∧
          (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => V ω i j) P) ∧
          (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin m),
            GreensCDRP.she_solution_value (Z ω) β 0 t (y j) ht (f i ω) (V ω i j)) ∧
          (∀ᵐ ω ∂P, ∀ N : ℕ+, N₀ ≤ N → ∀ (i : Fin k) (j : Fin m),
            scaled_ocy_boundary_value (fun r => B N r ω) (βN N) N t (y j) ht
              (f i ω) (U N ω i j)) ∧
          (∀ N : ℕ+, N₀ ≤ N →
            (∀ (i : Fin k) (j : Fin m), Integrable (fun ω => U N ω i j) P) ∧
            Integrable (fun ω => ∑ i : Fin k, ∑ j : Fin m,
              |U N ω i j - V ω i j|) P) ∧
          Tendsto (fun N : ℕ+ => ∫ ω,
            ∑ i : Fin k, ∑ j : Fin m, |U N ω i j - V ω i j| ∂P) atTop (𝓝 0) ∧
          TendstoInDistribution U atTop V (fun _ => P) P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_ocy_boundary_coupling_provider P W hW β hβ βN hβN
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
