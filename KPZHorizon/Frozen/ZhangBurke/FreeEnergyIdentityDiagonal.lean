-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedGradientTest
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.TestPartial
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.F
public import PathLaws.Frozen.KH.StationaryOneLevel.FreeEnergyVector
public import PathLaws.Frozen.KH.StationaryOneLevel.LimitKernel
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.MollificationLimit
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.BurkeFreeEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem free_energy_identity_diagonal {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (r : Fin m) (x : ℝ) (hxr : x = y r) :
    (∀ ε : PositiveReal, Integrable (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x) P) ∧
    (∀ j, Integrable (fun M => testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) x (y j)) P) ∧
    Tendsto (fun ε : PositiveReal => ∫ M,
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x ∂P)
      mollificationLimit (𝓝 (∑ j, ∫ M,
        testPartial test j (freeEnergyVector M 0 y k) * limitKernel M (k j) x (y j) ∂P)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.free_energy_identity_diagonal_provider P hB hind hm y k test r x hxr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
