-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.RealMollifier
public import GaussianAnalysis.Frozen.KH.ExponentialMixture.BoundedGradientTest
public import GaussianAnalysis.Isonormal.Defs
public import GaussianAnalysis.Mollifier.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import PathLaws.Frozen.KH.StationaryOneLevel.F
public import PathLaws.Frozen.KH.StationaryOneLevel.FreeEnergyVector
public import PathLaws.Frozen.KH.StationaryOneLevel.Model
public import PathLaws.Frozen.KH.StationaryOneLevel.OriginalPath
public import PathLaws.Frozen.KH.StationaryOneLevel.PositiveReal
import KPZHorizon.Zhang.ModelIBP

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

theorem mollified_expected_derivative {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (ε : PositiveReal) :
    (∀ x : ℝ, Integrable (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        F M ⟨ε.val, ε.property.le⟩ x 0) P) ∧
    ∀ x : ℝ,
      Integrable (fun M => test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x) P ∧
      HasDerivAt (fun u => ∫ M,
        test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          F M ⟨ε.val, ε.property.le⟩ u 0 ∂P)
        (∫ M, test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x ∂P) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.Zhang.mollified_expected_derivative_provider P hB hind hm y k test ε
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon.Zhang

end
-- FROZEN_ANCHOR_SUFFIX_END
