-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Brownian.TwoSided
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import PathLaws.Brownian.DriftedLawsAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
universe u v

namespace PathLaws

theorem is_two_sided_brownian_with_drift_iff_gaussian
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ) (hd : 0 < d) :
    is_two_sided_brownian_with_drift B P d m ↔
      IsGaussianProcess (fun t ω => B ω t) P ∧
        (∀ t, Integrable (fun ω => B ω t) P ∧
          (∫ ω, B ω t ∂P) = m * t) ∧
        ∀ s t,
          Integrable (fun ω => (B ω s - m * s) * (B ω t - m * t)) P ∧
          (∫ ω, (B ω s - m * s) * (B ω t - m * t) ∂P) =
            d * twoSidedBrownianCovariance s t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.is_two_sided_brownian_with_drift_iff_gaussian_provider P B d m hd
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
