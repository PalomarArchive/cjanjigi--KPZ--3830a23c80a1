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

theorem is_two_sided_brownian_with_drift_finite_laws
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (d m : ℝ)
    (hB : is_two_sided_brownian_with_drift B P d m)
    {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (t i)) P ∧
      (∀ i, Integrable (fun ω => B ω (t i)) P ∧
        (∫ ω, B ω (t i) ∂P) = m * t i) ∧
      ∀ i j,
        Integrable (fun ω =>
          (B ω (t i) - m * t i) * (B ω (t j) - m * t j)) P ∧
        (∫ ω, (B ω (t i) - m * t i) * (B ω (t j) - m * t j) ∂P) =
          d * twoSidedBrownianCovariance (t i) (t j) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.is_two_sided_brownian_with_drift_finite_laws_provider P B d m hB t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
