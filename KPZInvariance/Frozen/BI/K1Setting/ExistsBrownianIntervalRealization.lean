-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem exists_brownian_interval_realization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P) :
    ∃! ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P,
      (∀ a b : ℝ,
        (ζ (GaussianAnalysis.orientedIntervalTest b -
          GaussianAnalysis.orientedIntervalTest a) : Ω → ℝ) =ᵐ[P]
            fun ω => S.B ω b - S.B ω a) ∧
      (∀ y : ℝ, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
        fun ω => S.B ω y) ∧
      GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)) ∧
      Measurable[eventuallyMeasurableSpace
        (MeasurableSpace.comap S.B inferInstance) (ae P)]
        (fun ω h => (ζ h : Ω → ℝ) ω) ∧
      IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_interval_realization_provider P S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
