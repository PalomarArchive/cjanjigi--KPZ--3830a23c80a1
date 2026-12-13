-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.BrownianIntervals

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

theorem exists_brownian_interval_isonormal_indep {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [MeasurableSpace E]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (X : Ω → E)
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P)
    (hBX : IndepFun B X P) :
    ∃ T : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P,
      (∀ a b : ℝ,
        (T (orientedIntervalTest b - orientedIntervalTest a) : Ω → ℝ) =ᵐ[P]
          fun ω => B ω b - B ω a) ∧
      (∀ y : ℝ, (T (orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
        fun ω => B ω y) ∧
      IsIsonormalProcess P (fun f => (T f : Ω → ℝ)) ∧
      Measurable[eventuallyMeasurableSpace
        (MeasurableSpace.comap B inferInstance) (ae P)]
        (fun ω f => (T f : Ω → ℝ) ω) ∧
      IndepFun (fun ω f => (T f : Ω → ℝ) ω) X P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.exists_brownian_interval_isonormal_indep_provider P B X hpos hneg hindep hBX
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
