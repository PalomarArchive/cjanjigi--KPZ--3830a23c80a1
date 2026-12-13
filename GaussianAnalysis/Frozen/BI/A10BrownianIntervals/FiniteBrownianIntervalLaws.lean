-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.Isonormal.BrownianIntervals

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace GaussianAnalysis

theorem finite_brownian_interval_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ))
    (hpos : IsBrownianReal (fun t ω => B ω (t : ℝ)) P)
    (hneg : IsBrownianReal (fun t ω => B ω (-(t : ℝ))) P)
    (hindep : IndepFun
      (fun ω (t : ℝ≥0) => B ω (t : ℝ))
      (fun ω (t : ℝ≥0) => B ω (-(t : ℝ))) P)
    {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    HasGaussianLaw (fun ω i => B ω (b i) - B ω (a i)) P ∧
    (∀ i, Integrable (fun ω => B ω (b i) - B ω (a i)) P ∧
      (∫ ω, B ω (b i) - B ω (a i) ∂P) = 0) ∧
    ∀ i j,
      Integrable (fun ω =>
        (B ω (b i) - B ω (a i)) * (B ω (b j) - B ω (a j))) P ∧
      (∫ ω, (B ω (b i) - B ω (a i)) *
        (B ω (b j) - B ω (a j)) ∂P) =
        inner ℝ (orientedIntervalTest (b i) - orientedIntervalTest (a i))
          (orientedIntervalTest (b j) - orientedIntervalTest (a j)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.finite_brownian_interval_laws_provider P B hpos hneg hindep a b
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis

end
-- FROZEN_ANCHOR_SUFFIX_END
