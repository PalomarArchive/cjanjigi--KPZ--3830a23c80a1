-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.StochasticIntegral.ExplicitDensity

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem explicitDensity_conditional_charFun
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B P)
    (L : Iic T → Ω → ℝ)
    (hLmeas : ∀ u, Measurable[ℱ u.1] (L u))
    (hLpos : ∀ᵐ ω ∂P, ∀ u : Iic T, 0 < L u ω)
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hU : ∀ u : Iic T, Measurable[ℱ u.1] (fun ω => U ω u))
    (f : ι → elementaryIntegralDomain ℱ T P)
    (hf : ∀ i, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (f i).1 z = L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i)
    (I : ι → Iic T → Ω → ℝ)
    (hI : ∀ i, IsContinuousBrownianIntegral hB i (f i) (I i))
    (hLint : ∀ᵐ ω ∂P, ∀ u : Iic T, L u ω = 1 + ∑ i, I i u ω)
    (s t : Iic T) (hst : s ≤ t) (θ : EuclideanSpace ℝ ι) :
    Integrable (fun ω => Complex.exp
      (Complex.I * (inner ℝ θ
        (driftCorrectedProcess B U t ω - driftCorrectedProcess B U s ω) : ℂ)))
      (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))) ∧
      MeasureTheory.condExp (ℱ s.1)
        (P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω)))
        (fun ω => Complex.exp (Complex.I * (inner ℝ θ
          (driftCorrectedProcess B U t ω - driftCorrectedProcess B U s ω) : ℂ)))
        =ᵐ[P.withDensity (fun ω => ENNReal.ofReal (L ⟨T, le_rfl⟩ ω))]
        fun _ => (Real.exp
          (-(((t.1 : ℝ) - (s.1 : ℝ)) * ‖θ‖ ^ 2) / 2) : ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.explicitDensity_conditional_charFun_provider hB L hLmeas hLpos U hU f hf I hI hLint s t hst θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
