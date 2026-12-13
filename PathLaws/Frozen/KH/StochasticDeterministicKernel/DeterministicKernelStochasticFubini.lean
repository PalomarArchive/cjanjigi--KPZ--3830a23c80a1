-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P13ContinuousIntegral.IsContinuousBrownianIntegral
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelTriangle
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelInput
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelL2
import PathLaws.KH.Provider.StochasticDeterministicKernel.DeterministicKernelStochasticFubini

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

theorem deterministic_kernel_stochastic_fubini
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {A : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ A T B P) (i : ι)
    (a b : Set.Iic T) (hab : a ≤ b)
    (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 =>
      K z.1.1 z.1.2))
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : deterministic_kernel_l2 K H P a b) :
    ∃ (F : Set.Iic T → elementaryIntegralDomain ℱ T P)
      (g : elementaryIntegralDomain ℱ T P),
      (∀ᵐ t ∂(occupationTimeMeasure T).restrict (Set.Ioc a b),
        ∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t).1 z = deterministicKernelInput K H a t z.1 z.2) ∧
      Integrable F ((occupationTimeMeasure T).restrict (Set.Ioc a b)) ∧
      g = (∫ t in Set.Ioc a b, F t ∂occupationTimeMeasure T) ∧
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        Integrable (fun t => deterministicKernelInput K H a t z.1 z.2)
          ((occupationTimeMeasure T).restrict (Set.Ioc a b)) ∧
        g.1 z = ∫ t in Set.Ioc a b,
          deterministicKernelInput K H a t z.1 z.2 ∂occupationTimeMeasure T) ∧
      Integrable (fun t => brownianIntegralL2 hB i b (F t))
        ((occupationTimeMeasure T).restrict (Set.Ioc a b)) ∧
      brownianIntegralL2 hB i b g =
        ∫ t in Set.Ioc a b, brownianIntegralL2 hB i b (F t)
          ∂occupationTimeMeasure T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StochasticIntegral.deterministic_kernel_stochastic_fubini_provider hB i a b hab K hK H hH hL2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StochasticIntegral

end
-- FROZEN_ANCHOR_SUFFIX_END
