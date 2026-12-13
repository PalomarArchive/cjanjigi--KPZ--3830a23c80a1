module

public import PathLaws.StochasticIntegral.DeterministicKernel

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

/-- Deterministic kernel stochastic Fubini on a bounded forward window;
H, Lemma Yrep and OCYchaos, KH-E37. -/
theorem deterministic_kernel_stochastic_fubini_provider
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
by
  exact deterministic_kernel_stochastic_fubini_core hB i a b hab K hK H hH hL2

end PathLaws.StochasticIntegral

end
