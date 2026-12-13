-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.BI.P13ContinuousIntegral.IsContinuousBrownianIntegral
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelTriangle
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelInput
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelL2
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.PredictableL2On
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.IsC1DeterministicKernelOn
import PathLaws.KH.Provider.StochasticDeterministicKernel.DeterministicKernelStochasticLeibniz

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.StochasticIntegral

theorem deterministic_kernel_stochastic_leibniz
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {A : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ A T B P) (i : ι)
    (a b : Set.Iic T) (hab : a ≤ b) (K D : ℝ → ℝ → ℝ)
    (hK : is_c1_deterministic_kernel_on K D a.1 b.1)
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : predictable_l2_on H P a b) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ deterministicKernelTriangle a.1 b.1,
      |K z.1 z.2| ≤ C ∧ |D z.1 z.2| ≤ C) ∧
    deterministic_kernel_l2 K H P a b ∧
    deterministic_kernel_l2 D H P a b ∧
    ∃ (F G : Set.Iic T → elementaryIntegralDomain ℱ T P)
      (g : elementaryIntegralDomain ℱ T P)
      (X J R : Set.Iic T → Ω → ℝ),
      (∀ t ∈ Set.Icc a b,
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t).1 z = deterministicKernelInput K H a t z.1 z.2) ∧
        (∀ᵐ z ∂timeProbabilityMeasure T P,
          (G t).1 z = deterministicKernelInput D H a t z.1 z.2)) ∧
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        g.1 z = deterministicKernelInput (fun _ s => K s s) H a b z.1 z.2) ∧
      IsContinuousBrownianIntegral hB i g J ∧
      (∀ t ∈ Set.Icc a b,
        X t =ᵐ[P] (brownianIntegralL2 hB i t (F t) : Ω → ℝ) ∧
        R t =ᵐ[P] (brownianIntegralL2 hB i t (G t) : Ω → ℝ)) ∧
      MemLp (fun z : Set.Iic T × Ω => R z.1 z.2) 2
        (((occupationTimeMeasure T).restrict (Set.Ioc a b)).prod P) ∧
      ∀ᵐ ω ∂P,
        ContinuousOn (fun t => X t ω) (Set.Icc a b) ∧
        Integrable (fun v => R v ω)
          ((occupationTimeMeasure T).restrict (Set.Ioc a b)) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc s b,
          Integrable (fun v => R v ω)
            ((occupationTimeMeasure T).restrict (Set.Ioc s t)) ∧
          X t ω - X s ω = J t ω - J s ω +
            ∫ v in Set.Ioc s t, R v ω ∂occupationTimeMeasure T :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.StochasticIntegral.deterministic_kernel_stochastic_leibniz_provider hB i a b hab K D hK H hH hL2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.StochasticIntegral

end
-- FROZEN_ANCHOR_SUFFIX_END
