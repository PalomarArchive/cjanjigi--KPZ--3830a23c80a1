module

public import KPZErgodicity.AppendixE.NoiseMixing
public import KPZErgodicity.AppendixE.Provider.WhiteNoiseBaseHasSampledVisitsOnOfIsMixingOn
public import KPZErgodicity.AppendixE.Provider.SynchronizationImpliesUniquenessOn

/-! The noise-measurable uniqueness consequence of pullback synchronization (`syn=>uniq`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- For the noise field, mixing supplies sampled visits and synchronization
identifies every noise-measurable invariant graph (`syn=>uniq`, `sync-aux`). -/
theorem synchronization_implies_noise_measurable_uniqueness_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)

    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T)
    (C₀ : Set X) (Ω₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hΩ₀ : MeasurableSet Ω₀)
    (hPC₀ : (P : Measure X) C₀ = 1) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f) :
    is_markovian_graph B f ∧
      𝔓.map f = (P : Measure X) ∧
      ∀ g : Ω → X, D.is_invariant_graph g → Measurable[B.noiseField] g →
        𝔓.map g = (P : Measure X) → g =ᵐ[𝔓] f :=
by
  -- Slab independence and exhaustion give mixing on the full noise field.
  let 𝒢 : Set.Iic mΩ := ⟨B.noiseField, B.slab_le ⊥ ⊤⟩
  have hmix : B.is_mixing_on 𝒢 := B.noiseField_is_mixing_on
  -- Mixing supplies the sampled visits needed by the general theorem.
  have hvisits : B.has_sampled_visits_on 𝒢 T :=
    B.has_sampled_visits_on_of_is_mixing_on_provider 𝒢 hmix T hTc hTu
  -- Apply synchronization uniqueness with this noise subfield.
  exact synchronization_implies_uniqueness_on_provider D 𝒢 le_rfl P hP f hf
    T hTc hTu hvisits C₀ Ω₀ hC₀ hΩ₀ hPC₀ h𝔓Ω₀ hsync

end KPZErgodicity.AppendixE

end
