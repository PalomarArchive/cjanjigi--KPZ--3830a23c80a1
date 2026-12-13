-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseHasSampledVisitsOn
public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import KPZErgodicity.Frozen.AppendixE.CocyclePullbackSynchronizesOn

import KPZErgodicity.AppendixE.Provider.SynchronizationImpliesUniquenessOn

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `syn=>uniq`, general form under the author's Q5 ruling: synchronization makes
the attractor Markovian with law `P` and identifies invariant competitors measurable
for `𝒢`. Its type records inclusion in the ambient field, and it contains the
noise field. Sampled visits supply the dense tail unions, and continuity makes
them open, so Baire applies on a compact part of the common basin. -/
theorem synchronization_implies_uniqueness_on
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
   
    (𝒢 : Set.Iic mΩ) (hnoise : B.noiseField ≤ 𝒢.1)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (f : Ω → X) (hf : D.is_invariant_graph f)
    (T : Set ℝ≥0) (hTc : T.Countable) (hTu : ¬ BddAbove T)
    (hvisits : B.has_sampled_visits_on 𝒢 T)
    (C₀ : Set X) (Ω₀ : Set Ω)
    (hC₀ : MeasurableSet C₀) (hΩ₀ : MeasurableSet Ω₀)
    (hPC₀ : (P : Measure X) C₀ = 1) (h𝔓Ω₀ : 𝔓 Ω₀ = 1)
    (hsync : D.pullback_synchronizes_on T C₀ Ω₀ f) :
    is_markovian_graph B f ∧
      𝔓.map f = (P : Measure X) ∧
      ∀ g : Ω → X, D.is_invariant_graph g → Measurable[𝒢.1] g →
        𝔓.map g = (P : Measure X) → g =ᵐ[𝔓] f :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixE.synchronization_implies_uniqueness_on_provider D 𝒢 hnoise P hP f hf T hTc hTu hvisits C₀ Ω₀ hC₀ hΩ₀ hPC₀ h𝔓Ω₀ hsync
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixE

end
-- FROZEN_ANCHOR_SUFFIX_END
