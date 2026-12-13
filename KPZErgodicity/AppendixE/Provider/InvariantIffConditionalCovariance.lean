module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.CocycleHasConditionalCovariance
public import KPZErgodicity.AppendixE.ConditionalLaws
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Skew invariance and covariance of conditional laws (`app:RDS`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `app:RDS`: skew invariance is equivalent to fixed-time covariance of the conditional law. -/
theorem invariant_iff_conditional_covariance_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (ρ : Measure (Ω × X))
    (hρ : IsProbabilityMeasure ρ) (hbase : ρ.map Prod.fst = 𝔓)
    (μ : Ω → ProbabilityMeasure X) (hμ : is_conditional_law (𝔓 := 𝔓) ρ μ) :
    D.is_invariant ρ ↔ D.has_conditional_covariance μ := by
  let := hρ
  let κ := conditionalKernel μ hμ.1
  have hdis : ρ = 𝔓 ⊗ₘ κ := eq_compProd_of_is_conditional_law hμ
  -- Compute the conditional kernel of the skew image using the inverse shift.
  have hfixed (t : ℝ≥0) :
      ρ.map (D.skewProduct t) = ρ ↔
        ∀ᵐ ω ∂𝔓, D.pushforward t ω (μ ω) = μ (B.theta (t : ℝ) ω) := by
    have hphi : Measurable (fun z : Ω × X => D.phi t z.1 z.2) :=
      (D.phi_measurable t).comp
        ((measurable_fst.mono le_rfl (B.slab_le _ _)).prodMk measurable_snd)
    have hskew : Measurable (D.skewProduct t) :=
      ((B.measure_preserving (t : ℝ)).measurable.comp measurable_fst).prodMk hphi
    have hinv (ω : Ω) : B.theta (-(t : ℝ)) (B.theta (t : ℝ) ω) = ω := by
      rw [← B.theta_add, neg_add_cancel, B.theta_zero]
    have hfwd (ω : Ω) : B.theta (t : ℝ) (B.theta (-(t : ℝ)) ω) = ω := by
      rw [← B.theta_add, add_neg_cancel, B.theta_zero]
    let L : Kernel Ω X := ((Kernel.id ×ₖ κ).map
      (fun z : Ω × X => D.phi t z.1 z.2)).comap
        (B.theta (-(t : ℝ))) (B.measure_preserving _).measurable
    have hL (ω : Ω) : L ω =
        (D.pushforward t (B.theta (-(t : ℝ)) ω)
          (μ (B.theta (-(t : ℝ)) ω)) : Measure X) := by
      ext s hs
      rw [Kernel.comap_apply, Kernel.map_apply' _ hphi _ hs,
        Kernel.id_prod_apply' _ _ (hphi hs)]
      exact (Measure.map_apply
        (hphi.comp measurable_prodMk_left) hs).symm
    have htransport : ρ.map (D.skewProduct t) = 𝔓 ⊗ₘ L := by
      ext s hs
      rw [Measure.map_apply hskew hs, hdis,
        Measure.compProd_apply (hskew hs), Measure.compProd_apply hs]
      have hm := Kernel.measurable_kernel_prodMk_left (κ := L) hs
      rw [← (B.measure_preserving (t : ℝ)).lintegral_comp hm]
      apply lintegral_congr
      intro ω
      rw [hL, hinv]
      change (μ ω : Measure X) _ =
        ((μ ω : Measure X).map (D.phi t ω)) _
      rw [Measure.map_apply (show Measurable (D.phi t ω) from
        hphi.comp measurable_prodMk_left) (measurable_prodMk_left hs)]
      rfl
    -- Uniqueness of disintegration identifies whole conditional measures on one event.
    rw [htransport, hdis, Kernel.compProd_eq_iff]
    constructor
    · intro h
      have hshift := (B.measure_preserving (t : ℝ)).quasiMeasurePreserving.ae_eq_comp h
      filter_upwards [hshift] with ω hω
      apply ProbabilityMeasure.toMeasure_injective
      change L (B.theta (t : ℝ) ω) = κ (B.theta (t : ℝ) ω) at hω
      rw [hL, hinv] at hω
      exact hω
    · intro h
      have hshift := (B.measure_preserving (-(t : ℝ))).quasiMeasurePreserving.ae_eq_comp h
      filter_upwards [hshift] with ω hω
      rw [hL]
      change D.pushforward t (B.theta (-(t : ℝ)) ω)
        (μ (B.theta (-(t : ℝ)) ω)) =
        μ (B.theta (t : ℝ) (B.theta (-(t : ℝ)) ω)) at hω
      rw [hfwd] at hω
      exact congrArg ProbabilityMeasure.toMeasure hω
  -- Apply the fixed-time computation separately for every positive time.
  constructor
  · intro h t ht
    exact (hfixed t).mp (h.2.2 t ht)
  · intro h
    exact ⟨hρ, hbase, fun t ht => (hfixed t).mpr (h t ht)⟩

end KPZErgodicity.AppendixE

end
