module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Finite-dimensional laws under almost sure limits, used in [BI-7.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZInvariance

/-- Almost sure limits of equally distributed finite real vectors have the
same law. This is the bounded-test limit step in [BI-7.2]. -/
theorem identDistrib_of_ae_tendsto_fin
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X Y : ℕ → Ω → Fin n → ℝ) (Xlim Ylim : Ω → Fin n → ℝ)
    (hX : ∀ k, Measurable (X k)) (hY : ∀ k, Measurable (Y k))
    (hXlim : Measurable Xlim) (hYlim : Measurable Ylim)
    (hXY : ∀ k, IdentDistrib (X k) (Y k) P P)
    (hx : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Xlim ω)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop (𝓝 (Ylim ω))) :
    IdentDistrib Xlim Ylim P P := by
  -- Almost sure convergence gives weak convergence of both sequences of laws.
  have hxlaw := tendstoInDistribution_of_ae_tendsto
    (fun k => (hX k).aemeasurable) hXlim.aemeasurable hx
  have hylaw := tendstoInDistribution_of_ae_tendsto
    (fun k => (hY k).aemeasurable) hYlim.aemeasurable hy
  have hxy : TendstoInDistribution X atTop Ylim (fun _ => P) P := by
    refine ⟨fun k => (hX k).aemeasurable, hYlim.aemeasurable, ?_⟩
    exact hylaw.tendsto.congr (fun k => Subtype.ext (hXY k).map_eq.symm)
  -- Uniqueness of the weak limit identifies the two limiting laws.
  exact ⟨hXlim.aemeasurable, hYlim.aemeasurable,
    tendstoInDistribution_unique X hxlaw hxy⟩

end KPZInvariance
