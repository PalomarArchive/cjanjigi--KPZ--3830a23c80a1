module

public import KPZHorizon.HorizonReflection.FixedDrift
public import KPZHorizon.HorizonAux

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.Queues

namespace KPZHorizon

/-- H `itm:reflinv`: reflection invariance of the whole horizon family is
 equivalent to the reflected finite-dimensional laws at all ordered drifts. -/
theorem horizon_reflection_invariance_iff_ordered_finite_laws
    (β : PositiveTemperature) (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    IdentDistrib horizonReflectedFamily (fun F : HorizonPath => F.1) μ μ ↔
      ∀ (n : ℕ) (lam : OrderedDrifts n),
        IdentDistrib
          (fun F : HorizonPath => fun i =>
            (F.1 (-lam.1 i)).comp ⟨fun x : ℝ => -x, continuous_neg⟩)
          (fun F : HorizonPath => fun i => F.1 (lam.1 i)) μ μ := by
  let : IsProbabilityMeasure μ := hμ.1
  -- Simultaneous equality replaces the whole reflected tuple on one event.
  have htuple (n : ℕ) (lam : OrderedDrifts n) :
      IdentDistrib (fun F : HorizonPath => fun i => horizonReflectedFamily F (lam.1 i))
        (fun F : HorizonPath => fun i =>
          (F.1 (-lam.1 i)).comp ⟨fun x : ℝ => -x, continuous_neg⟩) μ μ := by
    apply IdentDistrib.of_ae_eq
    · exact (Measurable.of_eval fun i =>
        (measurable_pi_apply (lam.1 i)).comp measurable_horizon_reflected_family).aemeasurable
    · filter_upwards [horizon_reflected_family_ae_eq_finite β μ hμ lam.1] with F hF
      exact funext hF
  constructor
  · intro h n lam
    -- Project the family law to the ordered tuple, then replace the reflected tuple.
    have hp := h.comp (Measurable.of_eval fun i => measurable_pi_apply (lam.1 i))
    exact (htuple n lam).symm.trans hp
  · intro h
    -- Ordered finite tuple laws determine the entire coordinate-measurable family.
    apply identDistrib_of_ordered_tuples μ μ _ _ measurable_horizon_reflected_family
      measurable_horizon_profiles
    intro n lam
    exact (htuple n lam).trans (h n lam)

end KPZHorizon
