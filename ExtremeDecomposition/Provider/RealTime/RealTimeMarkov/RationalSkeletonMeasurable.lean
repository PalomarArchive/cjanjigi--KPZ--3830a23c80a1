module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalSkeleton

@[expose] public section

namespace ExtremeDecomposition

/-- Restricting a real-time path to rational times is measurable for the product
σ-algebras, as used in Dynkin §9.2 and §12.1. -/
theorem rationalSkeleton_measurable_provider {E : Type*} [MeasurableSpace E] :
    Measurable (rationalSkeleton (E := E)) := by
  -- Each rational observation is the corresponding real coordinate projection.
  have hcoord (q : ℚ) :
      Measurable (fun ω : ProcessPath (fun _ : ℝ => E) => rationalSkeleton ω q) :=
    measurable_pi_apply (q : ℝ)
  -- Measurability into the product follows from all coordinate observations.
  exact measurable_pi_iff.mpr hcoord

end ExtremeDecomposition

end
