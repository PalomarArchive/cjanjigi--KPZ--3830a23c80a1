module

public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift

@[expose] public section

namespace ExtremeDecomposition

/-- The integer path shift is measurable for the product field (Dynkin §12.1). -/
theorem integerShift_measurable_provider {E : Type*} [MeasurableSpace E] (k : ℤ) :
    Measurable (integerShift k : (ℤ → E) → (ℤ → E)) := by
  -- Each shifted coordinate is evaluation at the translated time.
  have hcoord (s : ℤ) : Measurable (fun ω : ℤ → E => integerShift k ω s) :=
    measurable_pi_apply (s + k)
  -- Coordinate measurability gives measurability into the product field.
  exact Measurable.of_eval hcoord

end ExtremeDecomposition

end
