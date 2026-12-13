module

public import KPZErgodicity.Main.Data.StaticSufficiency

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- Static sufficiency in `specialW`: positive Borel data with locally upper
bounded logarithm and the applicable growth test `G1`, `G2`, or `G3` belong to
the initial data class of `def:initF`. -/
theorem stationary_datum_mem_initial_data_class_of_locally_bounded_above_log_provider
    (lam : ℝ) (g : ℝ → AppendixC.PositiveReal) (hg : Measurable g)
    (hlog : locally_bounded_above_log g)
    (hG1 : 0 < lam → AppendixC.g1 g lam)
    (hG2 : lam < 0 → AppendixC.g2 g lam)
    (hG3 : lam = 0 → AppendixC.g3 g) :
    AppendixC.stationaryDatum g ∈ AppendixC.initialDataClass lam := by
  exact stationary_datum_mem_initial_data_class_of_locally_bounded_above_log_impl
    lam g hg hlog hG1 hG2 hG3

end KPZErgodicity

end
