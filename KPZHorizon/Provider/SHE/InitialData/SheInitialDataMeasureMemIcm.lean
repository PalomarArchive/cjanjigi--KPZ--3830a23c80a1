module

public import GreensCDRP.SHE.SolutionFromData

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZHorizon

/-- H ZZf, Green prop:IC and KH-E29: reuse the companion initial-data theorem. -/
theorem she_initial_data_measure_mem_icm_provider (f : ℝ → ℝ) (hf : GreensCDRP.she_initial_data f) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x)) ∈ GreensCDRP.icm :=
by
  exact GreensCDRP.she_initial_data_withDensity_mem_icm f hf

end KPZHorizon

end
