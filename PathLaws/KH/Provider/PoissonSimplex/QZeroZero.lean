module

public import PathLaws.Poisson.SquaredProduct

@[expose] public section

namespace PathLaws.Poisson

/-- H `poi`: the zero count at zero duration has mass one. -/
theorem q_zero_zero_provider : q 0 0 = 1 := q_zero_zero_impl

end PathLaws.Poisson

end
