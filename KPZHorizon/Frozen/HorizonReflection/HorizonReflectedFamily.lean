module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

noncomputable def horizonReflectedFamily (F : HorizonPath) : ℝ → C(ℝ, ℝ) :=
  fun lam =>
    ⟨fun x => horizonLeftProfile F (-lam) (-x),
      (horizonLeftProfile F (-lam)).continuous.comp continuous_neg⟩

end KPZHorizon

end
