module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.TwoOutputLaw
public import PathLaws.KH.Provider.StationaryOCYBurke.BurkeOneLevelOfFull

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.two_output_law_zhang_of_full`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/TwoOutputLawZhangOfFull.lean`. Source: The unit-gap two-output queue law in Z's free-energy notation: D(t)=F_(-t)-F_0+t and R(t)=-B_0(-t)+B_1(-t)-F_(-t)+F_0. Z, `cor:Burke`, adapted to the product-law clause of H, `thm:ocy`. The full two-sided pair law follows by Gaussian sum/difference deconvolution, not merely by declaring the one-sided horizontal pair to be the queue pair. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- The unit-gap two-output queue law in Z's free-energy notation: D(t)=F_(-t)-F_0+t and R(t)=-B_0(-t)+B_1(-t)-F_(-t)+F_0. Z, `cor:Burke`, adapted to the product-law clause of H, `thm:ocy`. The full two-sided pair law follows by Gaussian sum/difference deconvolution, not merely by declaring the one-sided horizontal pair to be the queue pair. -/
theorem two_output_law_zhang_of_full_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) :
    ∃ R D : StationaryOneLevel.Model β φ → C(ℝ, ℝ),
      (∀ᵐ M ∂P, ∀ t : ℝ,
        D M t = StationaryOneLevel.F M 0 (-t) 0 - StationaryOneLevel.F M 0 0 0 + t ∧
        R M t = -StationaryOneLevel.originalPath M 0 (-t) + StationaryOneLevel.originalPath M 1 (-t) -
          StationaryOneLevel.F M 0 (-t) 0 + StationaryOneLevel.F M 0 0 0) ∧
      IsTwoSidedBrownianReal R P ∧ is_two_sided_brownian_with_drift D P 1 1 ∧
      IndepFun R D P := by
  exact two_output_law_zhang_of_full_of_deps burke_one_level_of_full_provider P hB hind

end PathLaws.StationaryOCY

end
