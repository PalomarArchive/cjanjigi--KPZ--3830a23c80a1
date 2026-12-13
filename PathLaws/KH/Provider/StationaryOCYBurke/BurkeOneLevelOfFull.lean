module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.OneLevelConsequences
public import PathLaws.KH.Provider.StationaryOCYBurke.BurkeFull

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.burke_one_level_of_full`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/BurkeOneLevelOfFull.lean`. Source: Direct n = 1 consequence of `burke_full`, expressed with the imported approved objects: exactly the conclusion of the approved `burke_one_level`; Z, `cor:Burke`. Specialize phi to any approved mollifier's toFun. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- Direct n = 1 consequence of `burke_full`, expressed with the imported approved objects: exactly the conclusion of the approved `burke_one_level`; Z, `cor:Burke`. Specialize phi to any approved mollifier's toFun. -/
theorem burke_one_level_of_full_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ) :
    IsBrownianReal (fun s M => StationaryOneLevel.topProcess M c s) P ∧
      IsBrownianReal (fun s M => StationaryOneLevel.bottomProcess M c s) P ∧
      HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      IndepFun (fun M => StationaryOneLevel.topProcess M c) (fun M => StationaryOneLevel.bottomProcess M c) P ∧
      IndepFun (fun M => (StationaryOneLevel.topProcess M c, StationaryOneLevel.bottomProcess M c))
        (fun M => StationaryOneLevel.G M 0 c) P ∧
      (∀ᵐ M ∂P, Continuous (StationaryOneLevel.topProcess M c) ∧
        Continuous (StationaryOneLevel.bottomProcess M c)) := by
  exact burke_one_level_of_full_of_deps burke_full_provider P hB hind c

end PathLaws.StationaryOCY

end
