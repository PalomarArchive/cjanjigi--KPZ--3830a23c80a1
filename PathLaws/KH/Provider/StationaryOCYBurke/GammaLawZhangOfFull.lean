module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.ReciprocalIntegral
public import PathLaws.KH.Provider.StationaryOCYBurke.BurkeFull

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.gamma_law_zhang_of_full`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/GammaLawZhangOfFull.lean`. Source: G_(c,1)^beta is the reciprocal of the unit-gap exponential functional in the original Z coordinates, with the printed Gamma shape and rate; Z, `eq:Z`, `eq:vertical`, `eq:gamma-law`. All integral guards are conclusions. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- G_(c,1)^beta is the reciprocal of the unit-gap exponential functional in the original Z coordinates, with the printed Gamma shape and rate; Z, `eq:Z`, `eq:vertical`, `eq:gamma-law`. All integral guards are conclusions. -/
theorem gamma_law_zhang_of_full_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ) :
    HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      (∀ᵐ M ∂P,
        IntegrableOn (fun γ => Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
          StationaryOneLevel.originalPath M 1 c - γ))) (Ioi 0) ∧
        0 < (∫ γ in Ioi 0, Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
          StationaryOneLevel.originalPath M 1 c - γ))) ∧
        StationaryOneLevel.G M 0 c = (∫ γ in Ioi 0,
          Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
            StationaryOneLevel.originalPath M 1 c - γ)))⁻¹) := by
  exact gamma_law_zhang_of_full_of_deps burke_full_provider P hB hind c

end PathLaws.StationaryOCY

end
