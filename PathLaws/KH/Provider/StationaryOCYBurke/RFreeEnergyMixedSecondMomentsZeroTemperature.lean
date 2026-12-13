module

public import PathLaws.Polymer.StationaryOCY.ZeroTemperature.MixedMoments
public import PathLaws.KH.Provider.StationaryOCYBurke.RFreeEnergyZeroTemperature

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.R.free_energy_mixed_second_moments_zero_temperature`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/RFreeEnergyMixedSecondMomentsZeroTemperature.lean`. Source: Separate R input to be proved: mixed second moments of F_u^(alpha,beta), F_v^(alpha,beta) converge to those of L_u^alpha, L_v^alpha; R, the last assertion of `FE_blpp`. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.R

/-- Separate R input to be proved: mixed second moments of F_u^(alpha,beta), F_v^(alpha,beta) converge to those of L_u^alpha, L_v^alpha; R, the last assertion of `FE_blpp`. -/
theorem free_energy_mixed_second_moments_zero_temperature_provider (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P) (u v : ℝ) :
    (∀ β : PositiveReal, Integrable (fun M => F M β u * F M β v) P) ∧
      Integrable (fun M => L M u * L M v) P ∧
      Filter.Tendsto (fun β : PositiveReal => ∫ M, F M β u * F M β v ∂P)
        zeroTemperatureLimit (𝓝 (∫ M, L M u * L M v ∂P)) := by
  exact free_energy_mixed_second_moments_zero_temperature_of_deps
    BF.temperature_uniform_bound BF.zero_temperature_measurability
    free_energy_zero_temperature_provider n α P hB hind u v

end PathLaws.StationaryOCY.R

end
