module

public import KPZErgodicity.Frozen.AppendixC.Extension.PhysicalSolution
import GreensCDRP.Symmetry.Provider.RnShift

/-! Green and physical-solution covariance for each fixed time shift in `eq:cov.shift`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `eq:cov.shift`: for each fixed temporal shift, Green covariance holds
on one event common to all strictly ordered endpoints. -/
theorem green_shift_covariance_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (u : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (s x t y : ℝ) (h : s < t),
      GreensCDRP.greenFunction (M.green (M.noiseShift u ω)) 1 s x t y h =
        GreensCDRP.greenFunction (M.green ω) 1 (s + u) x (t + u) y (by linarith) := by
  let : IsProbabilityMeasure M.probability := M.isProbability
  -- The inverse translation parameter agrees with the model's noise action.
  have hshift := GreensCDRP.Provider.greenFunction_and_normalizedGreen_shift_covariance Ω M.probability
    M.noise M.whiteNoise M.green M.rnField (-u) 0 (M.noiseShift u)
    (M.shiftPreserving u) (M.noise_covariance u)
  filter_upwards [hshift] with ω hω
  intro s x t y h
  -- Reindex the common-event identity by the endpoints translated forward by u.
  have hends : s + u < t + u := (add_lt_add_iff_right u).mpr h
  simpa only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen,
    add_neg_cancel_right, add_zero] using hω.2 (s + u) x (t + u) y 1 hends

/-- `eq:cov.shift`: for each fixed shift, physical solutions with the same
profile agree after translating both times, on one event for all endpoints. -/
theorem physical_solution_shift_covariance {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (u : ℝ) :
    ∀ᵐ ω ∂M.probability, ∀ (S : ℝ) (t : Set.Ici S) (g : Profile) (x : ℝ),
      physicalSolution M S t (M.noiseShift u ω) g x =
        physicalSolution M (S + u)
          ⟨t.1 + u, (add_le_add_iff_right u).mpr t.2⟩ ω g x := by
  filter_upwards [green_shift_covariance_provider M u] with ω hcov
  intro S t g x
  -- For positive duration, apply Green covariance inside superposition.
  by_cases ht : S < t.1
  · have ht' : S + u < t.1 + u := (add_lt_add_iff_right u).mpr ht
    simp only [physicalSolution, dite_eq_left ht, dite_eq_left ht', GreensCDRP.superposition]
    apply lintegral_congr
    intro y
    congr 1
    exact hcov S y t.1 x ht
  · -- Translation also preserves the identity-time branch.
    have ht' : ¬ S + u < t.1 + u := fun hlt => ht ((add_lt_add_iff_right u).mp hlt)
    simp only [physicalSolution, dite_eq_right ht, dite_eq_right ht']

end KPZErgodicity.AppendixCExtension

end
