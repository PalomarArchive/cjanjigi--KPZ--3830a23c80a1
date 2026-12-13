module

public import KPZErgodicity.Frozen.AppendixC.Extension.ThetaS
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS
import KPZErgodicity.AppendixC.Provider.Extension.Restart
import KPZErgodicity.AppendixC.Provider.Extension.PhysicalSolutionRegularAe
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance

/-! Identity-time evolution and joint shifted restart in `b403-old`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `Sst`: evolution at its initial time is the normalized initial state. -/
theorem sols_initial (M : SHEModel Ω) (S : ℝ) (ω : Sample M) (f : State) :
    sols M S ⟨S, le_rfl⟩ ω f = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  simp only [sols, normalize, solutionProfile, physicalSolution, dite_eq_right (lt_irrefl S)]
  rw [ENNReal.toReal_ofReal (f.1.2.2.1 x).le,
    ENNReal.toReal_ofReal (f.1.2.2.1 0).le, f.2, div_one]

/-- `b403-old`: for a fixed positive shift, the translated cocycle restarts
from the evolved state on a common regularity event for all initial states. -/
theorem shifted_restart_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (S τ : ℝ) (hτ : 0 < τ) :
    ∀ᵐ ω ∂M.probability, ∃ h : IsRegularSample M ω,
      ∃ h' : IsRegularSample M (M.noiseShift τ ω), ∀ f : State,
      (thetaS S τ hτ.le (jointS M S (⟨ω, h⟩, f))).2 =
        bS M S ⟨M.noiseShift τ ω, h'⟩
          (sols M S ⟨S + τ, le_add_of_nonneg_right hτ.le⟩ ⟨ω, h⟩ f) := by
  -- Pull regularity back by this fixed measure-preserving shift.
  have hreg := (M.shiftPreserving τ).quasiMeasurePreserving.ae (physical_solution_regular_ae_provider M)
  filter_upwards [restart_provider M S (S + τ) (lt_add_of_pos_right S hτ),
    physical_solution_shift_covariance M τ, hreg] with ω hrestart hcov hreg
  obtain ⟨h, hrestart⟩ := hrestart
  refine ⟨h, hreg, ?_⟩
  -- Covariance identifies each solution integral, including the identity time.
  have hsol (g : Profile) (t : Set.Ici S) (x : ℝ) := hcov S t g x
  intro f
  -- Restart first, then reindex the two endpoint evaluations by covariance.
  have hr := hrestart f
  ext q
  have he := congrArg (fun b : C(RS (S + τ), ℝ) =>
    b ⟨(q.1.1 + τ, q.1.2.1, q.1.2.2.1 + τ, q.1.2.2.2),
      (add_le_add_iff_right τ).mpr q.2.1, (add_le_add_iff_right τ).mpr q.2.2⟩) hr
  change _ = Real.log (physicalSolution M S ⟨q.1.2.2.1, q.2.2⟩
    (M.noiseShift τ ω) _ q.1.2.2.2).toReal -
    Real.log (physicalSolution M S ⟨q.1.1, q.2.1⟩
      (M.noiseShift τ ω) _ q.1.2.1).toReal
  rw [hsol, hsol]
  exact he

/-- `b403-old` and `eq:cov.shift`: the entire joint path restarts after a
fixed nonnegative shift, on both regular sample domains. -/
theorem joint_shift_restart_ae (M : SHEModel Ω) (S τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω)
      (h' : IsRegularSample M (M.noiseShift τ ω)) (f : State),
      thetaS S τ hτ (jointS M S (⟨ω, h⟩, f)) =
        jointS M S (⟨M.noiseShift τ ω, h'⟩,
          sols M S ⟨S + τ, le_add_of_nonneg_right hτ⟩ ⟨ω, h⟩ f) := by
  by_cases hpos : 0 < τ
  · filter_upwards [shifted_restart_provider M S τ hpos,
      green_shift_covariance_provider M τ] with ω hr hc
    obtain ⟨h0, h1, hr⟩ := hr
    intro h h' f
    apply Prod.ext
    · ext q
      exact (hc q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2).symm
    · exact hr f
  · have hz : τ = 0 := le_antisymm (le_of_not_gt hpos) hτ
    subst τ
    filter_upwards [] with ω
    intro h h' f
    have hs : (⟨M.noiseShift 0 ω, h'⟩ : Sample M) = ⟨ω, h⟩ :=
      Subtype.ext (M.shift_zero ω)
    rw [hs]
    simp only [add_zero, sols_initial]
    apply Prod.ext <;> ext q <;> simp only [thetaS, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, add_zero]

/-- `b403-old`, `b419`: covariance and shifted restart identify the whole
translated pair on a common event for all initial states. -/
theorem jointS_shifted_restart (M : SHEModel Ω) (S τ : ℝ) (hτ : 0 < τ) :
    ∀ᵐ ω ∂M.probability, ∀ (h : IsRegularSample M ω)
      (h' : IsRegularSample M (M.noiseShift τ ω)) (f : State),
      thetaS S τ hτ.le (jointS M S (⟨ω, h⟩, f)) =
        jointS M S (⟨M.noiseShift τ ω, h'⟩,
          sols M S ⟨S + τ, le_add_of_nonneg_right hτ.le⟩ ⟨ω, h⟩ f) :=
  joint_shift_restart_ae M S τ hτ.le

end KPZErgodicity.AppendixCExtension

end
