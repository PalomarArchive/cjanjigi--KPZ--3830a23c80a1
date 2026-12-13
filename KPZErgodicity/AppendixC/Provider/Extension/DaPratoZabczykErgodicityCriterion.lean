module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftInvariant
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftErgodic
public import KPZErgodicity.AppendixC.FieldCarriers
public import ErgodicTheory.CorrelationCriterion

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `dz-erg100`: the Da Prato–Zabczyk correlation criterion for the joint KPZ field,
with invariant events understood almost surely for each real time shift. -/
theorem da_prato_zabczyk_ergodicity_criterion_provider
    (Q : Measure Gamma) [IsProbabilityMeasure Q] (hQ : is_shift_invariant Q) :
    is_shift_ergodic Q ↔ ∀ A B : Set Gamma, MeasurableSet A → MeasurableSet B →
      (∀ R : ℝ, 0 < R → IntegrableOn
        (fun t : ℝ => (Q (A ∩ theta t ⁻¹' B)).toReal) (Set.Icc 0 R)) ∧
      Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 R, (Q (A ∩ theta t ⁻¹' B)).toReal) atTop
        (𝓝 ((Q A).toReal * (Q B).toReal)) := by
  -- The named carrier facts give the continuous real group action.
  let : PolishSpace Gamma := polishSpace_gamma
  have hc := continuous_theta
  have hzero := theta_zero
  have hadd := theta_add
  -- Shift invariance and continuity give measure preservation at every real time.
  have hpres (t : ℝ) : MeasurePreserving (theta t) Q Q :=
    ⟨(hc.comp (continuous_const.prodMk continuous_id)).measurable, hQ t⟩
  -- Specialize the general continuous-flow correlation criterion.
  exact ErgodicTheory.continuous_flow_ergodicity_criterion Q theta hc hzero hadd hpres

end KPZErgodicity.AppendixCExtension
