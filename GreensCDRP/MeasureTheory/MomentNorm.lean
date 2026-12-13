module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Moment and seminorm conversions

Routine conversions used in the CDRP increment estimates `lem:xymoment`, `lem:thmoment`,
and `lem:betamoment`. All identities are in `ℝ≥0∞`, including infinite seminorms.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The positive absolute moment is the corresponding power of the `Lᵖ` seminorm
for almost everywhere strongly measurable functions (`lem:xymoment`, `lem:thmoment`). -/
theorem lintegral_ofReal_abs_rpow_eq_eLpNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal |f ω| ^ p ∂P = eLpNorm f (ENNReal.ofReal p) P ^ p := by
  -- Expand the seminorm and cancel the two positive exponents.
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [Real.enorm_eq_ofReal_abs]

/-- Convergence to zero of an extended nonnegative sequence is equivalent to convergence
of its square roots, as used in the mild-integrand approximations for `lem:thmoment`. -/
theorem tendsto_rpow_half_zero_iff {f : ℕ → ℝ≥0∞} :
    Tendsto (fun n => f n ^ (1 / 2 : ℝ)) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  constructor
  · intro h
    -- Squaring recovers the sequence, also at infinite values.
    have h2 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_mul]
    norm_num
  · intro h
    -- Taking square roots is continuous at zero.
    have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    exact h2

end GreensCDRP

end
