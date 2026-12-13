module

public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBase

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `φ(t,ω,x)` of `phi-def` and `app:RDS`: a continuous, measurable white-noise-type
cocycle on `X`. Time is nonnegative. Joint continuity in time and state holds on
one common full-probability event. Each fixed-time evolution is measurable on its
noise slab, and the cocycle identity has one event for all states at each fixed pair of times. -/
structure Cocycle
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω}
    (B : WhiteNoiseBase 𝔓) where
  phi : ℝ≥0 → Ω → X → X
  phi_measurable : ∀ t : ℝ≥0,
    Measurable[(B.slab 0 (t : ℝ)).prod inferInstance]
      (fun z : Ω × X => phi t z.1 z.2)
  /-- Joint time-state continuity on one common full-probability event (`phi-def`). -/
  phi_continuous : ∀ᵐ ω ∂𝔓, Continuous (fun z : ℝ≥0 × X => phi z.1 ω z.2)
  phi_zero : ∀ ω x, phi 0 ω x = x
  cocycle : ∀ s t : ℝ≥0, ∀ᵐ ω ∂𝔓, ∀ x,
    phi (s + t) ω x = phi t (B.theta (s : ℝ) ω) (phi s ω x)

end KPZErgodicity.AppendixE

end
