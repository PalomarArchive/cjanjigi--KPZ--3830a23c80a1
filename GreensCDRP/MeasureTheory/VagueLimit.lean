module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib

/-!
# Vague limits from compact test integrals

The Riesz representation theorem realizes limits of compactly supported test integrals as a locally
finite measure, for the initial-measure limit in `prop:IC:musat`.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped CompactlySupported

private theorem exists_measure_of_tendsto_compact_integrals {μ : ℕ → Measure ℝ}
    (hμ : ∀ n, IsFiniteMeasureOnCompacts (μ n))
    (L : C_c(ℝ, ℝ) → ℝ)
    (hL : ∀ f : C_c(ℝ, ℝ), Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (L f))) :
    ∃ ν : Measure ℝ, IsFiniteMeasureOnCompacts ν ∧ ∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂ν = L f := by
  let g : ℕ → C_c(ℝ, ℝ) →ₗ[ℝ] ℝ := fun n =>
    (@CompactlySupportedContinuousMap.integralPositiveLinearMap ℝ _ _ _ (μ n) (hμ n)).toLinearMap
  have h : Tendsto (fun n f => g n f) atTop (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun f => ?_
    simpa [g] using hL f
  -- The pointwise limit is linear and positive.
  let Λ₀ : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ := linearMapOfTendsto L g h
  have hpos : ∀ f : C_c(ℝ, ℝ), 0 ≤ f → 0 ≤ Λ₀ f := by
    intro f hf
    rw [linearMapOfTendsto_apply]
    refine ge_of_tendsto' (hL f) fun n => integral_nonneg fun x => ?_
    simpa using CompactlySupportedContinuousMap.le_def.1 hf x
  -- Represent the positive functional by a locally finite measure.
  refine ⟨RealRMK.rieszMeasure (PositiveLinearMap.mk₀ Λ₀ hpos), inferInstance, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact congrFun (linearMapOfTendsto_apply L g h) f

/-- Cauchy compact-test integrals determine a locally finite vague limit, as used in
`prop:IC:musat`. -/
theorem exists_vague_limit_of_cauchySeq {μ : ℕ → Measure ℝ}
    (hμ : ∀ n, IsFiniteMeasureOnCompacts (μ n))
    (hcauchy : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      CauchySeq fun n => ∫ x, ψ x ∂μ n) :
    ∃ ν : Measure ℝ, IsFiniteMeasureOnCompacts ν ∧
      ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun n => ∫ x, ψ x ∂μ n) atTop (𝓝 (∫ x, ψ x ∂ν)) := by
  choose L hL using fun f : C_c(ℝ, ℝ) =>
    cauchySeq_tendsto_of_complete (hcauchy f f.continuous f.hasCompactSupport)
  obtain ⟨ν, hν, hνL⟩ := exists_measure_of_tendsto_compact_integrals hμ L hL
  refine ⟨ν, hν, fun ψ hψc hψs => ?_⟩
  have h := hL ⟨⟨ψ, hψc⟩, hψs⟩
  rw [← hνL ⟨⟨ψ, hψc⟩, hψs⟩] at h
  exact h

end GreensCDRP

end
