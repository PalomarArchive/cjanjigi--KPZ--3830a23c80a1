module

public import Mathlib.MeasureTheory.Function.L2Space

/-! # Restriction operators on L²; [BI-6.1]. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

namespace GaussianAnalysis

/-- Indicator restriction as a contraction of L²; [BI-6.1]. -/
noncomputable def lpRestriction {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (A : Set T) (hA : MeasurableSet A) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let R (f : Lp ℝ 2 μ) := ((Lp.memLp f).indicator hA).toLp (A.indicator (fun t => f t))
  have hR (f : Lp ℝ 2 μ) : (R f : T → ℝ) =ᵐ[μ] A.indicator (fun t => f t) :=
    MemLp.coeFn_toLp _
  -- Indicator multiplication is linear on the representatives.
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := R
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hR (f + g), hR f, hR g, Lp.coeFn_add (R f) (R g),
          Lp.coeFn_add f g] with t hfg hf hg hadd ht
        rw [hadd]
        simp only [Pi.add_apply]
        rw [hfg, hf, hg]
        by_cases h : t ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, ht]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h, add_zero]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hR (c • f), hR f, Lp.coeFn_smul c (R f), Lp.coeFn_smul c f]
          with t hcf hf hsmul ht
        change (R (c • f) : T → ℝ) t = (c • R f : Lp ℝ 2 μ) t
        rw [hsmul]
        simp only [Pi.smul_apply]
        rw [hcf, hf]
        by_cases h : t ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ht]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero] }
  -- Restriction decreases the integral of the squared absolute value.
  refine L.mkContinuous 1 fun f => ?_
  change ‖R f‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_indicator_le _ hA)

/-- Restriction has the indicator representative; [BI-6.1]. -/
theorem lpRestriction_coe {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (A : Set T) (hA : MeasurableSet A) (f : Lp ℝ 2 μ) :
    (lpRestriction μ A hA f : T → ℝ) =ᵐ[μ] A.indicator (fun t => f t) := by
  exact ((Lp.memLp f).indicator hA).coeFn_toLp

/-- Restriction contracts the L² norm; [BI-6.1]. -/
theorem norm_lpRestriction_le {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (A : Set T) (hA : MeasurableSet A) (f : Lp ℝ 2 μ) :
    ‖lpRestriction μ A hA f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (lpRestriction_coe μ A hA f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_indicator_le _ hA)

/-- Restriction fixes a vector supported on the same set; [BI-6.1]. -/
theorem lpRestriction_eq_self {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (A : Set T) (hA : MeasurableSet A) (f : Lp ℝ 2 μ)
    (hf : ∀ᵐ t ∂μ, t ∉ A → f t = 0) : lpRestriction μ A hA f = f := by
  apply Lp.ext
  filter_upwards [lpRestriction_coe μ A hA f, hf] with t ht hft
  rw [ht]
  by_cases h : t ∈ A
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h, hft h]

end GaussianAnalysis

end
