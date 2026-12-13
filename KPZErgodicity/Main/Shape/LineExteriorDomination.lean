module

public import GaussianAnalysis.Estimates.ProjectedTilt
public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.Main.GreenShape.GreenShapeLogError
public import KPZErgodicity.Frozen.Main.Green.GreenSlab
public import GreensCDRP.GaussianAdapters.HeatKernel

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

/-- The linear exterior envelope bounds the restricted Green integral and its
Gaussian-tilted majorant is integrable on the same set (KM-E13, `Zf-bnd1.2`). -/
theorem line_exterior_integral_le_gaussian_tilt
    (g : PositiveGreenFunction) (r t y K θ : ℝ) (hrt : r < t)
    (s : Set ℝ) (hs : MeasurableSet s)
    (f : ℝ → ℝ) (hf : Measurable f) (hpos : ∀ u, 0 < f u)
    (hLog : ∀ u ∈ s,
      greenShapeLogError g ⟨(r,u,t,y), hrt.le⟩ + Real.log (f u) ≤ K + θ*u) :
    let d : ℝ≥0 := ⟨t-r, (sub_pos.mpr hrt).le⟩
    IntegrableOn (fun u => AppendixC.green g.1 r u t y hrt * f u) s ∧
    (∫ u in s, AppendixC.green g.1 r u t y hrt * f u) ≤
      Real.exp (K - (t-r)/24) *
        (∫ u in s, gaussianPDFReal y d u * Real.exp (θ*u)) ∧
    IntegrableOn (fun u => gaussianPDFReal y d u * Real.exp (θ*u)) s := by
  dsimp
  let d : ℝ≥0 := ⟨t-r, (sub_pos.mpr hrt).le⟩
  -- The time difference is a strictly positive Gaussian variance.
  have hdpos : 0 < (d : ℝ) := by
    change 0 < t-r
    exact sub_pos.mpr hrt
  have hd : d ≠ 0 := by
    intro hz
    have hzero : (d : ℝ) = 0 := by
      simpa only [NNReal.coe_zero] using congrArg ((↑·) : ℝ≥0 → ℝ) hz
    exact (ne_of_gt hdpos) hzero
  have hgauss := GaussianAnalysis.integrable_gaussianPDFReal_mul_exp hd y θ
  -- Identify the heat kernel with the Gaussian density centered at y.
  have hheat (u : ℝ) :
      GreensCDRP.heat (t-r) (y-u) = gaussianPDFReal y d u := by
    calc
      GreensCDRP.heat (t-r) (y-u) = GreensCDRP.heat (t-r) (u-y) :=
        GreensCDRP.heat_sub_comm (t-r) u y
      _ = gaussianPDFReal 0 d (u-y) :=
        GreensCDRP.heat_eq_centered_gaussianPDFReal (sub_pos.mpr hrt) (u-y)
      _ = gaussianPDFReal y d u := by
        rw [ProbabilityTheory.gaussianPDFReal_sub u y, zero_add]
  have hmajor : IntegrableOn (fun u : ℝ =>
      Real.exp (K - (t-r)/24) * (gaussianPDFReal y d u * Real.exp (θ*u))) s :=
    (hgauss.const_mul _).integrableOn
  -- Continuity of the Green slab supplies measurability of the integrand.
  have hgreen_meas : Measurable (fun u : ℝ =>
      AppendixC.green g.1 r u t y hrt) := by
    have hp : Continuous (fun u : ℝ => (u,y)) := continuous_id.prodMk continuous_const
    have hc := (greenSlab g.1 r t hrt).continuous.comp
      hp
    exact hc.measurable
  have hmeas : Measurable (fun u : ℝ =>
      AppendixC.green g.1 r u t y hrt * f u) := hgreen_meas.mul hf
  have hbound (u : ℝ) (hu : u ∈ s) :
      AppendixC.green g.1 r u t y hrt * f u ≤
        Real.exp (K - (t-r)/24) * (gaussianPDFReal y d u * Real.exp (θ*u)) := by
    have hn : 0 < GreensCDRP.normalizedGreen g.1 1 r u t y hrt.le :=
      g.2 ⟨(r,u,t,y), hrt.le⟩
    have hlog := hLog u hu
    have hkernel := gaussianPDFReal_nonneg y d u
    -- Exponentiate the logarithmic envelope and restore the heat factor.
    have hfactor :
        Real.log (GreensCDRP.normalizedGreen g.1 1 r u t y hrt.le) + Real.log (f u) ≤
          K + θ*u - (t-r)/24 := by
      dsimp [greenShapeLogError] at hlog
      linarith
    rw [show AppendixC.green g.1 r u t y hrt =
      GreensCDRP.heat (t-r) (y-u) * GreensCDRP.normalizedGreen g.1 1 r u t y hrt.le by rfl,
      hheat u]
    calc
      gaussianPDFReal y d u * GreensCDRP.normalizedGreen g.1 1 r u t y hrt.le * f u =
          gaussianPDFReal y d u * Real.exp
            (Real.log (GreensCDRP.normalizedGreen g.1 1 r u t y hrt.le) + Real.log (f u)) := by
        rw [Real.exp_add, Real.exp_log hn, Real.exp_log (hpos u)]
        ring
      _ ≤ gaussianPDFReal y d u *
            Real.exp (K + θ*u - (t-r)/24) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfactor) hkernel
      _ = Real.exp (K - (t-r)/24) *
          (gaussianPDFReal y d u * Real.exp (θ*u)) := by
        rw [show K + θ*u - (t-r)/24 = (K - (t-r)/24) + θ*u by ring]
        rw [Real.exp_add]
        ring
  -- Positivity of the normalized Green function and datum gives nonnegativity.
  have hnonneg (u : ℝ) : 0 ≤
      AppendixC.green g.1 r u t y hrt * f u := by
    rw [show AppendixC.green g.1 r u t y hrt =
      GreensCDRP.heat (t-r) (y-u) * GreensCDRP.normalizedGreen g.1 1 r u t y hrt.le by rfl]
    exact mul_nonneg (mul_nonneg (GreensCDRP.HeatKernel.heat_nonneg _ _)
      (g.2 ⟨(r,u,t,y), hrt.le⟩).le) (hpos u).le
  have hInt : IntegrableOn (fun u : ℝ =>
      AppendixC.green g.1 r u t y hrt * f u) s := by
    -- Domination on the restricted measure gives integrability.
    apply hmajor.mono' (hmeas.aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem hs] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg u)] using hbound u hu
  -- Integrate the pointwise bound and extract the constant factor.
  refine ⟨hInt, ?_, hgauss.integrableOn⟩
  calc
    (∫ u in s, AppendixC.green g.1 r u t y hrt * f u) ≤
        ∫ u in s, Real.exp (K - (t-r)/24) *
          (gaussianPDFReal y d u * Real.exp (θ*u)) :=
      setIntegral_mono_on hInt hmajor hs hbound
    _ = Real.exp (K - (t-r)/24) *
        (∫ u in s, gaussianPDFReal y d u * Real.exp (θ*u)) := by
      rw [integral_const_mul]

end KPZErgodicity

end
