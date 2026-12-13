module

public import GaussianAnalysis.Operators.SpatialConvolutionAux
public import GaussianAnalysis.Mollifier.OrientedIntervalProperties

/-! # Approximation of interval tests; [BI-6.1]. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Convolution Topology

namespace GaussianAnalysis

/-- Smoothing the oriented interval gives the mollified interval test, with
identical endpoint and scale; [BI-3.1], [BI-6.1]. -/
theorem convolveL2_orientedIntervalTest (φ : RealMollifier)
    (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    φ.convolveL2 ε (orientedIntervalTest y) = φ.intervalTest ε y := by
  -- Identify the scalar convolution using the same interval representative.
  apply Lp.ext
  have hc := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
    (Filter.EventuallyEq.rfl : φ.rescale ε =ᵐ[volume] φ.rescale ε)
    (orientedIntervalTest_properties_provider y 0).1
  have hr := (φ.convolveL2_coeFn_provider ε (orientedIntervalTest y)).2
  rw [hc] at hr
  exact hr.trans (φ.tests_coeFn_provider ε y).2.symm

/-- Mollified Brownian interval tests converge to the same oriented interval
in spatial L²; [BI-6.1]. -/
theorem intervalTest_tendsto (φ : RealMollifier) (y : ℝ) :
    Tendsto (fun ε : {a : ℝ // 0 < a} => φ.intervalTest ε y)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (orientedIntervalTest y)) := by
  -- Apply the strong approximate identity to the fixed interval vector.
  simpa only [convolveL2_orientedIntervalTest] using
    (φ.convolveL2_tendsto_provider (orientedIntervalTest y)).1

end GaussianAnalysis

end
