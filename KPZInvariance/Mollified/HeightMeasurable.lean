module

public import KPZInvariance.Mollified.PathKernelsAux

@[expose] public section

open MeasureTheory
open scoped Topology

namespace KPZInvariance

/-- The mollified initial height is jointly measurable in its profile and spatial argument; [BI-3.1], used again in [BI-6.1]. -/
theorem mollifiedHeight_joint_measurable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) :
    Measurable (fun q : C(ℝ, ℝ) × ℝ => mollifiedHeight φ ε q.1 q.2) := by
  have mi : Continuous (fun q : (C(ℝ, ℝ) × ℝ) × ℝ =>
      φ.rescale ε q.2 * (q.1.1 (q.1.2 - q.2) - q.1.1 (-q.2))) := by
    have hr := (φ.rescale_properties_provider ε).1.continuous
    fun_prop
  exact mi.stronglyMeasurable.integral_prod_right'.measurable

end KPZInvariance
