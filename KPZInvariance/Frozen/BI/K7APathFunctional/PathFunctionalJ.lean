module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import GaussianAnalysis.Frozen.BI.A1Mollifier.CovariancePrimitive
public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def pathFunctionalJ (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (D : C(Iic T, ℝ))
    (a : Iic T) (b : {v : Iic T // a ≤ v}) : ℝ :=
  φ.covariancePrimitive ε (D b.1) - φ.covariancePrimitive ε (D a) -
    ∫ v : Iic T in Ioc a b.1, deriv (φ.covariance ε) (D v)
      ∂PathLaws.occupationTimeMeasure T

end KPZInvariance

end
