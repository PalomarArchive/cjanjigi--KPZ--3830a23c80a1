module

public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import KPZInvariance.Frozen.BI.K3Regularity.SpatialTestFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def slopePairing (f : SpatialTestFunction) (z : PositiveProfile) : ℝ :=
  -(∫ x, deriv f.1 x * Real.log (z.1 x))

end KPZInvariance

end
