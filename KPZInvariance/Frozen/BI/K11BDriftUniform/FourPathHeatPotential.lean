module

public import KPZInvariance.Frozen.BI.K9aTerminalReward.FourPathPotential
public import GaussianAnalysis.Frozen.BI.A8WeightedGradient.ProductGaussianDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathHeatPotential (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (v : Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ≥0∞ :=
  ∫⁻ z : Fin 4 → ℝ, ENNReal.ofReal
    (GaussianAnalysis.productGaussianDensity v.1 v.2 z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z))

end KPZInvariance

end
