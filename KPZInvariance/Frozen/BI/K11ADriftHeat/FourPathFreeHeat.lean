module

public import KPZInvariance.Frozen.BI.K9aTerminalReward.FourPathTerminalLog
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathFreeHeat (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (q : ℝ≥0) (x : EuclideanSpace ℝ (Fin 4)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (fourPathTerminalLog φ ε (x + z)))
    ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))

end KPZInvariance

end
