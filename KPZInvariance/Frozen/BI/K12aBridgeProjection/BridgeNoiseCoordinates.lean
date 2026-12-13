module

public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def bridgeNoiseCoordinates {Ω : Type*}
    (W : GreensCDRP.SpaceTimeNoise Ω)
    (K : Submodule ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) (ω : Ω) : K :=
  ∑ i, W (e i) ω • e i

end KPZInvariance
