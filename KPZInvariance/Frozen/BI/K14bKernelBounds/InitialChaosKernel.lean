module

public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def initialChaosKernel (n : ℕ) (s : ℝ)
    (T : {a : ℝ // 0 < a}) (x : ℝ) (b : ℝ → ℝ) (r z : Fin n → ℝ)
    (_hb : Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, z i)) * b y)
      (volume : Measure ℝ)) : ℝ :=
  ∫ y, GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, z i)) * b y

end KPZInvariance

end
