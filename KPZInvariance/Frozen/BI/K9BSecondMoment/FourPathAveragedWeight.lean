module

public import KPZInvariance.Frozen.BI.K9BSecondMoment.FourPathPosition
public import KPZInvariance.Frozen.BI.K9aTerminalReward.FourPathPotential
public import KPZInvariance.Frozen.BI.K9aTerminalReward.FourPathTerminalLog
public import PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def fourPathAveragedWeight (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ℝ :=
  Real.exp ((∫ v : Iic T, fourPathPotential φ ε (fourPathPosition X v)
    ∂PathLaws.occupationTimeMeasure T) +
      fourPathTerminalLog φ ε (fourPathPosition X ⟨T, le_rfl⟩))

end KPZInvariance

end
