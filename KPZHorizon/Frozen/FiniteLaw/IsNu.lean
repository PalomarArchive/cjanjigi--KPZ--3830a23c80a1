module

public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

namespace KPZHorizon

def is_nu {n : ℕ} (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) : Prop :=
  IsProbabilityMeasure ν ∧
    iIndepFun (fun i (Y : Fin n → PinnedPath) => (Y i).1) ν ∧
    ∀ i : Fin n, PathLaws.is_two_sided_brownian_with_drift
      (fun Y : Fin n → PinnedPath => (Y i).1) ν 1 (lam.1 i)

end KPZHorizon

end
