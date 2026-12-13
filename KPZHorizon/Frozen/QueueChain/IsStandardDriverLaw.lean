module

public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver

@[expose] public section

open MeasureTheory PathLaws

namespace KPZHorizon

def is_standard_driver_law (W : Measure ZeroSlopeDriver) : Prop :=
  IsProbabilityMeasure W ∧ IsTwoSidedBrownianReal (fun B : ZeroSlopeDriver => B.1.1) W

end KPZHorizon

end
