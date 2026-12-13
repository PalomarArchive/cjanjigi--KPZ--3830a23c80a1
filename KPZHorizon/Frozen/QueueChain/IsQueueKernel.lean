module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsStandardDriverLaw
public import KPZHorizon.Frozen.QueueChain.IsQueueUpdate
public import Mathlib.Probability.Kernel.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

def is_queue_kernel (β : PositiveTemperature) (n : ℕ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) : Prop :=
  ∃ W : Measure ZeroSlopeDriver, is_standard_driver_law W ∧
    ∃ T : ZeroSlopeDriver × QueueChainState n → QueueChainState n,
      Measurable T ∧ (∀ p, is_queue_update β p.1.1 p.2.1 (T p).1) ∧
        ∀ η, κ η = Measure.map (fun B => T (B, η)) W

end KPZHorizon

end
