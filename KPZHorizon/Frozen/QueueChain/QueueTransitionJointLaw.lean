-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.BI.P2TwoSided.IsTwoSidedBrownianReal
public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsQueueUpdate
public import KPZHorizon.Frozen.QueueChain.IsQueueKernel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Independence.Basic
public import KPZHorizon.QueueChain

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

universe u

namespace KPZHorizon

theorem queue_transition_joint_law {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature) (n : ℕ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : is_queue_kernel β n κ)
    (B : Ω → ZeroSlopeDriver) (η ζ : Ω → QueueChainState n)
    (hBmeas : Measurable B) (hηmeas : Measurable η) (hζmeas : Measurable ζ)
    (hB : IsTwoSidedBrownianReal (fun ω => (B ω).1.1) P)
    (hInd : IndepFun B η P)
    (hupdate : ∀ᵐ ω ∂P, is_queue_update β (B ω).1 (η ω).1 (ζ ω).1) :
    Measure.map (fun ω => (η ω, ζ ω)) P = (Measure.map η P).compProd κ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.queue_transition_joint_law_provider P β n κ hκ B η ζ hBmeas hηmeas hζmeas hB hInd hupdate
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end

-- FROZEN_ANCHOR_SUFFIX_END
