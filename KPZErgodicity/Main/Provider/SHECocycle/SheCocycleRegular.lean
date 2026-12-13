module

public import KPZErgodicity.Main.Evolution.MeasureFlow
public import KPZErgodicity.Main.Evolution.SHECocycleAux
public import KPZErgodicity.CanonicalNoise.WhiteNoiseBase
public import GreensCDRP.Topology.CICM.Basic
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.IsMarkovianGraph
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Topology.ContinuousMap.Compact
public import KPZErgodicity.Frozen.Main.SHECocycle.SHECocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocyclePhi
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.SHECocycle.SheCocycleAeEq
public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheInvariantGraph

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-- `phi-def`: identity at zero, sample measurability at each fixed time and
state, and joint time/state continuity on one full-probability event. Both state
topologies in the continuity assertion come from the supplied metric. -/
theorem she_cocycle_regular_provider {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) :
    (∀ ω f, sheCocyclePhi D 0 ω f = f) ∧
    (∀ t f, Measurable (fun ω => sheCocyclePhi D t ω f)) ∧
    (∀ᵐ ω ∂P,
      @Continuous (ℝ≥0 × AppendixCExtension.State) AppendixCExtension.State
        (instTopologicalSpaceProd (t₁ := inferInstance)
          (t₂ := D.1.toUniformSpace.toTopologicalSpace))
        D.1.toUniformSpace.toTopologicalSpace
        (fun p => sheCocyclePhi D p.1 ω p.2)) := by
  let : MetricSpace AppendixCExtension.State := D.1
  -- The sealed cocycle is the identity at time zero.
  have hzero : ∀ ω f, sheCocyclePhi D 0 ω f = f := D.2.phi_zero
  -- Restrict the fixed-time slab map to a state, then enlarge to the ambient field.
  have hmeas : ∀ t f, Measurable (fun ω => sheCocyclePhi D t ω f) := by
    intro t f
    exact ((D.2.phi_measurable t).comp
      (measurable_id.prodMk measurable_const)).mono (B.slab_le _ _) le_rfl
  -- The sealed common continuity event uses exactly the supplied metric topology.
  have hcont := D.2.phi_continuous
  exact ⟨hzero, hmeas, hcont⟩

end KPZErgodicity

end
