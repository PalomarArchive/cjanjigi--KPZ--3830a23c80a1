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

/-- `fi-coc`: for each fixed earlier duration there is one full-probability event
for every later duration and every initial class. -/
-- ERRATUM KE16: the event is fixed-shift, obtained with joint time/state continuity.
theorem she_cocycle_fixed_shift_provider {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : AppendixE.WhiteNoiseBase P} (D : SHECocycle B) :
    ∀ s : ℝ≥0, ∀ᵐ ω ∂P, ∀ (t : ℝ≥0), s ≤ t →
      ∀ f : AppendixCExtension.State,
        sheCocyclePhi D (t - s) (B.theta (s : ℝ) ω) (sheCocyclePhi D s ω f) =
          sheCocyclePhi D t ω f := by
  let : MetricSpace AppendixCExtension.State := D.1
  let : TopologicalSpace AppendixCExtension.State := D.1.toUniformSpace.toTopologicalSpace
  intro s
  -- Intersect the cocycle events at a countable dense set of later durations.
  obtain ⟨A, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hdense_cocycle : ∀ᵐ ω ∂P, ∀ u ∈ A, ∀ f : AppendixCExtension.State,
      sheCocyclePhi D (s + u) ω f =
        sheCocyclePhi D u (B.theta (s : ℝ) ω) (sheCocyclePhi D s ω f) :=
    (ae_ball_iff hcount).mpr (fun u _ => D.2.cocycle s u)
  -- Both original and shifted samples have jointly continuous time/state maps.
  have hshift := (B.measure_preserving (s : ℝ)).quasiMeasurePreserving.ae
    D.2.phi_continuous
  filter_upwards [hdense_cocycle, D.2.phi_continuous, hshift] with ω hω hc hcs
  intro t hst f
  have hleft : Continuous (fun u : ℝ≥0 => sheCocyclePhi D (s + u) ω f) :=
    hc.comp ((continuous_const.add continuous_id).prodMk continuous_const)
  have hright : Continuous (fun u : ℝ≥0 =>
      sheCocyclePhi D u (B.theta (s : ℝ) ω) (sheCocyclePhi D s ω f)) :=
    hcs.comp (continuous_id.prodMk continuous_const)
  -- Continuity extends the identity to every later duration, on the same event.
  have hall := hleft.ext_on hdense hright (fun u hu => hω u hu f)
  have h := congrFun hall (t - s)
  rw [add_tsub_cancel_of_le hst] at h
  exact h.symm

end KPZErgodicity

end
