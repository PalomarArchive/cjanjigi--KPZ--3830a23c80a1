module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Distance
import GreensCDRP.Topology.CICM.Convergence
import GreensCDRP.Topology.CICM.Coordinates

/-! Run 028 r2 calibration of provider item Q21 against the r2 helper interfaces. The public
imports are those of the provider stub `GreensCDRP/Topology/Provider/CICMTopologyMetric.lean`; the
statement is copied from the frozen file. -/

public section

namespace GreensCDRP.Provider

open MeasureTheory Filter Topology

theorem cicm_distance_metrizes :
    (∀ f : ↥cicm, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    ∃ M : MetricSpace ↥cicm,
      (∀ f g : ↥cicm, @dist _ M.toDist f g = cicmDistance f g) ∧
      M.toUniformSpace.toTopologicalSpace = cicmTopology := by
  refine ⟨fun f a ha => integrable_cicm f ha, ?_⟩
  obtain ⟨M, hM⟩ := exists_cicmMetric
  refine ⟨M, hM, le_antisymm ?_ ?_⟩
  · unfold cicmTopology
    refine le_inf (le_inf ?_ ?_) (le_iInf fun a => ?_)
    · rw [← continuous_iff_le_induced]
      refine continuous_of_tendsto_dist M _ fun u x hu => ?_
      have hd : Tendsto (fun n => cicmDistance (u n) x) atTop (𝓝 0) := by
        simpa only [hM] using hu
      exact (cicm_tendsto_of_dist hd).1
    · rw [← continuous_iff_le_induced]
      refine continuous_of_tendsto_dist M _ fun u x hu => ?_
      have hd : Tendsto (fun n => cicmDistance (u n) x) atTop (𝓝 0) := by
        simpa only [hM] using hu
      exact (cicm_tendsto_of_dist hd).2.1
    · rw [← continuous_iff_le_induced]
      refine continuous_of_tendsto_dist M _ fun u x hu => ?_
      have hd : Tendsto (fun n => cicmDistance (u n) x) atTop (𝓝 0) := by
        simpa only [hM] using hu
      exact (cicm_tendsto_of_dist hd).2.2 a.1 a.2
  · exact cicmTopology_le_induced.trans (le_topology_of_continuous_dist M _ fun f => by
      simpa only [hM] using continuous_cicmDistance_induced f)

end GreensCDRP.Provider

end
