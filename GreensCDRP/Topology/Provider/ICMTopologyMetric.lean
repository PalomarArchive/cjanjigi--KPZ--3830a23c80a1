module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.Distance
import GreensCDRP.Topology.ICM.Convergence

/-! Run 028 r2 calibration of provider item Q13 against the r2 helper interfaces. The public
imports are those of the provider stub `GreensCDRP/Topology/Provider/ICMTopologyMetric.lean`; the
statement is copied from the frozen file. -/

public section

namespace GreensCDRP.Provider

open MeasureTheory Filter Topology

theorem icm_distance_family_metrizes :
    ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
      (∀ ψ : {ψ : ℝ → ℝ // Continuous ψ ∧ HasCompactSupport ψ},
        ∀ ζ : ↥(icm ∪ {0}), Integrable ψ.1 ζ.1) ∧
      (∀ ζ : ↥(icm ∪ {0}), ∀ a : ℝ, 0 < a →
        Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
      ∃ M : MetricSpace ↥(icm ∪ {0}),
        (∀ ζ η : ↥(icm ∪ {0}), @dist _ M.toDist ζ η = icmDistanceFamily φ ζ η) ∧
        M.toUniformSpace.toTopologicalSpace = icmTopology := by
  intro φ
  refine ⟨fun ψ ζ => integrable_of_mem_icm_union_zero ζ.2 ψ.2.1 ψ.2.2,
    fun ζ a ha => integrable_exp_of_mem_icm_union_zero ζ.2 ha, ?_⟩
  obtain ⟨M, hM⟩ := exists_icmMetric φ
  refine ⟨M, hM, le_antisymm ?_ ?_⟩
  · unfold icmTopology
    refine le_inf (le_iInf fun ψ => ?_) (le_iInf fun a => ?_)
    · rw [← continuous_iff_le_induced]
      refine continuous_of_tendsto_dist M _ fun u x hu => ?_
      have hd : Tendsto (fun n => icmDistanceFamily φ (u n) x) atTop (𝓝 0) := by
        simpa only [hM] using hu
      obtain ⟨hC, hG⟩ := icm_coord_tendsto_of_dist φ hd
      exact (icm_tendsto_of_coord φ hC hG).1 ψ.1 ψ.2.1 ψ.2.2
    · rw [← continuous_iff_le_induced]
      refine continuous_of_tendsto_dist M _ fun u x hu => ?_
      have hd : Tendsto (fun n => icmDistanceFamily φ (u n) x) atTop (𝓝 0) := by
        simpa only [hM] using hu
      obtain ⟨hC, hG⟩ := icm_coord_tendsto_of_dist φ hd
      exact (icm_tendsto_of_coord φ hC hG).2 a.1 a.2
  · exact (icmTopology_le_induced φ).trans (le_topology_of_continuous_dist M _ fun ζ => by
      simpa only [hM] using continuous_icmDistanceFamily_induced φ ζ)

end GreensCDRP.Provider

end
