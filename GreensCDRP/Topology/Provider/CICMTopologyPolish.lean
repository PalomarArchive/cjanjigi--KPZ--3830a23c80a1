module

public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import Mathlib.Topology.MetricSpace.Polish
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.Provider.CICMMetric
import GreensCDRP.Topology.Provider.CICMTopologyMetric

/-!
# Provider for CICMTopologyPolish

The frozen statement imports this provider module.
The corresponding theorem is to be proved here.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

theorem cicm_topology_polish :
    (∀ f : ↥cicm, ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
    @PolishSpace ↥cicm cicmTopology := by
  obtain ⟨hG, M₁, hM₁, hC, hS⟩ := GreensCDRP.Provider.cicm_complete_separable_metric
  obtain ⟨-, M₂, hM₂, hτ⟩ := GreensCDRP.Provider.cicm_distance_metrizes
  have hM : M₁ = M₂ := metricSpace_eq_of_dist_eq M₁ M₂ fun x y => (hM₁ x y).trans (hM₂ x y).symm
  subst hM
  exact ⟨hG, polishSpace_of_metric cicmTopology M₁ hτ hC hS⟩

end GreensCDRP.Provider

end
