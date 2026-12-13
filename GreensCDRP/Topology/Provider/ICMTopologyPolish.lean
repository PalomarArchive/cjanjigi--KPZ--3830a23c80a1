module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.Provider.ICMTestFamilyExists
import GreensCDRP.Topology.Provider.ICMMetricFamily
import GreensCDRP.Topology.Provider.ICMTopologyMetric

/-!
# Provider for ICMTopologyPolish

The frozen statement imports this provider module.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

theorem icm_topology_polish :
    (∀ ψ : {ψ : ℝ → ℝ // Continuous ψ ∧ HasCompactSupport ψ},
      ∀ ζ : ↥(icm ∪ {0}), Integrable ψ.1 ζ.1) ∧
    (∀ ζ : ↥(icm ∪ {0}), ∀ a : ℝ, 0 < a →
      Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
    @PolishSpace ↥(icm ∪ {0}) icmTopology := by
  obtain ⟨φ, hφ⟩ := GreensCDRP.Provider.exists_icm_test_family
  obtain ⟨-, hG₁, M₁, hM₁, hC, hS⟩ :=
    GreensCDRP.Provider.icm_union_zero_complete_separable_metric_family ⟨φ, hφ⟩
  obtain ⟨hT, -, M₂, hM₂, hτ⟩ := GreensCDRP.Provider.icm_distance_family_metrizes ⟨φ, hφ⟩
  have hM : M₁ = M₂ := metricSpace_eq_of_dist_eq M₁ M₂ fun x y => (hM₁ x y).trans (hM₂ x y).symm
  subst hM
  exact ⟨hT, hG₁, polishSpace_of_metric icmTopology M₁ hτ hC hS⟩

end GreensCDRP.Provider

end
