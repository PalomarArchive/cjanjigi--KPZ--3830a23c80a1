module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.Bases
import Mathlib
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.Distance
import GreensCDRP.Topology.ICM.Complete
import GreensCDRP.Topology.ICM.RationalAtoms

/-!
# Complete separable ICM metric

The metric of `eq:ICMm` is complete and separable, as in `lem:ICM`.
Separability uses the source's countable family of rational atomic measures.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory TopologicalSpace

/-- `lem:ICM`: the distance of `eq:ICMm`, for each supplied admissible test family,
defines a complete separable metric on ICM together with zero. -/
theorem icm_union_zero_complete_separable_metric_family :
    ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
      (∀ ζ : ↥(icm ∪ {0}), ∀ j : ℕ, Integrable (φ.1 j) ζ.1) ∧
      (∀ ζ : ↥(icm ∪ {0}), ∀ a : ℝ, 0 < a →
        Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2))) ζ.1) ∧
      ∃ M : MetricSpace ↥(icm ∪ {0}),
        (∀ ζ η : ↥(icm ∪ {0}), @dist _ M.toDist ζ η = icmDistanceFamily φ ζ η) ∧
        @CompleteSpace _ M.toUniformSpace ∧
        @TopologicalSpace.SeparableSpace _ M.toUniformSpace.toTopologicalSpace := by
  intro φ
  refine ⟨fun ζ j => integrable_of_mem_icm_union_zero ζ.2 (φ.2.1 j).1 (φ.2.1 j).2.2,
    fun ζ a ha => integrable_exp_of_mem_icm_union_zero ζ.2 ha, ?_⟩
  obtain ⟨M, hM⟩ := exists_icmMetric φ
  refine ⟨M, hM, ?_, ?_⟩
  -- Cauchy coordinates give an admissible limit and convergence in the same metric.
  · refine completeSpace_of_dist M fun u hu => ?_
    simp only [hM] at hu
    obtain ⟨hC, hG⟩ := icm_coord_cauchySeq φ hu
    obtain ⟨ζ₀, hC₀, hG₀⟩ := exists_icm_limit_of_cauchySeq φ hC hG
    exact ⟨ζ₀, by simpa only [hM] using tendsto_icmDistanceFamily_of_coord φ hC₀ hG₀⟩
  -- Truncation and finite-test approximation produce the countable dense atomic family.
  · exact (denseRange_rationalAtomicICM φ M hM).separableSpace'

end GreensCDRP.Provider

end
