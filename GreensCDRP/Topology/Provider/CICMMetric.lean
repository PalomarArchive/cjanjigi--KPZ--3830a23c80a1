module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.Bases
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Distance
import GreensCDRP.Topology.CICM.DenseFamily
import GreensCDRP.Topology.Provider.ICMTestFamilyExists
import GreensCDRP.Topology.CICM.Complete

/-!
# A complete separable metric on CICM

The CICM lemma following `lem:ICM`: completeness uses the positive locally uniform
limit and ICM completeness; separability uses compact tests plus positive rational Gaussians.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory TopologicalSpace

/-- The CICM lemma following `lem:ICM`: `eq:CICMm` defines a complete separable metric
on the positive continuous admissible densities of `eq:CICM`. -/
theorem cicm_complete_separable_metric :
    (∀ f : ↥cicm, ∀ a : ℝ, 0 < a →
        Integrable (fun y : ℝ => Real.exp (-(a * y ^ 2)) * f.1 y)) ∧
      ∃ M : MetricSpace ↥cicm,
        (∀ f g : ↥cicm, @dist _ M.toDist f g = cicmDistance f g) ∧
        @CompleteSpace _ M.toUniformSpace ∧
        @TopologicalSpace.SeparableSpace _ M.toUniformSpace.toTopologicalSpace := by
  refine ⟨fun f a ha => integrable_cicm f ha, ?_⟩
  obtain ⟨M, hM⟩ := exists_cicmMetric
  refine ⟨M, hM, ?_, ?_⟩
  -- Cauchy coordinates converge to one admissible positive density.
  · refine completeSpace_of_dist M fun u hu => ?_
    simp only [hM] at hu
    have hρ := fun m : ℕ => eventually_lt_of_mul_min_one_le (two_zpow_neg_succ_pos m) hu
      (fun p q => cicm_sup_term_le (u p) (u q) m)
    have hI := fun m : ℕ => cauchySeq_of_mul_min_one_abs_le (two_zpow_neg_succ_pos m) hu
      (fun p q => cicm_gauss_term_le (u p) (u q) m)
    obtain ⟨F, hFρ, hFI⟩ := exists_cicm_limit_of_cauchySeq hρ hI
    exact ⟨F, by simpa only [hM] using tendsto_cicmDistance_of_coord hFρ hFI⟩
  -- The source's compact-test family with rational Gaussian perturbations is dense.
  · obtain ⟨φ, hφ⟩ := exists_icm_test_family
    let _ : MetricSpace ↥cicm := M
    let _ : TopologicalSpace ↥cicm := M.toUniformSpace.toTopologicalSpace
    exact (denseRange_cicmDenseFamily ⟨φ, hφ⟩ M hM).separableSpace'


end GreensCDRP.Provider

end
