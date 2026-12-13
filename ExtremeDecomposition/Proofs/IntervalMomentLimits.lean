module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.HasSupportLimitProperty
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.UnitIntervalMonomials
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ExtremeDecomposition

/-- Dynkin §4.2.A: limits of the monomial moments on the unit interval are
represented by a probability measure. -/
theorem unitIntervalMonomials_hasSupportLimitProperty :
    HasSupportLimitProperty unitIntervalMonomials := by
  intro μ l h
  -- Compactness supplies one cluster probability for all the moments.
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map μ atTop)
  refine ⟨ν, ?_⟩
  rintro f ⟨n, rfl⟩
  have hc : Continuous (fun x : unitInterval => (x : ℝ) ^ n) :=
    continuous_subtype_val.pow n
  have hi : Integrable (fun x : unitInterval => (x : ℝ) ^ n) (ν : Measure _) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Each continuous monomial has a continuous integral on probabilities.
  let g : C(unitInterval, ℝ) := ⟨_, hc⟩
  have hcont := ProbabilityMeasure.continuous_integral_continuousMap g
  have hcluster := (show MapClusterPt ν atTop μ from hν).continuousAt_comp hcont.continuousAt
  have hlimit := (h _ ⟨n, rfl⟩).2
  refine ⟨hi, ?_⟩
  exact (eq_of_nhds_neBot (hcluster.clusterPt.mono hlimit)).symm

end ExtremeDecomposition

end
