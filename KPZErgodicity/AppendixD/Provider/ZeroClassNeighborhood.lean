module

public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixD.ZeroRadon
import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

namespace KPZErgodicity.AppendixD

open MeasureTheory TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

/-- In the zero-class remark of `sec:quotient`, every neighborhood of the zero
scaling class contains the entire quotient. -/
theorem zero_class_neighborhood_provider (U : Set AllRadonQuotient)
    (hU : U ∈ @nhds AllRadonQuotient allRadonQuotientTopology
      (allQuotientProjection zeroRadon)) : U = Set.univ := by
  let : TopologicalSpace PositiveRadonMeasure := vagueTopology
  let : TopologicalSpace AllRadonQuotient := allRadonQuotientTopology
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨μ, rfl⟩ := Quotient.mk_surjective q
  let : IsFiniteMeasureOnCompacts μ.1 := μ.2
  let scale : ℝ≥0 → PositiveRadonMeasure := fun c => ⟨c • μ.1, inferInstance⟩
  -- Compact-test integrals of scalar multiples vary continuously, including at zero.
  have hscale : Continuous scale := by
    apply continuous_iInf_rng.mpr
    intro ψ
    apply continuous_induced_rng.mpr
    change Continuous (fun c : ℝ≥0 => ∫ x : ℝ, ψ x ∂(c • μ.1))
    simp only [integral_smul_nnreal_measure]
    exact continuous_subtype_val.smul continuous_const
  -- Pull the zero-class neighborhood back along scaling and the quotient projection.
  have hprojection : Continuous allQuotientProjection := continuous_coinduced_rng
  have hzero : scale 0 = zeroRadon := by
    apply Subtype.ext
    exact zero_smul _ _
  have hpre : (allQuotientProjection ∘ scale) ⁻¹' U ∈ nhds (0 : ℝ≥0) := by
    apply (hprojection.comp hscale).continuousAt.preimage_mem_nhds
    simpa only [Function.comp_apply, hzero] using hU
  -- A neighborhood of zero contains a strictly positive scalar.
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let c : ℝ≥0 := ⟨ε / 2, le_of_lt (half_pos hε)⟩
  have hc : 0 < c := half_pos hε
  have hcball : c ∈ Metric.ball (0 : ℝ≥0) ε := by
    change dist c 0 < ε
    rw [NNReal.dist_eq]
    change |ε / 2 - 0| < ε
    rw [sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hmem := hball hcball
  -- Positive scalar multiples have the same quotient class as the original measure.
  have hclass : allQuotientProjection (scale c) = allQuotientProjection μ := by
    apply Quotient.sound
    exact ⟨c, hc, rfl⟩
  change allQuotientProjection (scale c) ∈ U at hmem
  rwa [hclass] at hmem

end KPZErgodicity.AppendixD

end
