module

public import Mathlib

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set Topology
open scoped ENNReal

/-- `sec:quotient`, `Sst`: compact finiteness is tested on integer symmetric intervals. -/
theorem isFiniteMeasureOnCompacts_iff_Icc_nat (μ : Measure ℝ) :
    IsFiniteMeasureOnCompacts μ ↔ ∀ n : ℕ, μ (Icc (-(n : ℝ)) n) < ∞ := by
  constructor
  · intro h
    let := h
    intro n
    exact isCompact_Icc.measure_lt_top
  · intro h
    constructor
    intro K hK
    -- A compact set is bounded, hence lies in an integer symmetric interval.
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hsub : K ⊆ Icc (-(n : ℝ)) n := by
      intro x hx
      have hx' : |x| ≤ r := by simpa only [Real.dist_eq, sub_zero, Metric.mem_closedBall] using hr hx
      exact abs_le.mp (hx'.trans hn.le)
    exact (measure_mono hsub).trans_lt (h n)

/-- `sec:quotient`, `Sst`: full support is tested on rational open intervals. -/
theorem support_eq_univ_iff_Ioo_rat (μ : Measure ℝ) :
    μ.support = univ ↔ ∀ p q : ℚ, p < q → 0 < μ (Ioo (p : ℝ) q) := by
  constructor
  · intro h p q hpq
    obtain ⟨x, hpx, hxq⟩ := exists_between (show (p : ℝ) < q by exact_mod_cast hpq)
    have hx : x ∈ μ.support := by rw [h]; exact mem_univ x
    exact (μ.mem_support_iff_forall x).mp hx _ (Ioo_mem_nhds hpx hxq)
  · intro h
    apply eq_univ_of_forall
    intro x
    apply (μ.mem_support_iff_forall x).mpr
    intro U hU
    -- Put a rational interval around the point inside the given neighborhood.
    obtain ⟨a, b, ⟨hax, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
    have hpq : p < q := by exact_mod_cast hpx.trans hxq
    have hsub : Ioo (p : ℝ) q ⊆ U := by
      intro y hy
      exact hab ⟨hap.trans hy.1, hy.2.trans hqb⟩
    exact (h p q hpq).trans_le (measure_mono hsub)

/-- `sec:quotient`, `Sst`: the finite-on-compacts, full-support branch is measurable. -/
theorem measurableSet_radon_fullSupport_branch
    {X : Type*} [MeasurableSpace X] {ν : X → Measure ℝ}
    (hν : Measurable ν) :
    MeasurableSet {x | IsFiniteMeasureOnCompacts (ν x) ∧ (ν x).support = Set.univ} := by
  have hfinite : MeasurableSet {x | ∀ n : ℕ, ν x (Icc (-(n : ℝ)) n) < ∞} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro n
    exact measurableSet_lt
      ((Measure.measurable_coe measurableSet_Icc).comp hν) measurable_const
  have hsupport : MeasurableSet {x | ∀ p q : ℚ, p < q → 0 < ν x (Ioo (p : ℝ) q)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => ?_
    refine MeasurableSet.iInter fun _hpq => ?_
    exact measurableSet_lt measurable_const
      ((Measure.measurable_coe measurableSet_Ioo).comp hν)
  simpa only [isFiniteMeasureOnCompacts_iff_Icc_nat, support_eq_univ_iff_Ioo_rat] using
    (show MeasurableSet {x | (∀ n : ℕ, ν x (Icc (-(n : ℝ)) n) < ∞) ∧ (∀ p q : ℚ, p < q → 0 < ν x (Ioo (p : ℝ) q))} from hfinite.inter hsupport)

end KPZErgodicity
