module

public import KPZErgodicity.General.Radon.IntervalEvaluation
public import PathLaws.Topology.PositiveRationalExtension

/-!
The rational convergence and regularity domains used in `lm:density`.
-/

@[expose] public section

namespace KPZErgodicity.Measure

open MeasureTheory Filter Topology Set

noncomputable section
local instance : TopologicalSpace PositiveRadonMeasure := vagueTopology
local instance : MeasurableSpace PositiveRadonMeasure := @borel PositiveRadonMeasure vagueTopology
local instance : BorelSpace PositiveRadonMeasure := ⟨rfl⟩

/-- Positive-radius interval averages used in `lm:density`. -/
def rationalAverage (ν : PositiveRadonMeasure) (q : ℚ) (n : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) / 2) *
    ν.1.real (Icc ((q : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
      ((q : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)))

/-- The domain of simultaneous rational-average convergence in `lm:density`. -/
def rationalConvergenceSet : Set PositiveRadonMeasure :=
  {ν | ∀ q : ℚ, CauchySeq (fun n => rationalAverage ν q n)}

/-- The finite rational limit on its convergence domain, used in `lm:density`. -/
noncomputable def rationalDensityValue (ν : rationalConvergenceSet) (q : ℚ) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (ν.2 q))

/-- The convergence and regularity domains are Borel, as required in `lm:density`. -/
theorem rational_density_domains_borel :
    MeasurableSet rationalConvergenceSet ∧
    (∀ q : ℚ, Measurable (fun ν : rationalConvergenceSet => rationalDensityValue ν q)) ∧
    MeasurableSet {ν : rationalConvergenceSet | PathLaws.RegularRationalValues (rationalDensityValue ν)} := by
  -- Interval evaluation makes every average a Borel coordinate.
  have hA (q : ℚ) (n : ℕ) : Measurable (fun ν : PositiveRadonMeasure => rationalAverage ν q n) :=
    measurable_const.mul (measurable_interval_mass _ _)
  -- The inverse-natural uniformity basis expresses convergence by countable tests.
  have hD : MeasurableSet rationalConvergenceSet := by
    unfold rationalConvergenceSet
    simp_rw [Metric.uniformity_basis_dist_inv_nat_succ.cauchySeq_iff]
    simp only [true_implies, mem_ofPred_eq]
    apply Measurable.setOf
    exact Measurable.forall fun q => Measurable.forall fun l =>
      Measurable.exists fun N => Measurable.forall fun m =>
      measurable_const.imp (Measurable.forall fun n =>
        measurable_const.imp
          (measurableSet_lt ((hA q m).dist (hA q n)) measurable_const).mem)
  -- Finite limits are taken only on the convergence subtype.
  have hV (q : ℚ) : Measurable (fun ν : rationalConvergenceSet => rationalDensityValue ν q) := by
    apply measurable_of_tendsto_metrizable
      (fun n => (hA q n).comp measurable_subtype_coe)
    exact tendsto_pi_nhds.mpr fun ν =>
      Classical.choose_spec (cauchySeq_tendsto_of_complete (ν.2 q))
  refine ⟨hD, hV, ?_⟩
  -- Compact-window uniform continuity and lower bounds are countable tests too.
  unfold PathLaws.RegularRationalValues
  simp_rw [Metric.uniformity_basis_dist_inv_nat_succ.uniformContinuousOn_iff
    Metric.uniformity_basis_dist_inv_nat_succ]
  simp only [true_implies, true_and, mem_ofPred_eq]
  apply Measurable.setOf
  exact Measurable.forall fun k => measurable_const.imp
    ((Measurable.forall fun l =>
      Measurable.exists fun m =>
        Measurable.forall fun p => measurable_const.imp
          (Measurable.forall fun q => measurable_const.imp
            (measurable_const.imp
              (measurableSet_lt ((hV p).dist (hV q)) measurable_const).mem))).and
    (Measurable.exists fun m => measurable_const.and
      (Measurable.forall fun q => measurable_const.imp
        (measurable_const.imp (measurableSet_le measurable_const (hV q)).mem))))

end
end KPZErgodicity.Measure
