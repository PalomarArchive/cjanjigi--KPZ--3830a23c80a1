module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ExtremeDecomposition

/-- The bounded measurable scalar tests in the §12.2 bridge are integrable on
all bounded intervals. -/
theorem intervalIntegrable_of_bounded_measurable (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ t, abs (f t) ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  obtain ⟨C, hC⟩ := hb
  exact (intervalIntegrable_const (c := C)).mono_fun'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using hC t)

/-- In the scalar bridge for Dynkin §12.2, translating a positive interval by
a nonnegative rational preserves its integral. -/
theorem integral_add_rat_eq_of_positive_rat_periodic (f : ℝ → ℝ)
    (hper : ∀ (q : ℚ), 0 ≤ q → ∀ t : ℝ, 0 < t → f (t + (q : ℝ)) = f t)
    (q : ℚ) (hq : 0 ≤ q) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_hi : ∀ x y : ℝ, IntervalIntegrable f volume x y) :
    (∫ t in a + (q : ℝ)..b + (q : ℝ), f t) = ∫ t in a..b, f t := by
  have hpositive : 0 < min a b := lt_min ha hb
  -- Change variables, then use the period on the positive ray.
  rw [← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro t ht
  exact hper q hq t (lt_of_lt_of_le hpositive ht.1)

/-- In the scalar bridge for Dynkin §12.2, every positive interval of a fixed
nonnegative rational length has the same integral. -/
theorem integral_rat_length_eq_of_positive_rat_periodic (f : ℝ → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ t, abs (f t) ≤ C)
    (hper : ∀ (q : ℚ), 0 ≤ q → ∀ t : ℝ, 0 < t → f (t + (q : ℝ)) = f t)
    (q : ℚ) (hq : 0 ≤ q) (a b : ℝ) (ha : 0 < a) (hbpos : 0 < b) :
    (∀ x y : ℝ, IntervalIntegrable f volume x y) ∧
    (∫ t in a..a + (q : ℝ), f t) = ∫ t in b..b + (q : ℝ), f t := by
  have hi := intervalIntegrable_of_bounded_measurable f hf hb
  refine ⟨hi, ?_⟩
  -- Splitting at the two starting points gives the same long integral.
  have hfirst := intervalIntegral.integral_add_adjacent_intervals
    (hi a (a + (q : ℝ))) (hi (a + (q : ℝ)) (b + (q : ℝ)))
  have hsecond := intervalIntegral.integral_add_adjacent_intervals
    (hi a b) (hi b (b + (q : ℝ)))
  -- The intervening translated intervals cancel by rational periodicity.
  have hshift := integral_add_rat_eq_of_positive_rat_periodic f hper q hq a b ha hbpos hi
  linarith only [hfirst, hsecond, hshift]

/-- The scalar bridge for Dynkin §12.2: a bounded measurable function whose
nonnegative rational shifts are periods on the positive ray is constant almost
everywhere on that ray. -/
theorem ae_eq_const_of_positive_rat_periodic (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ t, abs (f t) ≤ C)
    (hper : ∀ (q : ℚ), 0 ≤ q → ∀ t : ℝ, 0 < t → f (t + (q : ℝ)) = f t) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), f t = c := by
  have hi := intervalIntegrable_of_bounded_measurable f hf hb
  -- Boundedness supplies the local integrability needed for differentiation.
  have hloc : LocallyIntegrable f volume := by
    intro x
    exact ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (hi (x - 1) (x + 1)).1⟩
  have hdiff : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a, HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
    (LocallyIntegrable.ae_hasDerivAt_integral hloc).filter_mono ae_restrict_le
  obtain ⟨a, ha, hda⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi (0 : ℝ)) ≠ 0 by simp) hdiff
  -- Differentiation along shrinking rational intervals replaces the tiling
  -- and remainder estimate in the plan (authorized alternative route).
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => by simp only [mem_Ioi]; positivity)⟩
  have hlim_a := (hda a).tendsto_slope_zero_right.comp hsmall
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero,
    smul_eq_mul] at hlim_a
  refine ⟨f a, ?_⟩
  filter_upwards [hdiff, ae_restrict_mem measurableSet_Ioi] with b hdb hbpos
  have hlim_b := (hdb b).tendsto_slope_zero_right.comp hsmall
  simp only [Function.comp_def, intervalIntegral.integral_same, sub_zero,
    smul_eq_mul] at hlim_b
  -- The averages over the same rational length agree at both base points.
  have havg (n : ℕ) :
      (∫ t in b..b + 1 / ((n : ℝ) + 1), f t) =
        ∫ t in a..a + 1 / ((n : ℝ) + 1), f t := by
    have heq := (integral_rat_length_eq_of_positive_rat_periodic f hf hb hper
      (1 / ((n : ℚ) + 1)) (by positivity) b a hbpos ha).2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using heq
  have hlim_b' : Tendsto
      (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ *
        ∫ t in a..a + 1 / ((n : ℝ) + 1), f t) atTop (𝓝 (f b)) := by
    exact hlim_b.congr' (Eventually.of_forall fun n => by rw [havg n])
  -- Uniqueness of the limit identifies every positive Lebesgue point.
  exact tendsto_nhds_unique hlim_b' hlim_a

end ExtremeDecomposition

end
