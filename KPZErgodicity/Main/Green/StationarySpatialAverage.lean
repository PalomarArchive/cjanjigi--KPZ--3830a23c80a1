module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace KPZErgodicity

/-- Integrability of the finite spatial increment and the normalized height error;
`KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r1-terra-first`. -/
theorem spatial_average_errors_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → ℕ → Ω → ℝ) (hH : ∀ n j, Integrable (H n j) μ)
    (a : ℝ) (n m k : ℕ) :
    Integrable (fun ω => |(∑ j ∈ Finset.range m,
      (H (k + 1) j ω - H k j ω)) / (m : ℝ) - a|) μ ∧
    Integrable (fun ω => |(H n 0 ω - H 0 0 ω) / (n : ℝ) - a|) μ ∧
    Integrable (fun ω => ∑ j ∈ Finset.range m, |H n j ω - H n 0 ω|) μ := by
  -- Finite sums, scalar division and absolute values preserve integrability.
  have hs : Integrable (fun ω => ∑ j ∈ Finset.range m,
      (H (k + 1) j ω - H k j ω)) μ :=
    integrable_finsetSum _ (fun j _ => (hH (k + 1) j).sub (hH k j))
  have hb : Integrable (fun ω => ∑ j ∈ Finset.range m,
      |H n j ω - H n 0 ω|) μ :=
    integrable_finsetSum _ (fun j _ => ((hH n j).sub (hH n 0)).abs)
  exact ⟨((hs.div_const _).sub (integrable_const a)).abs,
    ((((hH n 0).sub (hH 0 0)).div_const _).sub (integrable_const a)).abs, hb⟩

/-- Summing the pointwise spatial boundary bounds controls their integral;
`KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r1-terra-first`. -/
theorem spatial_average_boundary_sum_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → ℕ → Ω → ℝ) (hH : ∀ n j, Integrable (H n j) μ)
    (C : ℕ → ℝ)
    (hC : ∀ n j, (∫ ω, |H n j ω - H n 0 ω| ∂μ) ≤ C j)
    (n m : ℕ) :
    Integrable (fun ω => ∑ j ∈ Finset.range m, |H n j ω - H n 0 ω|) μ ∧
    (∫ ω, ∑ j ∈ Finset.range m, |H n j ω - H n 0 ω| ∂μ) ≤
      ∑ j ∈ Finset.range m, C j := by
  have hi (j : ℕ) : Integrable (fun ω => |H n j ω - H n 0 ω|) μ :=
    ((hH n j).sub (hH n 0)).abs
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_le_sum (fun j _ => hC n j)

/-- Finite spatial sums of successive increments telescope in time;
`KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r1-terra-first`. -/
theorem spatial_average_increment_telescope
    {Ω : Type*} (H : ℕ → ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range m,
      (H (k + 1) j ω - H k j ω)) =
    ∑ j ∈ Finset.range m, (H n j ω - H 0 j ω) := by
  -- Exchange the finite sums and telescope each spatial coordinate.
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_range_sub (fun k => H k j ω) n

/-- Uniform bounds on unit spatial-average errors sum over any finite time interval;
`KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r2-terra-first`. -/
theorem spatial_average_increment_error_sum_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → ℕ → Ω → ℝ) (hH : ∀ n j, Integrable (H n j) μ)
    (a : ℝ) (e : ℕ → ℝ)
    (he : ∀ m, 0 < m → ∀ k,
      (∫ ω, |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
        (m : ℝ) - a| ∂μ) ≤ e m)
    (n m : ℕ) (hm : 0 < m) :
    Integrable (fun ω => ∑ k ∈ Finset.range n,
      |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
        (m : ℝ) - a|) μ ∧
    (∫ ω, ∑ k ∈ Finset.range n,
      |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
        (m : ℝ) - a| ∂μ) ≤ (n : ℝ) * e m := by
  -- Integrate the finite sum and apply the same bound at each time.
  have hi (k : ℕ) : Integrable (fun ω =>
      |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
        (m : ℝ) - a|) μ :=
    (spatial_average_errors_integrable μ H hH a n m k).1
  refine ⟨integrable_finsetSum _ (fun k _ => hi k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hi k)]
  calc
    _ ≤ ∑ _k ∈ Finset.range n, e m := Finset.sum_le_sum (fun k _ => he m hm k)
    _ = (n : ℝ) * e m := by simp


/-- A nonnegative sequence converges to zero when each fixed spatial scale
has a vanishing inverse-time correction and the scale error tends to zero;
`KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r2-terra-first`. -/
theorem tendsto_zero_of_spatial_average_bounds
    (f e K : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ m, 0 < m → ∀ n, 0 < n → f n ≤ e m + K m / (n : ℝ)) :
    Tendsto f atTop (𝓝 0) := by
  -- Fix a sufficiently large spatial scale, then send time to infinity.
  apply tendsto_order.mpr
  constructor
  · intro b hb0
    exact Filter.Eventually.of_forall (fun n => lt_of_lt_of_le hb0 (hf n))
  · intro b hb0
    have hem : ∀ᶠ m in atTop, e m < b := he.eventually (Iio_mem_nhds hb0)
    have hmpos : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
    obtain ⟨m, hm, hem⟩ := (hmpos.and hem).exists
    have hlim : Tendsto (fun n : ℕ => e m + K m / (n : ℝ)) atTop (𝓝 (e m)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (K m))
    filter_upwards [hlim.eventually_lt_const hem, eventually_gt_atTop 0] with n hn hnpos
    exact lt_of_le_of_lt (hb m hm n hnpos) hn

/-- The spatial average differs from the zero-coordinate displacement by the
two spatial boundary sums; `KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r2-terra-first`. -/
theorem spatial_average_boundary_pointwise
    {Ω : Type*} (H : ℕ → ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    |(∑ j ∈ Finset.range m, (H n j ω - H 0 j ω)) -
      (m : ℝ) * (H n 0 ω - H 0 0 ω)| ≤
    (∑ j ∈ Finset.range m, |H n j ω - H n 0 ω|) +
      ∑ j ∈ Finset.range m, |H 0 j ω - H 0 0 ω| := by
  -- Rearrange each displacement and apply the finite triangle inequality.
  have hid : (∑ j ∈ Finset.range m, (H n j ω - H 0 j ω)) -
      (m : ℝ) * (H n 0 ω - H 0 0 ω) =
      ∑ j ∈ Finset.range m, ((H n j ω - H n 0 ω) - (H 0 j ω - H 0 0 ω)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hid]
  calc
    _ ≤ ∑ j ∈ Finset.range m,
        |(H n j ω - H n 0 ω) - (H 0 j ω - H 0 0 ω)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m, (|H n j ω - H n 0 ω| +
        |H 0 j ω - H 0 0 ω|) :=
      Finset.sum_le_sum (fun j _ => abs_sub _ _)
    _ = _ := Finset.sum_add_distrib

/-- Pointwise time error is bounded by averaged unit errors and two spatial
boundary sums; `KM-PROVE-STATIONARY-SPATIAL-AVERAGE`, run `r2-terra-first`. -/
theorem spatial_average_pointwise_bound
    {Ω : Type*} (H : ℕ → ℕ → Ω → ℝ) (a : ℝ) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (ω : Ω) :
    |(H n 0 ω - H 0 0 ω) / (n : ℝ) - a| ≤
      (∑ k ∈ Finset.range n,
        |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
          (m : ℝ) - a|) / (n : ℝ) +
      ((∑ j ∈ Finset.range m, |H n j ω - H n 0 ω|) +
        ∑ j ∈ Finset.range m, |H 0 j ω - H 0 0 ω|) / ((n : ℝ) * (m : ℝ)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let S := ∑ j ∈ Finset.range m, (H n j ω - H 0 j ω)
  let A := ∑ k ∈ Finset.range n,
    ((∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) / (m : ℝ) - a)
  have htel : A = S / (m : ℝ) - (n : ℝ) * a := by
    dsimp [A, S]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, spatial_average_increment_telescope]
    simp
  have hid : (H n 0 ω - H 0 0 ω) / (n : ℝ) - a =
      A / (n : ℝ) - (S - (m : ℝ) * (H n 0 ω - H 0 0 ω)) /
        ((n : ℝ) * (m : ℝ)) := by
    rw [htel]
    field_simp
    ring
  rw [hid]
  calc
    _ ≤ |A / (n : ℝ)| + |(S - (m : ℝ) * (H n 0 ω - H 0 0 ω)) /
        ((n : ℝ) * (m : ℝ))| := abs_sub _ _
    _ = |A| / (n : ℝ) + |S - (m : ℝ) * (H n 0 ω - H 0 0 ω)| /
        ((n : ℝ) * (m : ℝ)) := by rw [abs_div, abs_div, abs_of_pos hn0, abs_of_pos (mul_pos hn0 hm0)]
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn0.le)
      (div_le_div_of_nonneg_right (spatial_average_boundary_pointwise H n m ω)
        (mul_nonneg hn0.le hm0.le))

/-- The finite-time L¹ error is controlled by the uniform spatial-average
error and the two spatial boundaries; `KM-PROVE-STATIONARY-SPATIAL-AVERAGE`,
run `r2-terra-first`. -/
theorem spatial_average_finite_error_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → ℕ → Ω → ℝ) (hH : ∀ n j, Integrable (H n j) μ)
    (C e : ℕ → ℝ) (a : ℝ)
    (hC : ∀ n j, (∫ ω, |H n j ω - H n 0 ω| ∂μ) ≤ C j)
    (he : ∀ m, 0 < m → ∀ k,
      (∫ ω, |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
        (m : ℝ) - a| ∂μ) ≤ e m)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∫ ω, |(H n 0 ω - H 0 0 ω) / (n : ℝ) - a| ∂μ) ≤
      e m + (2 / ((n : ℝ) * (m : ℝ))) * ∑ j ∈ Finset.range m, C j := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let T : Ω → ℝ := fun ω => ∑ k ∈ Finset.range n,
    |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) / (m : ℝ) - a|
  let B : ℕ → Ω → ℝ := fun l ω => ∑ j ∈ Finset.range m, |H l j ω - H l 0 ω|
  -- Integrate the time-error sum and the two boundary sums.
  have ht := spatial_average_increment_error_sum_bound μ H hH a e he n m hm
  have hb₁ := spatial_average_boundary_sum_bound μ H hH C hC n m
  have hb₀ := spatial_average_boundary_sum_bound μ H hH C hC 0 m
  have hi : Integrable (fun ω => T ω / (n : ℝ) +
      (B n ω + B 0 ω) / ((n : ℝ) * (m : ℝ))) μ :=
    (ht.1.div_const _).add ((hb₁.1.add hb₀.1).div_const _)
  have hi0 := (spatial_average_errors_integrable μ H hH a n m 0).2.1
  -- Integrate the pointwise comparison using its integrable majorant.
  have hpoint := integral_mono hi0 hi (fun ω => spatial_average_pointwise_bound H a n m hn hm ω)
  have hsum : (∫ ω, T ω / (n : ℝ) + (B n ω + B 0 ω) /
      ((n : ℝ) * (m : ℝ)) ∂μ) =
      (∫ ω, T ω ∂μ) / (n : ℝ) +
      ((∫ ω, B n ω ∂μ) + ∫ ω, B 0 ω ∂μ) / ((n : ℝ) * (m : ℝ)) := by
    rw [integral_add (f := fun ω => T ω / (n : ℝ))
      (g := fun ω => (B n ω + B 0 ω) / ((n : ℝ) * (m : ℝ)))
      (ht.1.div_const _) ((hb₁.1.add hb₀.1).div_const _),
      integral_div, integral_div, integral_add hb₁.1 hb₀.1]
  rw [hsum] at hpoint
  -- Apply the uniform bounds and simplify the positive denominators.
  have hbnd : (∫ ω, T ω ∂μ) / (n : ℝ) +
      ((∫ ω, B n ω ∂μ) + ∫ ω, B 0 ω ∂μ) / ((n : ℝ) * (m : ℝ)) ≤
      ((n : ℝ) * e m) / (n : ℝ) +
      ((∑ j ∈ Finset.range m, C j) + ∑ j ∈ Finset.range m, C j) /
        ((n : ℝ) * (m : ℝ)) :=
    add_le_add (div_le_div_of_nonneg_right ht.2 hn0.le)
      (div_le_div_of_nonneg_right (add_le_add hb₁.2 hb₀.2) (mul_nonneg hn0.le hm0.le))
  refine hpoint.trans (hbnd.trans ?_)
  field_simp
  ring_nf
  exact le_rfl

/-- Uniform spatial-average increment errors tending to zero imply L¹ time
growth at the zero coordinate; `KM-PROVE-STATIONARY-SPATIAL-AVERAGE`,
run `r2-terra-first`. -/
theorem spatial_average_time_growth_L1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : ℕ → ℕ → Ω → ℝ) (hH : ∀ n j, Integrable (H n j) μ)
    (C e : ℕ → ℝ) (a : ℝ)
    (hC : ∀ n j, (∫ ω, |H n j ω - H n 0 ω| ∂μ) ≤ C j)
    (he : ∀ m, 0 < m → ∀ k,
      (∫ ω, |(∑ j ∈ Finset.range m, (H (k + 1) j ω - H k j ω)) /
        (m : ℝ) - a| ∂μ) ≤ e m)
    (helim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ ω, |(H n 0 ω - H 0 0 ω) / (n : ℝ) - a| ∂μ)
      atTop (𝓝 0) := by
  -- Fix m, send n to infinity, and then use the convergence of e.
  apply tendsto_zero_of_spatial_average_bounds _ e
    (fun m => (2 / (m : ℝ)) * ∑ j ∈ Finset.range m, C j)
  · intro n
    exact integral_nonneg (fun ω => abs_nonneg _)
  · exact helim
  · intro m hm n hn
    have h := spatial_average_finite_error_bound μ H hH C e a hC he n m hn hm
    convert h using 1; ring

end KPZErgodicity

end
