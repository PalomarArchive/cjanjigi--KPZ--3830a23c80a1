module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.CountableGreenReadout
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The guarded physical Green ratio in `cor:what->w` and `eq:buslimhat`. -/
noncomputable def countableGreenRatio (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (n : ℕ) (a : CountableGreenReadout) : ℝ :=
  if h : -((n : ℚ) + 1) < q.1.1 ∧ -((n : ℚ) + 1) < q.2.1 then
    a ⟨((-((n : ℚ) + 1), lam * ((n : ℚ) + 1)), q.2), h.2⟩ /
      a ⟨((-((n : ℚ) + 1), lam * ((n : ℚ) + 1)), q.1), h.1⟩
  else 0

/-- The source time eventually precedes both endpoints in `eq:buslimhat`. -/
theorem countableGreenRatio_guard_eventually (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    ∀ᶠ n : ℕ in atTop, -((n : ℚ) + 1) < q.1.1 ∧ -((n : ℚ) + 1) < q.2.1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-q.1.1) (-q.2.1))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℚ) ≤ n := Nat.cast_le.mpr hn
  constructor <;> linarith [le_max_left (-q.1.1) (-q.2.1), le_max_right (-q.1.1) (-q.2.1)]

/-- Each ratio coordinate in `eq:buslimhat` is measurable. -/
theorem measurable_countableGreenRatio (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) (n : ℕ) :
    Measurable (countableGreenRatio lam q n) := by
  classical
  unfold countableGreenRatio
  split_ifs with h
  · exact (measurable_pi_apply _).div (measurable_pi_apply _)
  · exact measurable_const

/-- The finite-convergence set for the ratios in `eq:buslimhat` is measurable. -/
theorem measurableSet_countableGreenRatio_converges (lam : ℚ)
    (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    MeasurableSet {a : CountableGreenReadout | ∃ x : ℝ,
      Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 x)} :=
  measurableSet_exists_tendsto (measurable_countableGreenRatio lam q)

/-- The total limit readout for `cor:what->w`, zero when no finite limit exists. -/
noncomputable def countableGreenRatioLimit (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (a : CountableGreenReadout) : ℝ := by
  classical
  exact
  if h : ∃ x : ℝ, Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 x) then
    Classical.choose h else 0

/-- The total readout equals every finite ratio limit in `eq:buslimhat`. -/
theorem countableGreenRatioLimit_eq_of_tendsto (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ))
    (a : CountableGreenReadout) (x : ℝ)
    (hx : Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 x)) :
    countableGreenRatioLimit lam q a = x := by
  let h : ∃ y : ℝ, Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 y) := ⟨x, hx⟩
  unfold countableGreenRatioLimit
  rw [dite_eq_left h]
  exact tendsto_nhds_unique (Classical.choose_spec h) hx

/-- The total readout is zero outside the finite-convergence set in `cor:what->w`. -/
theorem countableGreenRatioLimit_eq_zero_of_not_converges (lam : ℚ)
    (q : (ℚ × ℚ) × (ℚ × ℚ)) (a : CountableGreenReadout)
    (h : ¬ ∃ x : ℝ, Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 x)) :
    countableGreenRatioLimit lam q a = 0 := by
  simp only [countableGreenRatioLimit, dite_eq_right h]

/-- The total limit readout in `cor:what->w` is measurable. -/
theorem measurable_countableGreenRatioLimit (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) :
    Measurable (countableGreenRatioLimit lam q) := by
  classical
  let S : Set CountableGreenReadout := {a | ∃ x : ℝ,
    Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 x)}
  -- Restrict each coordinate to the measurable convergence set.
  have hS : MeasurableSet S := measurableSet_countableGreenRatio_converges lam q
  apply measurable_of_tendsto_metrizable (f := fun n => S.indicator (countableGreenRatio lam q n)) (fun n =>
    (measurable_countableGreenRatio lam q n).indicator hS)
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : a ∈ S
  -- On the set, the restricted sequence tends to its unique finite limit.
  · obtain ⟨x, hx⟩ := (show ∃ x : ℝ,
      Tendsto (fun n => countableGreenRatio lam q n a) atTop (𝓝 x) from ha)
    rw [countableGreenRatioLimit_eq_of_tendsto lam q a x hx]
    simpa only [Set.indicator_of_mem ha] using hx
  -- Outside the set, every restricted coordinate and the total limit are zero.
  · rw [countableGreenRatioLimit_eq_zero_of_not_converges lam q a ha]
    simpa only [Set.indicator_of_notMem ha] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- The physical Green ratios in `eq:buslimhat` agree with the guarded readout eventually. -/
theorem countableGreenRatio_eventually_eq (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) (v : ℕ → ℝ)
    (hv : ∀ᶠ n : ℕ in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) (q.1.1 : ℝ) (q.1.2 : ℝ)
      (q.2.1 : ℝ) (q.2.2 : ℝ) (v n)) :
    ∀ᶠ n : ℕ in atTop, countableGreenRatio lam q n (countableGreenReadout z) = v n := by
  filter_upwards [hv, countableGreenRatio_guard_eventually q] with n hn hg
  obtain ⟨hrs, hrt, hpos, heq⟩ := hn
  -- The guarded coordinates unfold to the physical numerator and denominator.
  rw [countableGreenRatio, dite_eq_left hg, heq]
  simp only [countableGreenReadout, AppendixC.green, GreensCDRP.sheGreen,
    ContinuousMap.coe_mk, Rat.cast_neg, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_mul]

/-- A convergent point-source ratio gives the total readout in `cor:what->w`. -/
theorem countableGreenRatioLimit_eq_of_pointSource (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℚ) (q : (ℚ × ℚ) × (ℚ × ℚ)) (v : ℕ → ℝ) (x : ℝ)
    (hv : ∀ᶠ n : ℕ in atTop, is_point_source_ratio z (-((n : ℝ) + 1))
      ((lam : ℝ) * ((n : ℝ) + 1)) (q.1.1 : ℝ) (q.1.2 : ℝ)
      (q.2.1 : ℝ) (q.2.2 : ℝ) (v n))
    (hlim : Tendsto v atTop (𝓝 x)) :
    countableGreenRatioLimit lam q (countableGreenReadout z) = x := by
  apply countableGreenRatioLimit_eq_of_tendsto
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [countableGreenRatio_eventually_eq z lam q v hv] with n hn
  exact hn.symm

end KPZErgodicity
end
