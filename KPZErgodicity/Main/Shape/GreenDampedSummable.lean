module

public import KPZErgodicity.Main.Shape.GreenShortGap
public import KPZErgodicity.Main.Shape.GreenShortGapRatio
public import KPZErgodicity.Main.Shape.GreenShapeUpperIntegral

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- `green-upper-damped-series`: the bounded-duration expanding-box estimate
`green_short_gap_log_eventually_lt` yields a simultaneous linear bound in both
spatial coordinates. See `KM-PROVE-GREEN-UPPER-SERIES/prompt-prover.md`. -/
theorem green_short_gap_log_linear_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ η : ℝ, 0 < η →
      ∃ K : ℝ, ∀ (d u t y : ℝ) (hdt : d ≤ t), t - d ≤ 1 →
        |Real.log (Z ω (⟨(d, u, t, y), hdt⟩, 1))| <
          η * (K + |d| + |t| + |u| + |y|) := by
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlog 1 (by norm_num) η hη)
  refine ⟨(N : ℝ) + 2, fun d u t y hdt hgap => ?_⟩
  -- Enlarge the box to contain both times and both spatial coordinates.
  let R : ℝ := (N : ℝ) + |d| + |t| + |u| + |y|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let n : ℕ+ := ⟨Nat.ceil R + 1, by omega⟩
  have hnlo : R ≤ (n : ℝ) := by
    have hc := Nat.le_ceil R
    dsimp [n]
    push_cast
    linarith
  have hnhi : (n : ℝ) < R + 2 := by
    have hc := Nat.ceil_lt_add_one hR
    dsimp [n]
    push_cast
    linarith
  have hNle : N ≤ n := by
    have hnreal : (N : ℝ) ≤ (n : ℝ) := by
      dsimp [R] at hnlo
      have := abs_nonneg d
      have := abs_nonneg t
      have := abs_nonneg u
      have := abs_nonneg y
      linarith
    exact_mod_cast hnreal
  have hd : |d| ≤ (n : ℝ) := by dsimp [R] at hnlo; have := abs_nonneg t; have := abs_nonneg u; have := abs_nonneg y; have : (0 : ℝ) ≤ N := (by positivity); linarith
  have ht : |t| ≤ (n : ℝ) := by dsimp [R] at hnlo; have := abs_nonneg d; have := abs_nonneg u; have := abs_nonneg y; have : (0 : ℝ) ≤ N := (by positivity); linarith
  have hu : |u| ≤ (n : ℝ) := by dsimp [R] at hnlo; have := abs_nonneg d; have := abs_nonneg t; have := abs_nonneg y; have : (0 : ℝ) ≤ N := (by positivity); linarith
  have hy : |y| ≤ (n : ℝ) := by dsimp [R] at hnlo; have := abs_nonneg d; have := abs_nonneg t; have := abs_nonneg u; have : (0 : ℝ) ≤ N := (by positivity); linarith
  let p : ↥(greenExpandingBox 1 n) := ⟨⟨(d, u, t, y), hdt⟩, by
    change d ≤ t ∧ d ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      t ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      u ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      y ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ))
    simp only [one_mul, Set.mem_Icc]
    exact ⟨hdt, abs_le.mp hd, abs_le.mp ht, abs_le.mp hu, abs_le.mp hy⟩⟩
  have hb := hN n hNle p hgap
  have hbound : (n : ℝ) < (N : ℝ) + 2 + |d| + |t| + |u| + |y| := by
    dsimp [R] at hnhi
    linarith
  exact hb.trans (mul_lt_mul_of_pos_left hbound hη)


-- The quadratic part of the heat logarithm cancels the normalization in E.
private theorem green_damped_log_heat (a x : ℝ) (ha : 0 < a) :
    Real.log (GreensCDRP.heat a x) =
      -Real.log (Real.sqrt (2 * Real.pi * a)) - x ^ 2 / (2 * a) := by
  have hs : 0 < Real.sqrt (2 * Real.pi * a) := Real.sqrt_pos.2 (by positivity)
  rw [GreensCDRP.heat]
  simp only [Set.indicator_of_mem (show a ∈ Set.Ioi (0 : ℝ) from ha), mul_one,
    Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  ring

/-- `green-upper-damped-series`: for durations at most one, the exponent in
that series differs from the normalized logarithm by a time-only constant.
The simultaneous spatial estimate follows from `green_short_gap_log_linear_bound`;
see `KM-PROVE-GREEN-UPPER-SERIES/prompt-prover.md`. -/
theorem green_damped_exponent_linear_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ η : ℝ, 0 < η →
      ∃ K : ℝ, ∀ (a p b q α : ℝ) (hab : a < b), b - a ≤ 1 →
        |(Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) - α * (b-a) +
          (q-p)^2 / (2*(b-a))) + Real.log (Real.sqrt (2*Real.pi*(b-a))) +
          α * (b-a)| < η * (K + |a| + |b| + |p| + |q|) := by
  filter_upwards [green_short_gap_log_linear_bound P W hW Z hZ] with ω hω
  obtain ⟨hz, hbound⟩ := hω
  refine ⟨hz, fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := hbound η hη
  refine ⟨K, fun a p b q α hab hgap => ?_⟩
  have hp : 0 < GreensCDRP.heat (b-a) (q-p) :=
    GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _
  have hzpos : 0 < GreensCDRP.normalizedGreen (Z ω) 1 a p b q hab.le :=
    hz ⟨(a, p, b, q), hab.le⟩
  have heq : Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) =
      -Real.log (Real.sqrt (2 * Real.pi * (b-a))) - (q-p)^2 / (2*(b-a)) +
        Real.log (Z ω (⟨(a, p, b, q), hab.le⟩, 1)) := by
    rw [GreensCDRP.greenFunction, Real.log_mul hp.ne' hzpos.ne',
      green_damped_log_heat _ _ (sub_pos.mpr hab)]
    rfl
  rw [heq]
  have h := hK a p b q hab.le hgap
  convert h using 1
  congr 1
  ring


/-- `green-upper-damped-series`: the two integrals in the damped weight are
finite and the weight is nonnegative, simultaneously for all admissible
parameters. This uses `green_upper_cell_integral_bound_ae`; the bounded-duration
series specification is in `KM-PROVE-GREEN-UPPER-SERIES/prompt-prover.md`. -/
theorem green_damped_weight_integrable_nonneg_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Set.Icc (1/4) (1/2) → t - b ∈ Set.Icc (1/4) (1/2) →
      1/4 ≤ b - a → b - a ≤ 1 → ∀ (hab : a < b) (ij : ℤ × ℤ),
      let i : ℝ := ij.1
      let j : ℝ := ij.2
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b-a) + (q-p)^2 / (2*(b-a))
      IntegrableOn (fun u => Real.exp (E u j)) (Set.Icc i (i+1)) ∧
      IntegrableOn (fun w => Real.exp (E (i+1) w)) (Set.Icc j (j+1)) ∧
      0 ≤ (2 / Real.pi) * Real.exp (9 - (y-x)^2 / (4*(t-s)) + α*(b-a) -
        E (i+1) j - ((i-x)^2 + (j-y)^2)/4) *
        (∫ u in Set.Icc i (i+1), Real.exp (E u j)) *
        (∫ w in Set.Icc j (j+1), Real.exp (E (i+1) w)) := by
  filter_upwards [green_upper_cell_integral_bound_ae P W hW Z hZ] with ω hω
  intro s a b t x y α hs ht hm _hgap hab ij
  dsimp only
  obtain ⟨_, h1, h2, _⟩ := hω s a b t x y (ij.1 : ℝ) (ij.2 : ℝ) α hs ht hm hab
  refine ⟨h1, h2, ?_⟩
  have hi : 0 ≤ ∫ u in Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1),
      Real.exp (Real.log (GreensCDRP.greenFunction (Z ω) 1 a u b (ij.2 : ℝ) hab) -
        α * (b-a) + ((ij.2 : ℝ)-u)^2 / (2*(b-a))) :=
    integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hj : 0 ≤ ∫ w in Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1),
      Real.exp (Real.log (GreensCDRP.greenFunction (Z ω) 1 a ((ij.1 : ℝ)+1) b w hab) -
        α * (b-a) + (w-((ij.1 : ℝ)+1))^2 / (2*(b-a))) :=
    integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
  positivity


-- A geometric product dominates the remaining quadratic spatial decay.
private theorem green_damped_exp_int_summable :
    Summable (fun i : ℤ => Real.exp (-|(i : ℝ)|)) := by
  apply Summable.of_nat_of_neg
  · simpa using
      Real.summable_exp_neg_nat
  · simpa using Real.summable_exp_neg_nat

private theorem green_damped_complete_square (x z : ℝ) :
    4 * |z| - (z-x)^2 / 4 ≤ 16 + 4 * |x| := by
  have h := abs_add_le (z-x) x
  have hsq := sq_nonneg (|z-x| - 8)
  have heq : |z-x|^2 = (z-x)^2 := sq_abs _
  have : |z| ≤ |z-x| + |x| := by simpa only [sub_add_cancel] using h
  nlinarith

/-- `green-upper-damped-series`: a geometric product bounds the Gaussian
spatial factor. This deterministic step uses `Real.summable_exp_neg_nat` and
`Summable.mul_of_nonneg`; see `KM-PROVE-GREEN-UPPER-SERIES/prompt-prover.md`. -/
theorem green_damped_gaussian_summable (x y : ℝ) :
    Summable (fun ij : ℤ × ℤ =>
      Real.exp (3 * |(ij.1 : ℝ)| + 3 * |(ij.2 : ℝ)| -
        (((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2) / 4)) := by
  have hp := green_damped_exp_int_summable.mul_of_nonneg green_damped_exp_int_summable
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  apply Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) _
    (hp.mul_left (Real.exp (32 + 4 * |x| + 4 * |y|)))
  intro ij
  have hx := green_damped_complete_square x (ij.1 : ℝ)
  have hy := green_damped_complete_square y (ij.2 : ℝ)
  calc
    Real.exp (3 * |(ij.1 : ℝ)| + 3 * |(ij.2 : ℝ)| -
        (((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2) / 4) ≤
      Real.exp ((32 + 4 * |x| + 4 * |y|) +
        (-(|(ij.1 : ℝ)|) + -(|(ij.2 : ℝ)|))) := by
          apply Real.exp_le_exp.mpr
          linarith
    _ = Real.exp (32 + 4 * |x| + 4 * |y|) *
        (Real.exp (-|(ij.1 : ℝ)|) * Real.exp (-|(ij.2 : ℝ)|)) := by
          rw [Real.exp_add (32 + 4 * |x| + 4 * |y|), Real.exp_add (-|(ij.1 : ℝ)|)]

/-- `green-upper-damped-series`: for each fixed short duration and tilt, the
exact exponent grows at most linearly in the two spatial coordinates. The
common event comes from `green_damped_exponent_linear_bound`; see
`KM-PROVE-GREEN-UPPER-SERIES/prompt-prover.md`. -/
theorem green_damped_exponent_fixed_linear_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (a b α : ℝ) (hab : a < b), b - a ≤ 1 →
      ∃ A : ℝ, ∀ p q : ℝ,
        |Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) - α*(b-a) +
          (q-p)^2 / (2*(b-a))| ≤ A + |p| + |q| := by
  filter_upwards [green_damped_exponent_linear_bound P W hW Z hZ] with ω hω
  obtain ⟨_, hbound⟩ := hω
  obtain ⟨K, hK⟩ := hbound 1 (by norm_num)
  intro a b α hab hgap
  let C : ℝ := Real.log (Real.sqrt (2*Real.pi*(b-a))) + α*(b-a)
  refine ⟨K + |a| + |b| + |C|, fun p q => ?_⟩
  let E : ℝ := Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) - α*(b-a) +
    (q-p)^2 / (2*(b-a))
  have h := hK a p b q α hab hgap
  have hh : |E + C| < K + |a| + |b| + |p| + |q| := by
    dsimp [E, C]
    simpa only [one_mul, add_assoc] using h
  have ht : |E| ≤ |E + C| + |C| := by
    have htriangle := abs_add_le (E + C) (-C)
    simpa only [add_neg_cancel_right, abs_neg] using htriangle
  dsimp only [E] at ht
  linarith

-- Integrating a uniform bound over a unit cell preserves that bound.
private theorem green_damped_unit_integral_le (f : ℝ → ℝ) (i M : ℝ)
    (hf : IntegrableOn f (Set.Icc i (i+1)))
    (hbound : ∀ u ∈ Set.Icc i (i+1), f u ≤ M) :
    (∫ u in Set.Icc i (i+1), f u) ≤ M := by
  have hfinite : volume (Set.Icc i (i+1)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have h := setIntegral_mono_on hf (integrableOn_const hfinite) measurableSet_Icc hbound
  have hmeasure : volume.real (Set.Icc i (i+1)) = 1 := by
    rw [measureReal_def, Real.volume_Icc]
    simp only [add_sub_cancel_left, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1)]
  rw [setIntegral_const, hmeasure, one_smul] at h
  exact h

/-- `green-upper-damped-series`: the exact damped weights are summable, with
both slice integrals integrable and all weights nonnegative on one common event.
The restriction `b-a ≤ 1` permits `green_damped_exponent_fixed_linear_bound_ae`;
comparison uses `green_damped_gaussian_summable` and integrability uses
`green_damped_weight_integrable_nonneg_ae`. See the approved run record
`KM-PROVE-GREEN-UPPER-SERIES/prompt-prover.md`. -/
theorem green_damped_series_summable_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Set.Icc (1/4) (1/2) → t - b ∈ Set.Icc (1/4) (1/2) →
      1/4 ≤ b - a → b - a ≤ 1 → ∀ (hab : a < b),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b-a) + (q-p)^2 / (2*(b-a))
      let D := fun ij : ℤ × ℤ =>
        (2 / Real.pi) * Real.exp (9 - (y-x)^2 / (4*(t-s)) + α*(b-a) -
          E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
          (((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2)/4) *
          (∫ u in Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))
      Summable D ∧ ∀ ij : ℤ × ℤ,
        IntegrableOn (fun u => Real.exp (E u (ij.2 : ℝ)))
          (Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1)) ∧
        IntegrableOn (fun w => Real.exp (E ((ij.1 : ℝ)+1) w))
          (Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1)) ∧ 0 ≤ D ij := by
  filter_upwards [green_damped_exponent_fixed_linear_bound_ae P W hW Z hZ,
    green_damped_weight_integrable_nonneg_ae P W hW Z hZ] with ω hg hi
  intro s a b t x y α hs ht hm hgap hab
  dsimp only
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b-a) + (q-p)^2 / (2*(b-a))
  have hint := hi s a b t x y α hs ht hm hgap hab
  obtain ⟨A, hA⟩ := hg a b α hab hgap
  change ∀ p q, |E p q| ≤ A + |p| + |q| at hA
  refine ⟨?_, hint⟩
  -- Unit offsets in each slice and in the corner cost only a fixed constant.
  have hoff (i u : ℝ) (hu : u ∈ Set.Icc i (i+1)) : |u| ≤ |i| + 1 := by
    have hh : |u-i| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hh' := abs_add_le (u-i) i
    rw [sub_add_cancel] at hh'
    linarith
  let C := 9 - (y-x)^2 / (4*(t-s)) + α*(b-a)
  apply Summable.of_nonneg_of_le (fun ij => (hint ij).2.2) _
    ((green_damped_gaussian_summable x y).mul_left
      ((2 / Real.pi) * Real.exp (C + 3*A + 4)))
  intro ij
  let i : ℝ := ij.1
  let j : ℝ := ij.2
  have ho : |i+1| ≤ |i| + 1 := by
    simpa only [abs_one] using abs_add_le i 1
  have hcorner : -E (i+1) j ≤ A + |i| + |j| + 1 := by
    have hh := (abs_le.mp (hA (i+1) j)).1
    linarith
  have hslice1 : (∫ u in Set.Icc i (i+1), Real.exp (E u j)) ≤
      Real.exp (A + |i| + |j| + 1) := by
    apply green_damped_unit_integral_le _ _ _ (hint ij).1
    intro u hu
    apply Real.exp_le_exp.mpr
    have hh := (abs_le.mp (hA u j)).2
    have hh' := hoff i u hu
    linarith
  have hslice2 : (∫ w in Set.Icc j (j+1), Real.exp (E (i+1) w)) ≤
      Real.exp (A + |i| + |j| + 2) := by
    apply green_damped_unit_integral_le _ _ _ (hint ij).2.1
    intro w hw
    apply Real.exp_le_exp.mpr
    have hh := (abs_le.mp (hA (i+1) w)).2
    have hh' := hoff j w hw
    linarith
  have hn1 : 0 ≤ ∫ u in Set.Icc i (i+1), Real.exp (E u j) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  have hn2 : 0 ≤ ∫ w in Set.Icc j (j+1), Real.exp (E (i+1) w) :=
    integral_nonneg (fun _ => Real.exp_nonneg _)
  have hc : (2 / Real.pi) * Real.exp (C - E (i+1) j - ((i-x)^2+(j-y)^2)/4) ≤
      (2 / Real.pi) * Real.exp (C + (A+|i|+|j|+1) - ((i-x)^2+(j-y)^2)/4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  -- Multiply the slice bounds, then compare with the summable Gaussian product.
  change (2 / Real.pi) * Real.exp (C - E (i+1) j - ((i-x)^2+(j-y)^2)/4) * _ * _ ≤ _
  calc
    _ ≤ ((2 / Real.pi) * Real.exp (C + (A+|i|+|j|+1) - ((i-x)^2+(j-y)^2)/4)) *
        Real.exp (A+|i|+|j|+1) * Real.exp (A+|i|+|j|+2) := by
      exact mul_le_mul (mul_le_mul hc hslice1 hn1 (by positivity)) hslice2 hn2 (by positivity)
    _ = _ := by
      dsimp only [i, j]
      rw [mul_assoc (2 / Real.pi), ← Real.exp_add, mul_assoc (2 / Real.pi),
        ← Real.exp_add, mul_assoc (2 / Real.pi), ← Real.exp_add]
      congr 2
      ring

end KPZErgodicity
