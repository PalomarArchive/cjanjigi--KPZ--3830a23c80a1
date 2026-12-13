module

public import KPZErgodicity.Main.Shape.GreenShapeMesh
public import GreensCDRP.GaussianAdapters.HeatKernel

/-! Deterministic Gaussian estimates for `thm:Z-cont`, upper bound. -/

@[expose] public section

namespace KPZErgodicity

open Set

/-- The corner correction in the middle Gaussian cost (`aux0003`). -/
theorem green_upper_corner_identity (i j u w : ℝ) :
    (w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2 - (w - u) ^ 2 =
      -2 * (w - j) * (i + 1 - u) := by
  ring

/-- The middle-cost correction has absolute value at most two on each unit cell (`aux0003`). -/
theorem green_upper_corner_abs_le_two (i j u w : ℝ)
    (hu : u ∈ Icc i (i + 1)) (hw : w ∈ Icc j (j + 1)) :
    |(w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2 - (w - u) ^ 2| ≤ 2 := by
  -- Both factors in the corner correction lie in the closed unit interval.
  have hwj : w - j ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hw.1, by linarith only [hw.2]⟩
  have hiu : i + 1 - u ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hu.2, by linarith only [hu.1]⟩
  have hprod : 0 ≤ (w - j) * (i + 1 - u) := mul_nonneg hwj.1 hiu.1
  have hprod1 : (w - j) * (i + 1 - u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hwj.2 hiu.2 hiu.1 zero_le_one
  rw [green_upper_corner_identity, abs_of_nonpos (by nlinarith only [hprod])]
  linarith only [hprod1]

private theorem two_leg_cost {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (z v : ℝ) :
    (z + v) ^ 2 / (2 * (p + q)) ≤ z ^ 2 / (2 * p) + v ^ 2 / (2 * q) := by
  -- Completing the square proves the weighted displacement inequality.
  have hid : z ^ 2 / (2 * p) + v ^ 2 / (2 * q) -
      (z + v) ^ 2 / (2 * (p + q)) =
      (q * z - p * v) ^ 2 / (2 * p * q * (p + q)) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (q * z - p * v) ^ 2 / (2 * p * q * (p + q)) := by positivity
  linarith only [hid, hnonneg]

/-- The three positive time legs dominate the direct Gaussian cost (`aux0003`). -/
theorem green_upper_three_leg_cost (s a b t x y u w : ℝ)
    (hsa : s < a) (hab : a < b) (hbt : b < t) :
    (y - x) ^ 2 / (2 * (t - s)) ≤
      (y - w) ^ 2 / (2 * (t - b)) + (u - x) ^ 2 / (2 * (a - s)) +
        (w - u) ^ 2 / (2 * (b - a)) := by
  -- First combine x→u and u→w, then combine x→w and w→y.
  have hfirst := two_leg_cost (sub_pos.mpr hsa) (sub_pos.mpr hab) (u - x) (w - u)
  have hsecond := two_leg_cost (sub_pos.mpr (hsa.trans hab)) (sub_pos.mpr hbt)
    (w - x) (y - w)
  rw [show a - s + (b - a) = b - s by ring,
    show u - x + (w - u) = w - x by ring] at hfirst
  rw [show b - s + (t - b) = t - s by ring,
    show w - x + (y - w) = y - x by ring] at hsecond
  linarith only [hfirst, hsecond]

/-- Affine interpolation attains the direct Gaussian cost (`aux0003`). -/
theorem green_upper_three_leg_cost_affine (s a b t x y : ℝ)
    (hsa : s < a) (hab : a < b) (hbt : b < t) :
    let u := x + (a - s) * (y - x) / (t - s)
    let w := x + (b - s) * (y - x) / (t - s)
    (y - w) ^ 2 / (2 * (t - b)) + (u - x) ^ 2 / (2 * (a - s)) +
      (w - u) ^ 2 / (2 * (b - a)) = (y - x) ^ 2 / (2 * (t - s)) := by
  have hst : t - s ≠ 0 := (sub_pos.mpr ((hsa.trans hab).trans hbt)).ne'
  have hleft : a - s ≠ 0 := (sub_pos.mpr hsa).ne'
  have hmiddle : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hright : t - b ≠ 0 := (sub_pos.mpr hbt).ne'
  -- At the affine points each displacement is its time length times a shared velocity.
  dsimp only
  field_simp
  ring

private theorem connector_normalization {p q : ℝ}
    (hp : 1 / 4 ≤ p) (hq : 1 / 4 ≤ q) :
    Real.pi / 2 ≤ Real.sqrt (2 * Real.pi * p) * Real.sqrt (2 * Real.pi * q) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hq]
  -- Each short connector has duration at least one quarter.
  have hprod : (1 / 4 : ℝ) * (1 / 4) ≤ p * q :=
    mul_le_mul hp hq (by norm_num) hp0.le
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hscale := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
  nlinarith only [hscale]

/-- The exact deterministic integrand bound on quarter-mesh time gaps (`aux0003`). -/
theorem green_upper_integrand_heat (s a b t x y i j u w : ℝ)
    (hs : a - s ∈ Icc (1 / 4) (1 / 2))
    (ht : t - b ∈ Icc (1 / 4) (1 / 2)) (hmid : 1 / 4 ≤ b - a)
    (hu : u ∈ Icc i (i + 1)) (hw : w ∈ Icc j (j + 1)) :
    GreensCDRP.heat (t - b) (y - w) * GreensCDRP.heat (a - s) (u - x) *
      Real.exp (-((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) /
        (2 * (b - a))) ≤
      (2 / Real.pi) * Real.exp (4 - (y - x) ^ 2 / (2 * (t - s))) := by
  have hsa : s < a := by linarith only [hs.1]
  have hab : a < b := by linarith only [hmid]
  have hbt : b < t := by linarith only [ht.1]
  have hd : 0 < 2 * (b - a) := by linarith only [hmid]
  -- The bounded corner error costs at most four in the exponent, including b-a=1/4.
  have herr := (abs_le.mp (green_upper_corner_abs_le_two i j u w hu hw)).1
  have hcorrection : -4 ≤
      ((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2 - (w - u) ^ 2) /
        (2 * (b - a)) := by
    apply (le_div_iff₀ hd).mpr
    linarith only [herr, hmid]
  have hcost := green_upper_three_leg_cost s a b t x y u w hsa hab hbt
  have hexponent : -(y - w) ^ 2 / (2 * (t - b)) +
      -(u - x) ^ 2 / (2 * (a - s)) +
      -((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a)) ≤
      4 - (y - x) ^ 2 / (2 * (t - s)) := by
    rw [sub_div] at hcorrection
    simp only [neg_div]
    linarith only [hcorrection, hcost]
  -- Use the existing heat normalization and combine the three exponentials.
  have hroot := connector_normalization ht.1 hs.1
  calc
    _ = Real.exp (-(y - w) ^ 2 / (2 * (t - b)) +
          -(u - x) ^ 2 / (2 * (a - s)) +
          -((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a))) /
        (Real.sqrt (2 * Real.pi * (t - b)) *
          Real.sqrt (2 * Real.pi * (a - s))) := by
      rw [GreensCDRP.HeatKernel.heat_eq_of_pos (sub_pos.mpr hbt),
        GreensCDRP.HeatKernel.heat_eq_of_pos (sub_pos.mpr hsa), Real.exp_add,
        Real.exp_add]
      ring
    _ ≤ Real.exp (4 - (y - x) ^ 2 / (2 * (t - s))) / (Real.pi / 2) :=
      div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hexponent)
        (by positivity) hroot
    _ = _ := by ring

/-- The integrand estimate with the exact inward quarter-time choices (`aux638`, `aux0003`). -/
theorem green_upper_mesh_integrand_heat (s x t y i j u w : ℝ) (hst : 1 < t - s)
    (hu : u ∈ Icc i (i + 1)) (hw : w ∈ Icc j (j + 1)) :
    let k := ⌈4 * s⌉ + 1
    let l := ⌊4 * t⌋ - 1
    GreensCDRP.heat (t - (l : ℝ) / 4) (y - w) *
      GreensCDRP.heat ((k : ℝ) / 4 - s) (u - x) *
      Real.exp (-2 * ((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) /
        ((l : ℝ) - (k : ℝ))) ≤
      (2 / Real.pi) * Real.exp (4 - (y - x) ^ 2 / (2 * (t - s))) := by
  obtain ⟨_, _, hs, ht, _, _, hmid, _⟩ := green_upper_time_rounding 1 s t hst
  have hbound := green_upper_integrand_heat s _ _ t x y i j u w hs ht hmid.2 hu hw
  dsimp only
  have hden : 2 * ((↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4 -
      (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4) =
      ((↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) - (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ)) / 2 := by ring
  rw [hden, div_div_eq_mul_div] at hbound
  convert hbound using 1
  congr 2
  ring

end KPZErgodicity

end
