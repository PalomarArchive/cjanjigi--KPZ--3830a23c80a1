module

public import KPZErgodicity.Main.Shape.GreenShapeMesh
public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Deterministic Gaussian estimates for `thm:Z-cont`, lower bound. -/

@[expose] public section

namespace KPZErgodicity

open Set Filter MeasureTheory
open scoped Topology

private theorem cell_displacement {a r x u : ℝ}
    (hx : x ∈ Icc a (a + r)) (hu : u ∈ Icc a (a + r)) : |u - x| ≤ r := by
  exact abs_le.mpr ⟨by linarith only [hx.2, hu.1], by linarith only [hu.2, hx.1]⟩

private theorem short_heat_product {n a b z v : ℝ} (hn : 0 < n)
    (ha : a ∈ Icc (1 / n ^ 2) (2 / n ^ 2))
    (hb : b ∈ Icc (1 / n ^ 2) (2 / n ^ 2))
    (hz : |z| ≤ 1 / n) (hv : |v| ≤ 1 / n) :
    n ^ 2 / (4 * Real.pi * Real.exp 1) ≤ GreensCDRP.heat a z * GreensCDRP.heat b v := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  -- Each connector contributes at worst one half to the Gaussian exponent.
  have hexponent {q d : ℝ} (hd : 0 < d) (hdlo : 1 / n ^ 2 ≤ d)
      (hq : |q| ≤ 1 / n) : -(1 / 2 : ℝ) ≤ -(q ^ 2) / (2 * d) := by
    have hsq : q ^ 2 ≤ 1 / n ^ 2 := by
      calc
        q ^ 2 = |q| ^ 2 := (sq_abs q).symm
        _ ≤ (1 / n) ^ 2 := (sq_le_sq₀ (abs_nonneg q) (by positivity)).mpr hq
        _ = 1 / n ^ 2 := by ring
    apply (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
    linarith only [hsq, hdlo]
  have he : Real.exp (-1) ≤ Real.exp (-(z ^ 2) / (2 * a) + -(v ^ 2) / (2 * b)) :=
    Real.exp_le_exp.mpr (by linarith only [hexponent ha0 ha.1 hz, hexponent hb0 hb.1 hv])
  -- The two normalization denominators multiply to at most 4π/n².
  have hprod : a * b ≤ (2 / n ^ 2) * (2 / n ^ 2) :=
    mul_le_mul ha.2 hb.2 hb0.le (by positivity)
  have hroot : Real.sqrt (2 * Real.pi * a) * Real.sqrt (2 * Real.pi * b) ≤
      4 * Real.pi / n ^ 2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
    convert hm using 1 <;> ring
  have hroot0 : 0 < Real.sqrt (2 * Real.pi * a) * Real.sqrt (2 * Real.pi * b) := by
    positivity
  calc
    n ^ 2 / (4 * Real.pi * Real.exp 1) = Real.exp (-1) / (4 * Real.pi / n ^ 2) := by
      rw [Real.exp_neg]
      field_simp
    _ ≤ Real.exp (-(z ^ 2) / (2 * a) + -(v ^ 2) / (2 * b)) /
        (Real.sqrt (2 * Real.pi * a) * Real.sqrt (2 * Real.pi * b)) :=
      div_le_div₀ (Real.exp_pos _).le he hroot0 hroot
    _ = GreensCDRP.heat a z * GreensCDRP.heat b v := by
      rw [GreensCDRP.HeatKernel.heat_eq_of_pos ha0,
        GreensCDRP.HeatKernel.heat_eq_of_pos hb0, Real.exp_add]
      ring

/-- The two short heat kernels have the printed product lower bound (`aux569`). -/
theorem green_lower_connector_heat (n : ℕ+) (s x t y u w : ℝ)
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2)
    (hu : u ∈ Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)))
    (hw : w ∈ Icc ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ))) :
    let s' := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let t' := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    (n : ℝ) ^ 2 / (4 * Real.pi * Real.exp 1) ≤
      GreensCDRP.heat (t - t') (y - w) * GreensCDRP.heat (s' - s) (u - x) := by
  obtain ⟨_, _, hs, ht, _, _⟩ := green_lower_time_rounding n s t hst hn8
  obtain ⟨_, _, hxcell, hycell⟩ := green_lower_spatial_cells n x y
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  exact short_heat_product hn ht hs (by rw [abs_sub_comm]; exact cell_displacement hycell hw)
    (cell_displacement hxcell hu)

/-- The connector prefactor exceeds one for all sufficiently large meshes (`aux569`). -/
theorem green_lower_connector_prefactor_eventually :
    ∀ᶠ n : ℕ+ in atTop, 1 ≤ (n : ℝ) ^ 2 / (4 * Real.pi * Real.exp 1) := by
  have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (4 * Real.pi * Real.exp 1))] with n hnlarge
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  apply (le_div_iff₀ (by positivity : 0 < 4 * Real.pi * Real.exp 1)).mpr
  nlinarith only [hnlarge, hn1]

/-- Uniformly on the actual cells, the connector product eventually exceeds one (`aux569`). -/
theorem green_lower_connector_heat_eventually_one :
    ∀ᶠ n : ℕ+ in atTop, ∀ s x t y u w : ℝ, 1 < t - s →
      u ∈ Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
        ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)) →
      w ∈ Icc ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ))
        ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)) →
      let s' := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
      let t' := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
      1 ≤ GreensCDRP.heat (t - t') (y - w) * GreensCDRP.heat (s' - s) (u - x) := by
  have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  filter_upwards [green_lower_connector_prefactor_eventually,
    hn.eventually (eventually_ge_atTop (8 : ℝ))] with n hpre hnlarge
  intro s x t y u w hst hu hw
  have hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnlarge]
  exact hpre.trans (green_lower_connector_heat n s x t y u w hst hn8 hu hw)

private theorem quadratic_cost {C n s t s' t' x y x' y' u w : ℝ}
    (hC : 0 < C) (hn : 1 ≤ n)
    (hx : x ∈ Icc (-C * n) (C * n)) (hy : y ∈ Icc (-C * n) (C * n))
    (hxcell : x ∈ Icc x' (x' + 1 / n)) (hycell : y ∈ Icc y' (y' + 1 / n))
    (hu : u ∈ Icc x' (x' + 1 / n)) (hw : w ∈ Icc y' (y' + 1 / n))
    (hst : 1 < t - s) (hmid : 1 / 2 ≤ t' - s')
    (hs : s' - s ∈ Icc (1 / n ^ 2) (2 / n ^ 2))
    (ht : t - t' ∈ Icc (1 / n ^ 2) (2 / n ^ 2)) :
    ((w - x') ^ 2 + (y' - u) ^ 2 - (y' - x') ^ 2) / (2 * (t' - s')) ≤
      10 + 8 * C + 16 * C ^ 2 + (y - x) ^ 2 / (2 * (t - s)) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hr : 0 ≤ 1 / n := by positivity
  have hr1 : 1 / n ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith only [hn])
  have hg : 0 < t - s := by linarith only [hst]
  have hh : 0 < t' - s' := by linarith only [hmid]
  -- The two cell errors give the cross term in the printed expansion.
  have hux := cell_displacement hxcell hu
  have hwy := cell_displacement hycell hw
  have hD : |y - x| ≤ 2 * C * n := abs_le.mpr
    ⟨by linarith only [hy.1, hx.2], by linarith only [hy.2, hx.1]⟩
  have herr : |w - u - y + x| ≤ 2 / n := by
    calc
      |w - u - y + x| = |(w - y) - (u - x)| := by congr 1; ring
      _ ≤ |w - y| + |u - x| := abs_sub _ _
      _ ≤ 1 / n + 1 / n := add_le_add hwy hux
      _ = 2 / n := by ring
  have herr' : |w - u - y + x| ≤ 2 * (1 / n) := by convert herr using 1; ring
  have hsum : |w - u + y - x| ≤ 4 * (C * n + 1) := by
    calc
      |w - u + y - x| = |(w - u - y + x) + 2 * (y - x)| := by congr 1; ring
      _ ≤ |w - u - y + x| + |2 * (y - x)| := abs_add_le _ _
      _ ≤ 4 * (C * n + 1) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [herr', hD, hr1]
  have hcross : (w - u + y - x) * (w - u - y + x) ≤ 8 * (C * n + 1) / n := by
    calc
      _ ≤ |w - u + y - x| * |w - u - y + x| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ (4 * (C * n + 1)) * (2 / n) :=
        mul_le_mul hsum herr (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcell : (u - x') * (w - y') ≤ (1 / n) ^ 2 := by
    simpa only [pow_two] using mul_le_mul
      (show u - x' ≤ 1 / n by linarith only [hu.2])
      (show w - y' ≤ 1 / n by linarith only [hw.2])
      (sub_nonneg.mpr hw.1) hr
  have hexpand : (w - x') ^ 2 + (y' - u) ^ 2 - (y' - x') ^ 2 =
      2 * (u - x') * (w - y') +
        (w - u + y - x) * (w - u - y + x) + (y - x) ^ 2 := by ring
  have herror : 2 * (u - x') * (w - y') +
      (w - u + y - x) * (w - u - y + x) ≤ 10 + 8 * C := by
    have hr2 : (1 / n) ^ 2 ≤ 1 := by nlinarith only [hr, hr1]
    have hcancel : 8 * (C * n + 1) / n = 8 * C + 8 * (1 / n) := by field_simp
    rw [hcancel] at hcross
    nlinarith only [hcell, hcross, hr2, hr1]
  have hfirst : ((w - x') ^ 2 + (y' - u) ^ 2 - (y' - x') ^ 2) /
      (2 * (t' - s')) ≤ 10 + 8 * C + (y - x) ^ 2 / (2 * (t' - s')) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (t' - s'))).mpr
    rw [hexpand, add_mul, div_mul_cancel₀ _ (by positivity : 2 * (t' - s') ≠ 0)]
    have hscale := mul_le_mul_of_nonneg_left
      (show 1 ≤ 2 * (t' - s') by linarith only [hmid])
      (show 0 ≤ 10 + 8 * C by positivity)
    nlinarith only [herror, hscale]
  -- Compare the gaps by their exact reciprocal difference.
  have hgap0 : 0 ≤ (t - s) - (t' - s') := by
    have hp : 0 < 1 / n ^ 2 := by positivity
    linarith only [hs.1, ht.1, hp]
  have hgap : (t - s) - (t' - s') ≤ 4 / n ^ 2 := by
    linarith only [hs.2, ht.2, show 4 / n ^ 2 = 2 / n ^ 2 + 2 / n ^ 2 by ring]
  have hDsq : (y - x) ^ 2 ≤ 4 * C ^ 2 * n ^ 2 := by
    calc
      (y - x) ^ 2 = |y - x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * C * n) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hD
      _ = _ := by ring
  have hnum : (y - x) ^ 2 * ((t - s) - (t' - s')) ≤ 16 * C ^ 2 := by
    calc
      _ ≤ (4 * C ^ 2 * n ^ 2) * (4 / n ^ 2) :=
        mul_le_mul hDsq hgap hgap0 (by positivity)
      _ = _ := by field_simp; ring
  have hden : 1 ≤ 2 * (t - s) * (t' - s') := by
    nlinarith only [mul_le_mul (le_of_lt hst) hmid (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ t - s)]
  have hrecip : 1 / (2 * (t' - s')) - 1 / (2 * (t - s)) =
      ((t - s) - (t' - s')) / (2 * (t - s) * (t' - s')) := by field_simp
  have hcorrection : (y - x) ^ 2 / (2 * (t' - s')) -
      (y - x) ^ 2 / (2 * (t - s)) ≤ 16 * C ^ 2 := by
    calc
      _ = (y - x) ^ 2 * (1 / (2 * (t' - s')) - 1 / (2 * (t - s))) := by ring
      _ = (y - x) ^ 2 * ((t - s) - (t' - s')) /
          (2 * (t - s) * (t' - s')) := by rw [hrecip]; ring
      _ ≤ 16 * C ^ 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * (t - s) * (t' - s'))).mpr
        exact hnum.trans (le_mul_of_one_le_right (by positivity) hden)
  linarith only [hfirst, hcorrection]

/-- The Gaussian cost comparison with the actual lower mesh choices (`aux561`). -/
theorem green_lower_quadratic_cost (C : ℝ) (n : ℕ+) (s x t y u w : ℝ)
    (hC : 0 < C)
    (hbox : (s, x, t, y) ∈ GreensCDRP.timeSpaceBox (C * (n : ℝ)) (C * (n : ℝ)))
    (hst : 1 < t - s) (hn8 : (8 : ℝ) ≤ (n : ℝ) ^ 2)
    (hu : u ∈ Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)))
    (hw : w ∈ Icc ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ))) :
    let s' := (↑(⌈(n : ℝ) ^ 2 * s⌉ + 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let t' := (↑(⌊(n : ℝ) ^ 2 * t⌋ - 1 : ℤ) : ℝ) / (n : ℝ) ^ 2
    let x' := (⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ)
    let y' := (⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ)
    ((w - x') ^ 2 + (y' - u) ^ 2 - (y' - x') ^ 2) / (2 * (t' - s')) ≤
      10 + 8 * C + 16 * C ^ 2 + (y - x) ^ 2 / (2 * (t - s)) := by
  obtain ⟨_, _, hs, ht, hmid, _⟩ := green_lower_time_rounding n s t hst hn8
  obtain ⟨_, _, hxcell, hycell⟩ := green_lower_spatial_cells n x y
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  apply quadratic_cost hC hn _ _ hxcell hycell hu hw hst hmid.2 hs ht
  · simpa only [neg_mul] using hbox.2.2.2.1
  · simpa only [neg_mul] using hbox.2.2.2.2

/-- Each closed lower spatial cell has Lebesgue measure `1/n` (`aux569`). -/
theorem green_lower_cell_measure (n : ℕ+) (x : ℝ) :
    volume (Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ))) =
        ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [Real.volume_Icc, add_sub_cancel_left]

/-- The logarithm of the two actual cell measures is `−2 log n` (`aux569`). -/
theorem green_lower_cell_log_measure (n : ℕ+) (x y : ℝ) :
    Real.log ((volume (Icc ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ))
      ((⌊(n : ℝ) * x⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)))).toReal *
      (volume (Icc ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ))
        ((⌊(n : ℝ) * y⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)))).toReal) =
      -2 * Real.log (n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  rw [green_lower_cell_measure, green_lower_cell_measure,
    ENNReal.toReal_ofReal (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div one_ne_zero hn.ne', Real.log_one]
  ring

/-- The normalized log measure cost of the two cells vanishes (`aux569`). -/
theorem green_lower_cell_log_measure_tendsto (x y : ℕ+ → ℝ) :
    Tendsto (fun n : ℕ+ => (n : ℝ)⁻¹ *
      Real.log ((volume (Icc ((⌊(n : ℝ) * x n⌋ : ℝ) / (n : ℝ))
        ((⌊(n : ℝ) * x n⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)))).toReal *
        (volume (Icc ((⌊(n : ℝ) * y n⌋ : ℝ) / (n : ℝ))
          ((⌊(n : ℝ) * y n⌋ : ℝ) / (n : ℝ) + 1 / (n : ℝ)))).toReal))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hlog : Tendsto (fun n : ℕ+ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  convert hlog.const_mul (-2) using 1
  · ext n
    rw [green_lower_cell_log_measure]
    ring
  · norm_num

end KPZErgodicity

end
