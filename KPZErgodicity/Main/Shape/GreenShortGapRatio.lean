module

public import KPZErgodicity.Main.Shape.GreenShortGap
public import GreensCDRP.GaussianAdapters.HeatKernel

@[expose] public section

namespace KPZErgodicity

-- A uniform gap between durations makes the Gaussian exponent coercive.
private theorem short_gap_quadratic_bound (a A b α u y : ℝ)
    (ha : 0 < a) (hab : a ≤ A) (hb : 0 < b)
    (hα : 0 < α) (hgap : A ≤ (1 - α) * b) :
    (α / (2 * b)) * u ^ 2 - 2 * y ^ 2 / (α * a) ≤
      (u - y) ^ 2 / a - u ^ 2 / b := by
  have hy : 0 ≤ α * (u - y) ^ 2 - α * (1 - α / 2) * u ^ 2 + 2 * y ^ 2 := by
    nlinarith [sq_nonneg (α * u - 2 * y), mul_nonneg hα.le (sq_nonneg y)]
  have hyb := mul_nonneg hb.le hy
  have hc : 0 ≤ (1 - α) * b - a := by nlinarith
  have hcu := mul_nonneg (mul_nonneg hα.le hc) (sq_nonneg u)
  have hba : 0 ≤ b - a := by nlinarith
  have hextra : 0 ≤ α ^ 2 * (b - a) * u ^ 2 := by positivity
  have habpos : 0 < α * a * b := by positivity
  apply le_of_mul_le_mul_right ?_ habpos
  field_simp
  nlinarith [sq_nonneg (α * u - 2 * y)]


open MeasureTheory Filter

-- Turn the lattice-box estimate into a bound in the spatial variable.
private theorem short_gap_log_spatial_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∃ _hz : green_positive (Z ω), ∀ η : ℝ, 0 < η →
      ∃ R : ℝ, ∀ (d u t y : ℝ) (hdt : d ≤ t),
        |d| ≤ |u| → |t| ≤ |u| → |y| ≤ |u| → t - d ≤ 1 → R ≤ |u| →
        |Real.log (Z ω (⟨(d, u, t, y), hdt⟩, 1))| < η * (|u| + 2) := by
  filter_upwards [green_short_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  refine ⟨hz, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlog 1 (by norm_num) η hη)
  refine ⟨(N : ℝ), fun d u t y hdt hd ht hy hgap hu => ?_⟩
  let n : ℕ+ := ⟨Nat.ceil |u| + 1, by omega⟩
  have hnlo : |u| ≤ (n : ℝ) := by
    have hc := Nat.le_ceil |u|
    dsimp [n]
    push_cast
    linarith
  have hnhi : (n : ℝ) < |u| + 2 := by
    have hc := Nat.ceil_lt_add_one (abs_nonneg u)
    dsimp [n]
    push_cast
    linarith
  have hNle : N ≤ n := by
    have hnreal : (N : ℝ) ≤ (n : ℝ) := le_trans hu hnlo
    exact_mod_cast hnreal
  let p : ↥(greenExpandingBox 1 n) := ⟨⟨(d, u, t, y), hdt⟩, by
    change d ≤ t ∧ d ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      t ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      u ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ)) ∧
      y ∈ Set.Icc (-(1 * (n : ℝ))) (1 * (n : ℝ))
    simp only [one_mul, Set.mem_Icc]
    have hd' := abs_le.mp hd
    have ht' := abs_le.mp ht
    have hy' := abs_le.mp hy
    have hu' := abs_le.mp (le_refl |u|)
    exact ⟨hdt, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  exact (hN n hNle p hgap).trans (mul_lt_mul_of_pos_left hnhi hη)


-- The heat kernel separates into a time prefactor and a quadratic exponent.
private theorem short_gap_log_heat (a x : ℝ) (ha : 0 < a) :
    Real.log (GreensCDRP.heat a x) =
      -Real.log (Real.sqrt (2 * Real.pi * a)) - x ^ 2 / (2 * a) := by
  have hs : 0 < Real.sqrt (2 * Real.pi * a) := Real.sqrt_pos.2 (by positivity)
  rw [GreensCDRP.heat]
  simp only [Set.indicator_of_mem (show a ∈ Set.Ioi (0 : ℝ) from ha), mul_one,
    Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  ring

-- A compact positive duration interval uniformly bounds the heat prefactor.
private theorem short_gap_heat_log_bound (l a A b α u y : ℝ)
    (hl : 0 < l) (hla : l ≤ a) (haA : a ≤ A) (hb : 0 < b)
    (hα : 0 < α) (hgap : A ≤ (1 - α) * b) :
    Real.log (GreensCDRP.heat a (y - u)) - Real.log (GreensCDRP.heat b (-u)) ≤
      Real.log (Real.sqrt (2 * Real.pi * b)) -
        Real.log (Real.sqrt (2 * Real.pi * l)) + y ^ 2 / (α * l) -
        α / (4 * b) * u ^ 2 := by
  have ha : 0 < a := lt_of_lt_of_le hl hla
  have hsl : 0 < Real.sqrt (2 * Real.pi * l) := Real.sqrt_pos.2 (by positivity)
  have hsle : Real.sqrt (2 * Real.pi * l) ≤ Real.sqrt (2 * Real.pi * a) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hla (by positivity))
  have hlog := Real.log_le_log hsl hsle
  have hq := short_gap_quadratic_bound a A b α u y ha haA hb hα hgap
  have hy : y ^ 2 / (α * a) ≤ y ^ 2 / (α * l) := by
    apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
    nlinarith
  rw [short_gap_log_heat a _ ha, short_gap_log_heat b _ hb]
  have heq : (y - u) ^ 2 = (u - y) ^ 2 := by ring
  rw [heq, neg_sq]
  ring_nf at hq hlog hy ⊢
  nlinarith


/-- The simultaneous short-gap logarithmic estimate
`green_short_gap_log_eventually_lt` gives uniform decay of the Green ratio. -/
theorem green_short_gap_ratio_eventually_small
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (d t e y : ℝ) (hdt : d < t) (hte : t < e), e - d < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ δ R : ℝ, 0 < δ ∧
        ∀ (u t' : ℝ) (hdt' : d < t'),
          |t' - t| < δ → R ≤ |u| →
          GreensCDRP.greenFunction (Z ω) 1 d u t' y hdt' /
            GreensCDRP.greenFunction (Z ω) 1 d u e 0 (by linarith) < ε := by
  filter_upwards [short_gap_log_spatial_bound P W hW Z hZ] with ω hω
  obtain ⟨hz, hlog⟩ := hω
  intro d t e y hdt hte hgap ε hε
  -- Fix a compact interval of durations strictly below the denominator duration.
  let δ := min ((t - d) / 2) ((e - t) / 2)
  let l := (t - d) / 2
  let A := t - d + δ
  let b := e - d
  let α := (b - A) / (2 * b)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδl : δ ≤ (t - d) / 2 := min_le_left _ _
  have hδe : δ ≤ (e - t) / 2 := min_le_right _ _
  have hl : 0 < l := by dsimp [l]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hAb : A < b := by dsimp [A, b]; linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have hA : A ≤ (1 - α) * b := by
    dsimp [α]
    field_simp
    linarith
  let c := α / (4 * b)
  have hc : 0 < c := by dsimp [c]; positivity
  let K := Real.log (Real.sqrt (2 * Real.pi * b)) -
    Real.log (Real.sqrt (2 * Real.pi * l)) + y ^ 2 / (α * l)
  -- Enlarge the radius for all coordinates and for quadratic domination.
  obtain ⟨R₀, hR₀⟩ := hlog 1 (by norm_num)
  let R := max R₀ (max (|d| + |t| + |e| + |y| + δ + 1)
    ((3 + |K + 4 - Real.log ε|) / c + 1))
  refine ⟨δ, R, hδ, fun u t' hdt' ht' hu => ?_⟩
  have hR₀u : R₀ ≤ |u| := le_trans (le_max_left _ _) hu
  have hcoord : |d| + |t| + |e| + |y| + δ + 1 ≤ |u| :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hlarge : (3 + |K + 4 - Real.log ε|) / c + 1 ≤ |u| :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have htbound : |t'| ≤ |u| := by
    have hh := abs_add_le (t' - t) t
    have he : t' - t + t = t' := by ring
    rw [he] at hh
    have := abs_nonneg d
    have := abs_nonneg e
    have := abs_nonneg y
    linarith
  have hd : |d| ≤ |u| := by have := abs_nonneg t; have := abs_nonneg e; have := abs_nonneg y; linarith
  have he : |e| ≤ |u| := by have := abs_nonneg d; have := abs_nonneg t; have := abs_nonneg y; linarith
  have hy : |y| ≤ |u| := by have := abs_nonneg d; have := abs_nonneg t; have := abs_nonneg e; linarith
  have h0 : |(0 : ℝ)| ≤ |u| := by simp
  have htgap : t' - d ≤ 1 := by
    have hh := abs_lt.mp ht'
    dsimp [δ] at hδe
    linarith
  -- Apply the same logarithmic event to both normalized factors.
  have hnum := hR₀ d u t' y hdt'.le hd htbound hy htgap hR₀u
  have hden := hR₀ d u e 0 (by linarith) hd he h0 (by linarith) hR₀u
  have hnum' := (abs_lt.mp hnum).2
  have hden' := (abs_lt.mp hden).1
  have hla : l ≤ t' - d := by
    have hh := abs_lt.mp ht'
    dsimp [l] at *
    linarith
  have haA : t' - d ≤ A := by
    have hh := abs_lt.mp ht'
    dsimp [A]
    linarith
  have hheat := short_gap_heat_log_bound l (t' - d) A b α u y hl hla haA hb hα hA
  -- Positivity permits taking the logarithm of the kernel ratio.
  have hZnum : 0 < GreensCDRP.normalizedGreen (Z ω) 1 d u t' y hdt'.le :=
    hz ⟨(d, u, t', y), hdt'.le⟩
  have hZden : 0 < GreensCDRP.normalizedGreen (Z ω) 1 d u e 0 (by linarith) :=
    hz ⟨(d, u, e, 0), show d ≤ e from le_of_lt (lt_trans hdt hte)⟩
  have hpnum : 0 < GreensCDRP.heat (t' - d) (y - u) :=
    GreensCDRP.HeatKernel.heat_pos (by linarith) _
  have hpden : 0 < GreensCDRP.heat (e - d) (0 - u) :=
    GreensCDRP.HeatKernel.heat_pos (by linarith) _
  have hnumpos : 0 < GreensCDRP.greenFunction (Z ω) 1 d u t' y hdt' := mul_pos hpnum hZnum
  have hdpos : 0 < GreensCDRP.greenFunction (Z ω) 1 d u e 0 (by linarith) := mul_pos hpden hZden
  have hbig : 3 + |K + 4 - Real.log ε| ≤ c * (|u| - 1) := by
    rw [mul_comm c (|u| - 1)]
    apply (div_le_iff₀ hc).mp
    linarith only [hlarge]
  have hu1 : 1 ≤ |u| := by
    have : 0 ≤ (3 + |K + 4 - Real.log ε|) / c := by positivity
    linarith
  have hmul := mul_nonneg (sub_nonneg.mpr hu1) (le_of_lt hc)
  have huq : 3 * |u| + |K + 4 - Real.log ε| < c * u ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hbig)
    have heq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [abs_nonneg (K + 4 - Real.log ε)]
  -- The negative heat exponent dominates the two logarithmic errors.
  have hlogratio : Real.log (GreensCDRP.greenFunction (Z ω) 1 d u t' y hdt' /
      GreensCDRP.greenFunction (Z ω) 1 d u e 0 (by linarith)) < Real.log ε := by
    rw [Real.log_div hnumpos.ne' hdpos.ne']
    simp only [GreensCDRP.greenFunction]
    rw [Real.log_mul hpnum.ne' hZnum.ne', Real.log_mul hpden.ne' hZden.ne']
    simp only [GreensCDRP.normalizedGreen, zero_sub]
    dsimp [K, c, b] at *
    linarith [le_abs_self (K + 4 - Real.log ε)]
  exact (Real.log_lt_log_iff (div_pos hnumpos hdpos) hε).mp hlogratio

end KPZErgodicity
