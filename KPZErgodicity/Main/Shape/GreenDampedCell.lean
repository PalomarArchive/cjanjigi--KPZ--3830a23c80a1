module

public import KPZErgodicity.Main.Shape.GreenShapeUpperSum
public import KPZErgodicity.Main.Shape.GreenShortGap

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The retained Gaussian cost for `green-upper-gaussian-cell`, using
`green_upper_three_leg_cost` and `green_upper_corner_abs_le_two`. -/
theorem green_upper_damped_cell_exponent (s a b t x y i j u w : ℝ)
    (hs : a - s ∈ Icc (1 / 4) (1 / 2))
    (ht : t - b ∈ Icc (1 / 4) (1 / 2)) (hm : 1 / 4 ≤ b - a)
    (hu : u ∈ Icc i (i + 1)) (hw : w ∈ Icc j (j + 1)) :
    -(y - w) ^ 2 / (2 * (t - b)) - (u - x) ^ 2 / (2 * (a - s)) -
      ((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a)) ≤
      5 - (y - x) ^ 2 / (4 * (t - s)) - ((i - x) ^ 2 + (j - y) ^ 2) / 4 := by
  have hsa : s < a := by linarith [hs.1]
  have hab : a < b := by linarith [hm]
  have hbt : b < t := by linarith [ht.1]
  -- The corner correction contributes at most four.
  have herr := (abs_le.mp (green_upper_corner_abs_le_two i j u w hu hw)).1
  have hcorrection : -4 ≤
      ((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2 - (w - u) ^ 2) /
        (2 * (b - a)) := by
    apply (le_div_iff₀ (by linarith [hm])).mpr
    linarith [herr, hm]
  rw [sub_div] at hcorrection
  -- Half of the three-leg cost dominates half of the direct cost.
  have hcost := green_upper_three_leg_cost s a b t x y u w hsa hab hbt
  -- The other connector halves retain the distance to the cell origin.
  have hu_sq : (i - x) ^ 2 / 2 - 1 ≤ (u - x) ^ 2 := by
    have hunit : (u - i) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)]
    nlinarith [sq_nonneg (2 * u - i - x)]
  have hw_sq : (j - y) ^ 2 / 2 - 1 ≤ (y - w) ^ 2 := by
    have hunit : (w - j) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hw.2)]
    nlinarith [sq_nonneg (2 * w - j - y)]
  have hu_div : (u - x) ^ 2 ≤ (u - x) ^ 2 / (2 * (a - s)) := by
    apply (le_div_iff₀ (by linarith [hs.1])).2
    nlinarith [sq_nonneg (u - x), hs.2]
  have hw_div : (y - w) ^ 2 ≤ (y - w) ^ 2 / (2 * (t - b)) := by
    apply (le_div_iff₀ (by linarith [ht.1])).2
    nlinarith [sq_nonneg (y - w), ht.2]
  have hmiddle : 0 ≤ (w - u) ^ 2 / (2 * (b - a)) := by positivity
  have hdirect : (y - x) ^ 2 / (4 * (t - s)) =
      ((y - x) ^ 2 / (2 * (t - s))) / 2 := by
    field_simp
    ring
  rw [hdirect]
  simp only [neg_div, add_div] at *
  linarith only [hcorrection, hcost, hu_sq, hw_sq, hu_div, hw_div, hmiddle]


private theorem damped_connector_normalization {p q : ℝ}
    (hp : 1 / 4 ≤ p) (hq : 1 / 4 ≤ q) :
    Real.pi / 2 ≤ Real.sqrt (2 * Real.pi * p) * Real.sqrt (2 * Real.pi * q) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hprod : (1 / 4 : ℝ) * (1 / 4) ≤ p * q :=
    mul_le_mul hp hq (by norm_num) hp0.le
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hscale := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
  nlinarith only [hscale]

private theorem damped_integrand_heat (s a b t x y i j u w : ℝ)
    (hs : a - s ∈ Icc (1 / 4) (1 / 2))
    (ht : t - b ∈ Icc (1 / 4) (1 / 2)) (hm : 1 / 4 ≤ b - a)
    (hu : u ∈ Icc i (i + 1)) (hw : w ∈ Icc j (j + 1)) :
    GreensCDRP.heat (t - b) (y - w) * GreensCDRP.heat (a - s) (u - x) *
      Real.exp (-((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) /
        (2 * (b - a))) ≤
      (2 / Real.pi) * Real.exp (5 - (y - x) ^ 2 / (4 * (t - s)) -
        ((i - x) ^ 2 + (j - y) ^ 2) / 4) := by
  have hsa : s < a := by linarith only [hs.1]
  have hbt : b < t := by linarith only [ht.1]
  have hexponent := green_upper_damped_cell_exponent s a b t x y i j u w hs ht hm hu hw
  have hroot := damped_connector_normalization ht.1 hs.1
  -- Combine the connector normalizations with the retained exponent.
  calc
    _ = Real.exp (-(y - w) ^ 2 / (2 * (t - b)) +
          -(u - x) ^ 2 / (2 * (a - s)) +
          -((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a))) /
        (Real.sqrt (2 * Real.pi * (t - b)) * Real.sqrt (2 * Real.pi * (a - s))) := by
      rw [GreensCDRP.HeatKernel.heat_eq_of_pos (sub_pos.mpr hbt),
        GreensCDRP.HeatKernel.heat_eq_of_pos (sub_pos.mpr hsa), Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (5 - (y - x) ^ 2 / (4 * (t - s)) -
          ((i - x) ^ 2 + (j - y) ^ 2) / 4) / (Real.pi / 2) := by
      apply div_le_div₀ (Real.exp_pos _).le _ (by positivity) hroot
      apply Real.exp_le_exp.mpr
      simpa only [neg_div, sub_eq_add_neg] using hexponent
    _ = _ := by ring

/-- The estimate `green-upper-gaussian-cell` for the pointwise integrand follows from
`green_upper_crossing_cell_ae`, `green_lower_crossing_ae`, and
`damped_integrand_heat`, simultaneously on all closed cells. -/
theorem green_upper_damped_integrand_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y i j u w α : ℝ),
      a - s ∈ Set.Icc (1 / 4) (1 / 2) →
      t - b ∈ Set.Icc (1 / 4) (1 / 2) → 1 / 4 ≤ b - a →
      u ∈ Set.Icc i (i + 1) → w ∈ Set.Icc j (j + 1) →
      ∀ (hab : a < b),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
      GreensCDRP.heat (t - b) (y - w) * GreensCDRP.heat (a - s) (u - x) *
          GreensCDRP.greenFunction (Z ω) 1 a u b w hab ≤
        (2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) - ((i - x) ^ 2 + (j - y) ^ 2) / 4 +
          α * (b - a) + E (i + 1) w + E u j - E (i + 1) j) := by
  -- The crossing estimate and positivity hold on one event for all parameters.
  filter_upwards [green_upper_crossing_cell_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hc hp
  intro s a b t x y i j u w α hs ht hm hu hw hab
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
  have hcost : 1 / (b - a) ≤ 4 := by
    apply (div_le_iff₀ (sub_pos.mpr hab)).2
    linarith only [hm]
  have hcross := hc a b hab i j u w α hu hw
  change E u w ≤ E (i + 1) w + E u j - E (i + 1) j + 1 / (b - a) at hcross
  have hpos : 0 < GreensCDRP.greenFunction (Z ω) 1 a u b w hab :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
      (hp.1 ⟨(a, u, b, w), hab.le⟩)
  -- Recover the middle Green factor from its logarithm, paying at most four.
  have hgreen : GreensCDRP.greenFunction (Z ω) 1 a u b w hab ≤
      Real.exp (4 + α * (b - a) + E (i + 1) w + E u j - E (i + 1) j -
        (w - u) ^ 2 / (2 * (b - a))) := by
    apply (Real.log_le_iff_le_exp hpos).1
    dsimp only [E] at hcross ⊢
    linarith only [hcross, hcost]
  -- The corner correction is nonpositive on the cell; then apply the heat estimate.
  have hcorner : (w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2 ≤
      (w - u) ^ 2 := by
    have hn : 0 ≤ (w - j) * (i + 1 - u) :=
      mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hu.2)
    have hi := green_upper_corner_identity i j u w
    nlinarith only [hi, hn]
  have hd : 0 ≤ 2 * (b - a) := by linarith only [hab]
  have hquad := div_le_div_of_nonneg_right hcorner hd
  have hgreen' : GreensCDRP.greenFunction (Z ω) 1 a u b w hab ≤
      Real.exp (4 + α * (b - a) + E (i + 1) w + E u j - E (i + 1) j -
        ((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a))) :=
    hgreen.trans (Real.exp_le_exp.mpr (by linarith only [hquad]))
  have hheat := damped_integrand_heat s a b t x y i j u w hs ht hm hu hw
  have hconn : 0 ≤ GreensCDRP.heat (t - b) (y - w) *
      GreensCDRP.heat (a - s) (u - x) := by
    apply mul_nonneg <;> apply (GreensCDRP.HeatKernel.heat_pos (by linarith only [hs.1, ht.1]) _).le
  calc
    _ ≤ (GreensCDRP.heat (t - b) (y - w) * GreensCDRP.heat (a - s) (u - x) *
      Real.exp (-((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a)))) *
      Real.exp (4 + α * (b - a) + E (i + 1) w + E u j - E (i + 1) j) := by
        conv_rhs => rw [mul_assoc, ← Real.exp_add]
        convert mul_le_mul_of_nonneg_left hgreen' hconn using 1; congr 2; ring
    _ ≤ ((2 / Real.pi) * Real.exp (5 - (y - x) ^ 2 / (4 * (t - s)) - ((i - x) ^ 2 + (j - y) ^ 2) / 4)) *
      Real.exp (4 + α * (b - a) + E (i + 1) w + E u j - E (i + 1) j) :=
        mul_le_mul_of_nonneg_right hheat (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem damped_green_continuous (z : GreensCDRP.NormalizedGreenFunction)
    {α : Type*} [TopologicalSpace α] {s t : ℝ} (hst : s < t)
    (x y : α → ℝ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => GreensCDRP.greenFunction z 1 s (x a) t (y a) hst) := by
  apply ((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).comp (hy.sub hx)).mul
  exact z.continuous.comp
    (((continuous_const.prodMk (hx.prodMk (continuous_const.prodMk hy))).subtype_mk
      (fun _ => hst.le)).prodMk continuous_const)

/-- The cell integral estimate `green-upper-gaussian-cell` integrates
`green_upper_damped_integrand_bound_ae`, using positivity from `green_lower_crossing_ae`. -/
theorem green_upper_damped_cell_integral_real_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y i j α : ℝ),
      a - s ∈ Set.Icc (1 / 4) (1 / 2) →
      t - b ∈ Set.Icc (1 / 4) (1 / 2) → 1 / 4 ≤ b - a →
      ∀ (hab : a < b),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
      let U := Set.Icc i (i + 1)
      let V := Set.Icc j (j + 1)
      let F := fun p : ℝ × ℝ =>
        GreensCDRP.heat (t - b) (y - p.2) * GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      IntegrableOn F (U ×ˢ V) (volume.prod volume) ∧
      IntegrableOn (fun u => Real.exp (E u j)) U ∧
      IntegrableOn (fun w => Real.exp (E (i + 1) w)) V ∧
      IntegrableOn (fun p : ℝ × ℝ =>
        ((2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) -
          ((i - x) ^ 2 + (j - y) ^ 2) / 4 + α * (b - a) - E (i + 1) j)) *
          Real.exp (E p.1 j) * Real.exp (E (i + 1) p.2))
        (U ×ˢ V) (volume.prod volume) ∧
      (∫ p in U ×ˢ V, F p ∂(volume.prod volume)) ≤
        ((2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) - ((i - x) ^ 2 + (j - y) ^ 2) / 4 +
          α * (b - a) - E (i + 1) j)) *
          (∫ u in U, Real.exp (E u j)) *
          (∫ w in V, Real.exp (E (i + 1) w)) := by
  -- Both estimates hold for every choice of parameters on one event.
  filter_upwards [green_upper_damped_integrand_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hb hp
  intro s a b t x y i j α hs ht hm hab
  dsimp only
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
  let U := Icc i (i + 1)
  let V := Icc j (j + 1)
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
    GreensCDRP.heat (a - s) (p.1 - x) *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let K := (2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) - ((i - x) ^ 2 + (j - y) ^ 2) / 4 +
    α * (b - a) - E (i + 1) j)
  -- Positivity makes the logarithmic slices continuous.
  have hpos (p q : ℝ) : 0 < GreensCDRP.greenFunction (Z ω) 1 a p b q hab :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
      (hp.1 ⟨(a, p, b, q), hab.le⟩)
  have hlog1 : Continuous (fun u => Real.log (GreensCDRP.greenFunction (Z ω) 1 a u b j hab)) :=
    (damped_green_continuous (Z ω) hab id (fun _ => j) continuous_id continuous_const).log
      (fun u => (hpos u j).ne')
  have hlog2 : Continuous (fun w => Real.log (GreensCDRP.greenFunction (Z ω) 1 a (i + 1) b w hab)) :=
    (damped_green_continuous (Z ω) hab (fun _ => i + 1) id continuous_const continuous_id).log
      (fun w => (hpos (i + 1) w).ne')
  have hE1 : Continuous (fun u => Real.exp (E u j)) := by
    dsimp only [E]; fun_prop
  have hE2 : Continuous (fun w => Real.exp (E (i + 1) w)) := by
    dsimp only [E]; fun_prop
  have hFc : Continuous F := by
    dsimp only [F]
    exact (((GreensCDRP.HeatKernel.continuous_heat_space (t - b)).comp
      (continuous_const.sub continuous_snd)).mul
      ((GreensCDRP.HeatKernel.continuous_heat_space (a - s)).comp
        (continuous_fst.sub continuous_const))).mul
      (damped_green_continuous (Z ω) hab Prod.fst Prod.snd continuous_fst continuous_snd)
  -- Compactness gives integrability of the integrand and both slices.
  have hFi : IntegrableOn F (U ×ˢ V) (volume.prod volume) :=
    hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : IntegrableOn (fun u => Real.exp (E u j)) U := hE1.integrableOn_Icc
  have h2 : IntegrableOn (fun w => Real.exp (E (i + 1) w)) V := hE2.integrableOn_Icc
  have hmajor : IntegrableOn (fun p : ℝ × ℝ => K * Real.exp (E p.1 j) *
      Real.exp (E (i + 1) p.2)) (U ×ˢ V) (volume.prod volume) :=
    (((hE1.comp continuous_fst).const_mul K).mul (hE2.comp continuous_snd)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hFi, h1, h2, hmajor, ?_⟩
  -- Integrate the pointwise estimate, then factor the product integral.
  calc
    _ ≤ ∫ p in U ×ˢ V, K * Real.exp (E p.1 j) * Real.exp (E (i + 1) p.2)
        ∂(volume.prod volume) := by
      apply setIntegral_mono_on hFi hmajor (measurableSet_Icc.prod measurableSet_Icc)
      intro p hp'
      have h := hb s a b t x y i j p.1 p.2 α hs ht hm hp'.1 hp'.2 hab
      change F p ≤ _ at h
      convert h using 1
      dsimp only [K]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    _ = K * (∫ u in U, Real.exp (E u j)) *
        (∫ w in V, Real.exp (E (i + 1) w)) := by
      rw [show (fun p : ℝ × ℝ => K * Real.exp (E p.1 j) * Real.exp (E (i + 1) p.2)) = (fun p => K * (Real.exp (E p.1 j) * Real.exp (E (i + 1) p.2))) by funext p; ring, integral_const_mul, setIntegral_prod_mul (fun u => Real.exp (E u j)) (fun w => Real.exp (E (i + 1) w)) U V]
      ring


/-- The integer-cell estimate `green-upper-gaussian-cell` follows from
`green_upper_damped_cell_integral_real_ae`, with integrable slices and majorant. -/
theorem green_upper_damped_cell_integral_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Icc (1 / 4) (1 / 2) →
      t - b ∈ Icc (1 / 4) (1 / 2) → 1 / 4 ≤ b - a →
      ∀ (hab : a < b) (i j : ℤ),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
      let U := Icc (i : ℝ) ((i : ℝ) + 1)
      let V := Icc (j : ℝ) ((j : ℝ) + 1)
      let F := fun p : ℝ × ℝ =>
        GreensCDRP.heat (t - b) (y - p.2) * GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      let K := (2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) +
        α * (b - a) - E ((i : ℝ) + 1) j - (((i : ℝ) - x) ^ 2 + ((j : ℝ) - y) ^ 2) / 4)
      IntegrableOn F (U ×ˢ V) (volume.prod volume) ∧
      IntegrableOn (fun u => Real.exp (E u j)) U ∧
      IntegrableOn (fun w => Real.exp (E ((i : ℝ) + 1) w)) V ∧
      IntegrableOn (fun p : ℝ × ℝ => K * Real.exp (E p.1 j) *
        Real.exp (E ((i : ℝ) + 1) p.2)) (U ×ˢ V) (volume.prod volume) ∧
      (∫ p in U ×ˢ V, F p ∂(volume.prod volume)) ≤
        K * (∫ u in U, Real.exp (E u j)) *
          (∫ w in V, Real.exp (E ((i : ℝ) + 1) w)) := by
  filter_upwards [green_upper_damped_cell_integral_real_ae P W hW Z hZ] with ω hω
  intro s a b t x y α hs ht hm hab i j
  have h := hω s a b t x y i j α hs ht hm hab
  dsimp only at h ⊢
  convert h using 1; ring_nf

end KPZErgodicity

end
