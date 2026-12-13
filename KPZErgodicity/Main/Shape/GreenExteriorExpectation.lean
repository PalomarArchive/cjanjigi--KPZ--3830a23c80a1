module

public import KPZErgodicity.Main.Shape.GreenExteriorSlabFactorization
public import KPZErgodicity.Main.Shape.GreenExteriorTranslatedMoment
public import KPZErgodicity.Main.Shape.GreenExteriorGaussianCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
import GreensCDRP.Mild.FieldMeasurable

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZErgodicity

/-- The exterior mass of a pair of endpoint cells, at the cuts in `aux0001`
and KE38. -/
noncomputable def greenExteriorCellMass {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (a b m m' L : ℝ) (hab : a < b) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p in (Icc (-L) L ×ˢ Icc (-L) L)ᶜ,
    greenEarlySup Z a m ω p.1 *
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) *
      greenLateSup Z b m' ω p.2 ∂(volume.prod volume)

-- The continuous field and the spatial parameter map give joint evaluation.
private theorem measurable_middle_spatial {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : Measurable Z)
    (a b : ℝ) (hab : a < b) :
    Measurable (fun q : Ω × (ℝ × ℝ) =>
      ENNReal.ofReal (GreensCDRP.greenFunction (Z q.1) 1 a q.2.1 b q.2.2 hab)) := by
  -- Fix the cut times and use continuous evaluation in the spatial endpoints.
  let param : ℝ × ℝ → ↥GreensCDRP.timeOrderedQuadruples × ℝ := fun p =>
    (⟨(a, p.1, b, p.2), hab.le⟩, 1)
  have hp : Continuous param := by
    dsimp [param]
    exact (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
  have hparam : Measurable (fun q : Ω × (ℝ × ℝ) =>
      (q.1, param q.2)) := by
    exact measurable_fst.prodMk (hp.measurable.comp measurable_snd)
  have hz : Measurable (fun q : Ω × (ℝ × ℝ) => Z q.1 (param q.2)) := by
    exact (GreensCDRP.measurable_continuousMap_orderedQuad_eval Z hZ).comp hparam
  have hh0 : Continuous (fun p : ℝ × ℝ => GreensCDRP.heat (b-a) (p.2-p.1)) :=
    (GreensCDRP.HeatKernel.continuous_heat_space (b-a)).comp
      (continuous_snd.sub continuous_fst)
  have hh : Measurable (fun q : Ω × (ℝ × ℝ) =>
      GreensCDRP.heat (b-a) (q.2.2-q.2.1)) := hh0.measurable.comp measurable_snd
  -- The physical kernel is the heat factor times the normalized field.
  simpa only [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, param, Pi.mul_apply] using
    (hh.mul hz).ennreal_ofReal

-- Pull the early connector back along the first spatial projection.
private theorem measurable_first_plane {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun q : Ω × (ℝ × ℝ) => f (q.1, q.2.1)) := by
  exact hf.comp (measurable_fst.prodMk measurable_snd.fst)

-- Pull the late connector back along the second spatial projection.
private theorem measurable_second_plane {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun q : Ω × (ℝ × ℝ) => f (q.1, q.2.2)) := by
  exact hf.comp (measurable_fst.prodMk measurable_snd.snd)

private theorem measurable_exterior_integrand {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (a b m m' : ℝ) (hab : a < b) :
    Measurable (fun q : Ω × (ℝ × ℝ) => greenEarlySup Z a m q.1 q.2.1 *
      ENNReal.ofReal (GreensCDRP.greenFunction (Z q.1) 1 a q.2.1 b q.2.2 hab) *
      greenLateSup Z b m' q.1 q.2.2) := by
  -- Pull back the connector suprema and multiply by the jointly measurable middle factor.
  have he := measurable_first_plane _ (measurable_greenEarlySup_ambient P W hW Z hZ a m)
  have hl := measurable_second_plane _ (measurable_greenLateSup_ambient P W hW Z hZ b m')
  have hm := measurable_middle_spatial Z hZ.1 a b hab
  exact (he.mul hm).mul hl

/-- The exterior CDRP cell mass is measurable by the joint connector
measurability `measurable_greenEarlySup_ambient` and
`measurable_greenLateSup_ambient` (aux0001, KE38). -/
theorem measurable_greenExteriorCellMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (a b m m' L : ℝ) (hab : a < b) :
    Measurable (greenExteriorCellMass Z a b m m' L hab) := by
  -- Integrate the jointly measurable product against the fixed exterior measure.
  change Measurable (fun ω => ∫⁻ p in (Icc (-L) L ×ˢ Icc (-L) L)ᶜ,
    greenEarlySup Z a m ω p.1 *
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) *
      greenLateSup Z b m' ω p.2 ∂(volume.prod volume))
  exact (measurable_exterior_integrand P W hW Z hZ a b m m' hab).lintegral_prod_right'

/-- A point in the unit endpoint cell gives the distance comparison used for
the connector heat factors in aux0001, KE38. -/
theorem green_cell_distance_sq_le (u m x : ℝ) (hx : x ∈ Icc m (m + 1)) :
    (u - m) ^ 2 / 2 - 1 ≤ (u - x) ^ 2 := by
  -- The displacement inside the endpoint cell has absolute value at most one.
  have hcell : (x - m) ^ 2 ≤ 1 := by
    have h₀ := hx.1
    have h₁ := hx.2
    nlinarith [sq_nonneg (x - m), mul_nonneg (sub_nonneg.mpr h₀)
      (show 0 ≤ 1 - (x - m) by linarith)]
  -- Expand the square after using the nonnegative square of the difference.
  nlinarith [sq_nonneg ((u - x) - (x - m))]

/-- Polynomial factors in the connector moment estimate are absorbed by the
Gaussian in aux0001, KE38. -/
theorem green_polynomial_gaussian_bounded (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (2 + r) ^ k * Real.exp (-r ^ 2 / 4) ≤ C := by
  -- The linear exponential dominates the polynomial beyond a fixed cutoff.
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (k : ℝ) (1 / 4) (by norm_num)
  have hev : ∀ᶠ r : ℝ in atTop, r ^ k * Real.exp (-(1 / 4 : ℝ) * r) ≤ 1 := by
    have h := ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h] with r hr
    exact le_of_lt (by simpa only [Real.rpow_natCast] using hr)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  let S : ℝ := max R 1
  have hS : 1 ≤ S := le_max_right _ _
  have hSR : R ≤ S := le_max_left _ _
  refine ⟨(2 + S) ^ k + (3 : ℝ) ^ k + 1, by positivity, ?_⟩
  intro r hr
  by_cases hrs : r ≤ S
  · -- On the bounded interval the polynomial is bounded and the exponential is at most one.
    have hp : (2 + r) ^ k ≤ (2 + S) ^ k := by gcongr
    have he : Real.exp (-r ^ 2 / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
    have hmul : (2 + r) ^ k * Real.exp (-r ^ 2 / 4) ≤ (2 + S) ^ k := by
      calc
        _ ≤ (2 + r) ^ k * 1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ _ := by simpa using hp
    nlinarith [show 0 ≤ (3 : ℝ) ^ k by positivity]
  · -- Beyond the cutoff replace the quadratic exponential by a linear one.
    have h1 : 1 ≤ r := le_trans hS (le_of_not_ge hrs)
    have hpow : (2 + r) ^ k ≤ (3 * r) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hexp : Real.exp (-r ^ 2 / 4) ≤ Real.exp (-(1 / 4 : ℝ) * r) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hr]
    have htail := hR r (le_trans hSR (le_of_not_ge hrs))
    have hbound : (2 + r) ^ k * Real.exp (-r ^ 2 / 4) ≤ (3 : ℝ) ^ k := by
      calc
        _ ≤ (3 * r) ^ k * Real.exp (-(1 / 4 : ℝ) * r) :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
        _ = (3 : ℝ) ^ k * (r ^ k * Real.exp (-(1 / 4 : ℝ) * r)) := by
          rw [mul_pow]; ring
        _ ≤ (3 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = _ := mul_one _
    nlinarith [show 0 ≤ (2 + S) ^ k by positivity]

/-- The short connector heat kernel has a uniform Gaussian envelope about the
endpoint cell center, as used in aux0001, KE38. -/
theorem green_cell_heat_le (t u m x : ℝ) (ht₀ : 1 / 4 ≤ t) (ht₁ : t ≤ 1 / 2)
    (hx : x ∈ Icc m (m + 1)) :
    GreensCDRP.heat t (u - x) ≤
      (Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
        Real.exp (-(u - m) ^ 2 / 2) := by
  have ht : 0 < t := by linarith
  -- The duration lower bound controls the heat prefactor.
  have hs : Real.sqrt (Real.pi / 2) ≤ Real.sqrt (2 * Real.pi * t) := by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_pos]
  have hp : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt (Real.pi / 2))⁻¹ :=
    inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity)) |>.2 hs
  -- The endpoint cell and duration upper bound control the exponential.
  have hd := green_cell_distance_sq_le u m x hx
  have hden : 0 < 2 * t := by positivity
  have hsquare : (u-x)^2 ≤ (u-x)^2 / (2*t) := by
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg (u-x)]
  have he : Real.exp (-(u-x)^2 / (2*t)) ≤
      Real.exp 1 * Real.exp (-(u-m)^2 / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith only [hd, hsquare]
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos ht]
  calc
    _ ≤ (Real.sqrt (Real.pi / 2))⁻¹ *
        (Real.exp 1 * Real.exp (-(u-m)^2 / 2)) :=
      mul_le_mul hp he (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- The early connector supremum is bounded by the translated normalized box
supremum and its heat envelope (aux0001, KE38; `green_cell_heat_le`). -/
theorem green_early_sup_le_box {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (a m u : ℝ) (ω : Ω) :
    greenEarlySup Z a m ω u ≤
      ENNReal.ofReal ((Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
        Real.exp (-(u - m) ^ 2 / 2)) *
      greenBoxPowerSup 1 2 (2 + |u-m|) ((Z ω).comp (greenSpaceTimeShift a u)) := by
  -- Each endpoint in the rectangle belongs to the translated box.
  apply iSup_le
  intro p
  let q : ℝ × ℝ × ℝ × ℝ := (p.1.1-a, p.1.2-u, 0, 0)
  have hspace : |p.1.2-u| ≤ 2 + |u-m| := by
    have hcell : |p.1.2-m| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr p.2.2.1)]
      linarith [p.2.2.2]
    have htri := abs_add_le (p.1.2-m) (m-u)
    rw [show p.1.2-m+(m-u) = p.1.2-u by ring, abs_sub_comm m u] at htri
    linarith
  have hq : q ∈ GreensCDRP.timeSpaceBox 2 (2 + |u-m|) := by
    dsimp [q, GreensCDRP.timeSpaceBox, GreensCDRP.timeOrderedQuadruples]
    have ht₀ := p.2.1.1
    have ht₁ := p.2.1.2
    have habs := abs_le.mp hspace
    simp only [mem_Icc]
    exact ⟨by linarith, ⟨by linarith, by linarith⟩,
      ⟨by norm_num, by norm_num⟩, habs,
      ⟨by have := abs_nonneg (u-m); linarith, by have := abs_nonneg (u-m); linarith⟩⟩
  have hs : ENNReal.ofReal (GreensCDRP.normalizedGreen (Z ω) 1 p.1.1 p.1.2 a u
      (green_early_lt a m p).le) ≤
      greenBoxPowerSup 1 2 (2 + |u-m|) ((Z ω).comp (greenSpaceTimeShift a u)) := by
    have h := le_iSup (fun v : ↥(GreensCDRP.timeSpaceBox 2 (2 + |u-m|)) =>
      ENNReal.ofReal (((Z ω).comp (greenSpaceTimeShift a u)) (⟨v.1, v.2.1⟩, 1)) ^ (1 : ℝ))
      ⟨q, hq⟩
    simpa [greenBoxPowerSup, GreensCDRP.normalizedGreen, greenSpaceTimeShift, q] using h
  -- Bound the physical heat factor and multiply by the normalized supremum.
  have hh := green_cell_heat_le (a-p.1.1) u m p.1.2 (by have := p.2.1.2; linarith)
    (by have := p.2.1.1; linarith) p.2.2
  rw [GreensCDRP.greenFunction, ENNReal.ofReal_mul
    (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (green_early_lt a m p)) _).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hh) hs

/-- The late connector supremum is bounded by the translated normalized box
supremum and its heat envelope (aux0001, KE38; `green_cell_heat_le`). -/
theorem green_late_sup_le_box {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω)
    (b m w : ℝ) (ω : Ω) :
    greenLateSup Z b m ω w ≤
      ENNReal.ofReal ((Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
        Real.exp (-(w - m) ^ 2 / 2)) *
      greenBoxPowerSup 1 2 (2 + |w-m|) ((Z ω).comp (greenSpaceTimeShift b w)) := by
  -- Each endpoint in the rectangle belongs to the translated box.
  apply iSup_le
  intro p
  let q : ℝ × ℝ × ℝ × ℝ := (0, 0, p.1.1-b, p.1.2-w)
  have hspace : |p.1.2-w| ≤ 2 + |w-m| := by
    have hcell : |p.1.2-m| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr p.2.2.1)]
      linarith [p.2.2.2]
    have htri := abs_add_le (p.1.2-m) (m-w)
    rw [show p.1.2-m+(m-w) = p.1.2-w by ring, abs_sub_comm m w] at htri
    linarith
  have hq : q ∈ GreensCDRP.timeSpaceBox 2 (2 + |w-m|) := by
    dsimp [q, GreensCDRP.timeSpaceBox, GreensCDRP.timeOrderedQuadruples]
    have ht₀ := p.2.1.1
    have ht₁ := p.2.1.2
    have habs := abs_le.mp hspace
    simp only [mem_Icc]
    exact ⟨by linarith, ⟨by norm_num, by norm_num⟩,
      ⟨by linarith, by linarith⟩,
      ⟨by have := abs_nonneg (w-m); linarith, by have := abs_nonneg (w-m); linarith⟩,
      habs⟩
  have hs : ENNReal.ofReal (GreensCDRP.normalizedGreen (Z ω) 1 b w p.1.1 p.1.2
      (green_late_lt b m p).le) ≤
      greenBoxPowerSup 1 2 (2 + |w-m|) ((Z ω).comp (greenSpaceTimeShift b w)) := by
    have h := le_iSup (fun v : ↥(GreensCDRP.timeSpaceBox 2 (2 + |w-m|)) =>
      ENNReal.ofReal (((Z ω).comp (greenSpaceTimeShift b w)) (⟨v.1, v.2.1⟩, 1)) ^ (1 : ℝ))
      ⟨q, hq⟩
    simpa [greenBoxPowerSup, GreensCDRP.normalizedGreen, greenSpaceTimeShift, q] using h
  -- Reverse the late displacement using the exported heat symmetry.
  have hh := green_cell_heat_le (p.1.1-b) w m p.1.2 (by have := p.2.1.1; linarith)
    (by have := p.2.1.2; linarith) p.2.2
  have hsym : GreensCDRP.heat (p.1.1-b) (p.1.2-w) =
      GreensCDRP.heat (p.1.1-b) (w-p.1.2) :=
    GreensCDRP.heat_sub_comm _ _ _
  rw [GreensCDRP.greenFunction, ENNReal.ofReal_mul
    (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr (green_late_lt b m p)) _).le, hsym]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hh) hs

/-- The early and late connector first moments satisfy the translated box
moment estimate `greenBoxPowerSup_spaceTimeShift_first_moment_le` with the
short-heat envelope in aux0001, KE38. -/
theorem green_connector_first_moments_le_box
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ k : ℕ, 0 < k ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ t m u : ℝ,
      (∫⁻ ω, greenEarlySup Z t m ω u ∂P) ≤
        ENNReal.ofReal ((Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
          Real.exp (-(u-m)^2/2)) * (1 + A * ENNReal.ofReal ((2+|u-m|)^(3*k))) ∧
      (∫⁻ ω, greenLateSup Z t m ω u ∂P) ≤
        ENNReal.ofReal ((Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
          Real.exp (-(u-m)^2/2)) * (1 + A * ENNReal.ofReal ((2+|u-m|)^(3*k))) := by
  -- The translated box moment supplies a common exponent and constant at every center.
  obtain ⟨k, hk, A, hA, hmom⟩ :=
    greenBoxPowerSup_spaceTimeShift_first_moment_le P W hW Z hZ
  refine ⟨k, hk, A, hA, fun t m u => ?_⟩
  have hK : 1 < 2 + |u-m| := by have := abs_nonneg (u-m); linarith
  -- Continuous precomposition makes the translated field measurable.
  have hshift : Measurable (fun ω => (Z ω).comp (greenSpaceTimeShift t u)) :=
    (ContinuousMap.continuous_precomp (greenSpaceTimeShift t u)).measurable.comp hZ.1
  have hmeas : Measurable (fun ω => greenBoxPowerSup 1 2 (2 + |u-m|)
      ((Z ω).comp (greenSpaceTimeShift t u))) :=
    (measurable_greenBoxPowerSup 1 2 (2 + |u-m|)).comp hshift
  have hint : (∫⁻ ω, ENNReal.ofReal ((Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
      Real.exp (-(u-m)^2/2)) * greenBoxPowerSup 1 2 (2 + |u-m|)
        ((Z ω).comp (greenSpaceTimeShift t u)) ∂P) ≤
      ENNReal.ofReal ((Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1 *
        Real.exp (-(u-m)^2/2)) * (1 + A * ENNReal.ofReal ((2+|u-m|)^(3*k))) := by
    rw [lintegral_const_mul _ hmeas]
    exact mul_le_mul' le_rfl (hmom _ hK t u)
  -- Integrate each pointwise connector estimate and use the common moment bound.
  exact ⟨(lintegral_mono (green_early_sup_le_box Z t m u)).trans hint,
    (lintegral_mono (green_late_sup_le_box Z t m u)).trans hint⟩

private theorem green_connector_first_moments_le_gaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t m u : ℝ,
      (∫⁻ ω, greenEarlySup Z t m ω u ∂P) ≤
        C * ENNReal.ofReal (Real.exp (-(u - m) ^ 2 / 4)) ∧
      (∫⁻ ω, greenLateSup Z t m ω u ∂P) ≤
        C * ENNReal.ofReal (Real.exp (-(u - m) ^ 2 / 4)) := by
  obtain ⟨k, _, A, hA, hbox⟩ := green_connector_first_moments_le_box P W hW Z hZ
  obtain ⟨B, _, hB⟩ := green_polynomial_gaussian_bounded (3 * k)
  let H : ℝ := (Real.sqrt (Real.pi / 2))⁻¹ * Real.exp 1
  let C : ℝ≥0∞ := ENNReal.ofReal H * (1 + A) * ENNReal.ofReal B
  have hC : C < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hA⟩)) ENNReal.ofReal_lt_top
  refine ⟨C, hC, fun t m u => ?_⟩
  let Q : ℝ≥0∞ := ENNReal.ofReal ((2 + |u - m|) ^ (3 * k))
  let g : ℝ := Real.exp (-(u - m) ^ 2 / 4)
  -- Since the polynomial is at least one, it also absorbs the additive one.
  have hQ : 1 ≤ Q := by
    apply ENNReal.one_le_ofReal.mpr
    exact one_le_pow₀ (by linarith [abs_nonneg (u - m)])
  have hmoment : 1 + A * Q ≤ (1 + A) * Q := by
    rw [add_mul, one_mul]
    exact add_le_add hQ le_rfl
  -- Split the heat exponential and absorb the polynomial into one half.
  have hsplit : Real.exp (-(u - m) ^ 2 / 2) = g * g := by
    rw [← Real.exp_add]
    congr 1
    ring
  have habsorb : Q * ENNReal.ofReal g ≤ ENNReal.ofReal B := by
    dsimp [Q, g]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [sq_abs] using hB |u - m| (abs_nonneg _)
  have hbound : ENNReal.ofReal (H * Real.exp (-(u - m) ^ 2 / 2)) * (1 + A * Q) ≤
      C * ENNReal.ofReal g := by
    calc
      _ ≤ ENNReal.ofReal (H * Real.exp (-(u - m) ^ 2 / 2)) * ((1 + A) * Q) :=
        mul_le_mul' le_rfl hmoment
      _ = ENNReal.ofReal H * (1 + A) * (Q * ENNReal.ofReal g) * ENNReal.ofReal g := by
        rw [hsplit, ENNReal.ofReal_mul (by dsimp [H]; positivity),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ac_rfl
      _ ≤ C * ENNReal.ofReal g :=
        mul_le_mul' (mul_le_mul' le_rfl habsorb) le_rfl
  exact ⟨(hbox t m u).1.trans hbound, (hbox t m u).2.trans hbound⟩

private theorem green_middle_heat_le (a b x : ℝ) (hgap : 1 / 4 ≤ b - a) :
    GreensCDRP.heat (b - a) x ≤ (Real.sqrt (Real.pi / 2))⁻¹ := by
  have hpos : 0 < b - a := by linarith only [hgap]
  -- The maximum is at zero and the prefactor decreases with the cut gap.
  refine (GreensCDRP.heat_le_heat_zero hpos x).trans ?_
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos hpos]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  apply (inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))).2
  apply Real.sqrt_le_sqrt
  nlinarith only [hgap, Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hgap)]

/-- The expected exterior cell mass has Gaussian decay uniformly over the cuts and
cell centers in aux0001, KE38, by `green_exterior_slab_expectation_factorization` and
`green_exterior_gaussian_cutoff`. -/
theorem green_exterior_cell_mass_expectation_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ a b m m' d R : ℝ,
      1 / 4 ≤ b - a → 0 ≤ d → 0 ≤ R → |m| ≤ d → |m'| ≤ d → ∀ hab : a < b,
      (∫⁻ ω, greenExteriorCellMass Z a b m m' (d + R) hab ω ∂P) ≤
        A * ENNReal.ofReal (Real.exp (-c * R ^ 2)) := by
  obtain ⟨C, hC, hconnector⟩ := green_connector_first_moments_le_gaussian P W hW Z hZ
  let H := ENNReal.ofReal (Real.sqrt (Real.pi / 2))⁻¹
  let G := ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(1 / 4 / 2) * z ^ 2)) ∂volume
  have hG : G < ∞ := green_exterior_gaussian_prefactor_lt_top (1 / 4) (by norm_num)
  -- The two connector constants, middle heat maximum and squared cutoff prefactor are finite.
  have hCH : C ^ 2 * H < ∞ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) ENNReal.ofReal_lt_top
  refine ⟨1 / 8, by norm_num, C ^ 2 * H * G ^ 2,
    ENNReal.mul_lt_top hCH (ENNReal.pow_lt_top hG), ?_⟩
  intro a b m m' d R hgap hd hR hm hm' hab
  let μ := (volume.prod volume).restrict
    ((Icc (-(d + R)) (d + R) ×ˢ Icc (-(d + R)) (d + R))ᶜ)
  let f (ω : Ω) (p : ℝ × ℝ) := greenEarlySup Z a m ω p.1 *
    ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) *
    greenLateSup Z b m' ω p.2
  let g (p : ℝ × ℝ) := ENNReal.ofReal
    (Real.exp (-(1 / 4) * ((p.1 - m) ^ 2 + (p.2 - m') ^ 2)))
  have hf : Measurable (Function.uncurry f) :=
    measurable_exterior_integrand P W hW Z hZ a b m m' hab
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hpoint (p : ℝ × ℝ) : (∫⁻ ω, f ω p ∂P) ≤ C ^ 2 * H * g p := by
    -- Factor the expectation over the independent slabs.
    have hfactor : (∫⁻ ω, f ω p ∂P) =
        (∫⁻ ω, greenEarlySup Z a m ω p.1 ∂P) *
        (∫⁻ ω, greenLateSup Z b m' ω p.2 ∂P) *
        ENNReal.ofReal (GreensCDRP.heat (b - a) (p.2 - p.1)) := by
      simpa only [f, mul_right_comm] using
        green_exterior_slab_expectation_factorization P W hW Z hZ a b m m' p.1 p.2 hab
    rw [hfactor]
    -- Apply the two centered connector bounds and the uniform middle heat bound.
    calc
      _ ≤ (C * ENNReal.ofReal (Real.exp (-(p.1 - m) ^ 2 / 4))) *
          (C * ENNReal.ofReal (Real.exp (-(p.2 - m') ^ 2 / 4))) * H :=
        mul_le_mul' (mul_le_mul' (hconnector a m p.1).1 (hconnector b m' p.2).2)
          (ENNReal.ofReal_le_ofReal (green_middle_heat_le a b _ hgap))
      _ = C ^ 2 * H * g p := by
        have hexp : Real.exp (-(p.1 - m) ^ 2 / 4) * Real.exp (-(p.2 - m') ^ 2 / 4) =
            Real.exp (-(1 / 4) * ((p.1 - m) ^ 2 + (p.2 - m') ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [g]
        rw [← hexp, ENNReal.ofReal_mul (Real.exp_pos _).le, pow_two C]
        ac_rfl
  have hcut : (∫⁻ p, g p ∂μ) ≤ ENNReal.ofReal (Real.exp (-(1 / 8) * R ^ 2)) * G ^ 2 := by
    simpa only [μ, g, G, add_comm R d, show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num] using
      green_exterior_gaussian_cutoff (1 / 4) R d m m' (by norm_num) hR hd hm hm'
  -- Tonelli puts expectation inside the restricted spatial integral. Apply the centered cutoff.
  change (∫⁻ ω, ∫⁻ p, f ω p ∂μ ∂P) ≤ _
  calc
    _ = ∫⁻ p, ∫⁻ ω, f ω p ∂P ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ ≤ ∫⁻ p, C ^ 2 * H * g p ∂μ := lintegral_mono hpoint
    _ = C ^ 2 * H * (∫⁻ p, g p ∂μ) := lintegral_const_mul _ hg
    _ ≤ C ^ 2 * H * (ENNReal.ofReal (Real.exp (-(1 / 8) * R ^ 2)) * G ^ 2) :=
      mul_le_mul' le_rfl hcut
    _ = _ := by ac_rfl

end KPZErgodicity
