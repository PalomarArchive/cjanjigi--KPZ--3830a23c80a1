module

public import KPZErgodicity.Frozen.AppendixC.InitialData.WZeroTail
public import KPZErgodicity.Frozen.AppendixC.InitialData.G3
public import KPZErgodicity.Frozen.AppendixC.InitialData.LocallyBoundedLog
public import KPZErgodicity.Frozen.AppendixC.InitialData.StationaryDatum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compact integrability and the zero-slope stationary tail condition. -/

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter

/-- A measurable positive profile with locally bounded logarithm is locally
integrable, as used for stationary data in `specialW` (Q7). -/
theorem locallyIntegrable_of_locally_bounded_log
    (g : ℝ → PositiveReal) (hg : Measurable g) (hl : locally_bounded_log g) :
    LocallyIntegrable (fun x => (g x : ℝ)) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  -- Exponentiate the compact logarithmic bound to obtain a constant majorant.
  obtain ⟨M, hM⟩ := hl K hK
  refine Measure.integrableOn_of_bounded hK.measure_ne_top
    hg.subtype_val.aestronglyMeasurable (M := Real.exp M) ?_
  exact (ae_restrict_mem hK.measurableSet).mono fun x hx => by
    change ‖(g x : ℝ)‖ ≤ Real.exp M
    rw [Real.norm_eq_abs, abs_of_pos (g x).property]
    rw [← Real.exp_log (g x).property]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM x hx))

/-- The compact core in `specialW` has positive finite mass. -/
theorem positive_finite_core
    (g : ℝ → PositiveReal) (hg : Measurable g)
    (hl : locally_bounded_log g) (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun x => (g x : ℝ)) (Icc (-c) c) volume ∧
    0 < ∫ x in Icc (-c) c, (g x : ℝ) := by
  have hint := (locallyIntegrable_of_locally_bounded_log g hg hl).integrableOn_isCompact
    (k := Icc (-c) c) isCompact_Icc
  refine ⟨hint, ?_⟩
  -- Strict positivity on the whole interval makes its mass positive.
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (g x).property.le)) hint).2
  have hs : Function.support (fun x => (g x : ℝ)) = univ := by
    ext x
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt (g x).property
  rw [hs, univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (by linarith)


private theorem limsup_nonpos_iff {α : Type*} (l : Filter α) (f : α → EReal) :
    Filter.limsup f l ≤ 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, f a ≤ (ε : EReal) := by
  constructor
  · intro h ε hε
    exact ((Filter.limsup_le_iff').mp h) ε (by exact_mod_cast hε)
  · intro h
    apply (Filter.limsup_le_iff').mpr
    intro y hy
    obtain ⟨ε, hε, hεy⟩ := EReal.exists_between_coe_real hy
    exact (h ε (by exact_mod_cast hε)).mono fun _ ha => ha.trans hεy.le

/-- The exterior condition at zero slope is exactly `G3` in `specialW`. -/
theorem zero_tail_iff
    (g : ℝ → PositiveReal) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ,
      0 < δ → δ ≤ δ₀ → w_zero_tail (stationaryDatum g) δ) ↔ g3 g := by
  constructor
  · rintro ⟨δ, hδ, htail⟩
    rw [g3, limsup_nonpos_iff]
    intro ε hε
    -- Evaluate the exterior estimate at the inverse ray r = -|x| / δ.
    have he := (limsup_nonpos_iff _ _).mp (htail δ hδ le_rfl)
      (ε * δ / (δ + 1)) (by positivity)
    change ∀ᶠ r in comap (fun r : NegativeReal => (r : ℝ)) atBot, _ at he
    rw [eventually_comap, eventually_atBot] at he
    obtain ⟨R, hR⟩ := he
    rw [eventually_comap, eventually_atTop]
    refine ⟨max 1 (-R * δ), ?_⟩
    intro b hb x hx
    have hxpos : 0 < |(x : ℝ)| := abs_pos.mpr x.property
    have hrneg : -|(x : ℝ)| / δ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hxpos) hδ
    let r : NegativeReal := ⟨-|(x : ℝ)| / δ, hrneg⟩
    have hrR : (r : ℝ) ≤ R := by
      dsimp [r]
      apply (div_le_iff₀ hδ).mpr
      have := (le_max_right 1 (-R * δ)).trans hb
      nlinarith
    have hest := hR r hrR r rfl
    have hrabs : |(r : ℝ)| = |(x : ℝ)| / δ := by
      dsimp [r]
      rw [abs_of_neg hrneg, neg_div, neg_neg]
    have hregion : δ * |(r : ℝ)| ≤ |(x : ℝ)| := by
      rw [hrabs, mul_div_cancel₀ _ (ne_of_gt hδ)]
    have hval := (le_iSup_of_le (x : ℝ) (le_iSup_of_le hregion le_rfl)).trans hest
    change ((Real.log (g x : ℝ) / (|(r : ℝ)| + |(x : ℝ)|) : ℝ) : EReal) ≤ _ at hval
    have hreal : Real.log (g x : ℝ) / (|(r : ℝ)| + |(x : ℝ)|) ≤ ε * δ / (δ + 1) := by
      exact_mod_cast hval
    have hden : 0 < |(r : ℝ)| + |(x : ℝ)| := by positivity
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ hxpos).mpr
    have hmul := (div_le_iff₀ hden).mp hreal
    rw [hrabs] at hmul
    have heq : ε * δ / (δ + 1) * (|(x : ℝ)| / δ + |(x : ℝ)|) = ε * |(x : ℝ)| := by
      field_simp
      ring
    exact hmul.trans_eq heq
  · intro h
    refine ⟨1, zero_lt_one, ?_⟩
    intro δ hδ _
    rw [w_zero_tail, limsup_nonpos_iff]
    intro ε hε
    -- G3 controls every exterior once its inner radius has escaped the compact core.
    have he := (limsup_nonpos_iff _ _).mp h ε hε
    rw [eventually_comap, eventually_atTop] at he
    obtain ⟨R, hR⟩ := he
    change ∀ᶠ r in comap (fun r : NegativeReal => (r : ℝ)) atBot, _
    rw [eventually_comap, eventually_atBot]
    refine ⟨-(max R 1) / δ, ?_⟩
    intro b hb r hr
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    have hrabs : |(r : ℝ)| = -(r : ℝ) := abs_of_neg r.property
    have hlarge : max R 1 ≤ δ * |(r : ℝ)| := by
      rw [hrabs, hr] at *
      have := (le_div_iff₀ hδ).mp hb
      nlinarith
    have hxpos : 0 < |x| := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1)
      ((le_max_right R 1).trans (hlarge.trans hx))
    have hxne : x ≠ 0 := abs_pos.mp hxpos
    have hval := hR |x| ((le_max_left R 1).trans (hlarge.trans hx)) ⟨x, hxne⟩ rfl
    have hreal : Real.log (g x : ℝ) / |x| ≤ ε := by exact_mod_cast hval
    apply EReal.coe_le_coe_iff.mpr
    change Real.log (g x : ℝ) / (|(r : ℝ)| + |x|) ≤ ε
    apply (div_le_iff₀ (by positivity)).mpr
    exact ((div_le_iff₀ hxpos).mp hreal).trans (by nlinarith [abs_nonneg (r : ℝ)])

end KPZErgodicity.AppendixC
