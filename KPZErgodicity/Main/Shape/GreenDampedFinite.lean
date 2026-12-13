module

public import KPZErgodicity.Main.Shape.GreenDampedExhaustion
public import KPZErgodicity.Main.Shape.GreenDampedSummable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The finite short-gap estimate `green-upper-damped-global` and
`green-upper-damped-series` combines `green_upper_damped_global_bound_ae` and
`green_damped_series_summable_ae`; see run `KM-PROVE-DAMPED-FINITE/r1-terra-first`. -/
theorem green_damped_finite_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Icc (1/4) (1/2) → t - b ∈ Icc (1/4) (1/2) →
      1/4 ≤ b - a → b - a ≤ 1 → ∀ (hab : a < b),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b-a) + (q-p)^2 / (2*(b-a))
      let F := fun p : ℝ × ℝ => GreensCDRP.heat (t-b) (y-p.2) *
        GreensCDRP.heat (a-s) (p.1-x) * GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      let D := fun ij : ℤ × ℤ =>
        (2 / Real.pi) * Real.exp (9 - (y-x)^2 / (4*(t-s)) + α*(b-a) -
          E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
          (((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2)/4) *
          (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))
      Summable D ∧ (∀ ij, IntegrableOn (fun u => Real.exp (E u (ij.2 : ℝ)))
        (Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1)) ∧
        IntegrableOn (fun w => Real.exp (E ((ij.1 : ℝ)+1) w))
        (Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1)) ∧ 0 ≤ D ij) ∧
      (∑' ij, ENNReal.ofReal (D ij)) = ENNReal.ofReal (∑' ij, D ij) ∧
      (∑' ij, ENNReal.ofReal (D ij)) < ⊤ ∧
      Integrable F (volume.prod volume) ∧
      (∫ p, F p ∂(volume.prod volume)) ≤ ∑' ij, D ij ∧
      (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
        ∑' ij, ENNReal.ofReal (D ij) := by
  classical
  -- Combine the simultaneous estimates and positivity.
  filter_upwards [green_upper_damped_global_bound_ae P W hW Z hZ,
    green_damped_series_summable_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hg hd hp
  intro s a b t x y α hs ht hm hgap hab
  dsimp only
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b-a) + (q-p)^2 / (2*(b-a))
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t-b) (y-p.2) *
    GreensCDRP.heat (a-s) (p.1-x) * GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let D := fun ij : ℤ × ℤ =>
    (2 / Real.pi) * Real.exp (9 - (y-x)^2 / (4*(t-s)) + α*(b-a) -
      E ((ij.1 : ℝ)+1) (ij.2 : ℝ) -
      (((ij.1 : ℝ)-x)^2 + ((ij.2 : ℝ)-y)^2)/4) *
      (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
      (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))
  have hseries := hd s a b t x y α hs ht hm hgap hab
  change Summable D ∧ _ at hseries
  have hext : (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
      ∑' ij, ENNReal.ofReal (D ij) := hg s a b t x y α hs ht hm hab
  have hn : ∀ ij, 0 ≤ D ij := fun ij => (hseries.2 ij).2.2
  have heq := (ENNReal.ofReal_tsum_of_nonneg hn hseries.1).symm
  have hfinite := hseries.1.tsum_ofReal_lt_top
  -- Continuity supplies measurability, while positivity removes the absolute value.
  have hgreen : Continuous (fun p : ℝ × ℝ =>
      GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) := by
    apply ((GreensCDRP.HeatKernel.continuous_heat_space (b-a)).comp
      (continuous_snd.sub continuous_fst)).mul
    exact (Z ω).continuous.comp
      (((continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd))).subtype_mk (fun _ => hab.le)).prodMk
          continuous_const)
  have hc : Continuous F := by
    exact (((GreensCDRP.HeatKernel.continuous_heat_space (t-b)).comp
      (continuous_const.sub continuous_snd)).mul
      ((GreensCDRP.HeatKernel.continuous_heat_space (a-s)).comp
        (continuous_fst.sub continuous_const))).mul hgreen
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    have hts : 0 < t-b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) ht.1
    have has : 0 < a-s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hs.1
    exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos hts _)
      (GreensCDRP.HeatKernel.heat_pos has _))
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
        (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩))).le
  have hi : Integrable F (volume.prod volume) :=
    (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hnonneg)).1 (ne_top_of_le_ne_top hfinite.ne hext)
  -- Convert the finite extended bound back to the real integral.
  have hreal : (∫ p, F p ∂(volume.prod volume)) ≤ ∑' ij, D ij := by
    have h := hext
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnonneg), heq] at h
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn)).1 h
  exact ⟨hseries.1, hseries.2, heq, hfinite, hi, hreal, hext⟩

end KPZErgodicity

end
