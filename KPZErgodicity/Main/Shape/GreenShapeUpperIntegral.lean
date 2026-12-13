module

public import KPZErgodicity.Main.Shape.GreenShapeUpperIntegrand

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

private theorem upper_green_continuous (z : GreensCDRP.NormalizedGreenFunction)
    {α : Type*} [TopologicalSpace α] {s t : ℝ} (hst : s < t)
    (x y : α → ℝ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a => GreensCDRP.greenFunction z 1 s (x a) t (y a) hst) := by
  apply ((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).comp (hy.sub hx)).mul
  exact z.continuous.comp
    (((continuous_const.prodMk (hx.prodMk (continuous_const.prodMk hy))).subtype_mk
      (fun _ => hst.le)).prodMk continuous_const)

/-- The cell integral estimate `green-upper-cell-integral` integrates
`green_upper_integrand_bound_ae`, using positivity from `green_lower_crossing_ae`. -/
theorem green_upper_cell_integral_bound_ae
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
      (∫ p in U ×ˢ V, F p ∂(volume.prod volume)) ≤
        ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
          α * (b - a) - E (i + 1) j)) *
          (∫ u in U, Real.exp (E u j)) *
          (∫ w in V, Real.exp (E (i + 1) w)) := by
  -- Both estimates hold for every choice of parameters on one event.
  filter_upwards [green_upper_integrand_bound_ae P W hW Z hZ,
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
  let K := (2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
    α * (b - a) - E (i + 1) j)
  -- Positivity makes the logarithmic slices continuous.
  have hpos (p q : ℝ) : 0 < GreensCDRP.greenFunction (Z ω) 1 a p b q hab :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
      (hp.1 ⟨(a, p, b, q), hab.le⟩)
  have hlog1 : Continuous (fun u => Real.log (GreensCDRP.greenFunction (Z ω) 1 a u b j hab)) :=
    (upper_green_continuous (Z ω) hab id (fun _ => j) continuous_id continuous_const).log
      (fun u => (hpos u j).ne')
  have hlog2 : Continuous (fun w => Real.log (GreensCDRP.greenFunction (Z ω) 1 a (i + 1) b w hab)) :=
    (upper_green_continuous (Z ω) hab (fun _ => i + 1) id continuous_const continuous_id).log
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
      (upper_green_continuous (Z ω) hab Prod.fst Prod.snd continuous_fst continuous_snd)
  -- Compactness gives integrability of the integrand and both slices.
  have hFi : IntegrableOn F (U ×ˢ V) (volume.prod volume) :=
    hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : IntegrableOn (fun u => Real.exp (E u j)) U := hE1.integrableOn_Icc
  have h2 : IntegrableOn (fun w => Real.exp (E (i + 1) w)) V := hE2.integrableOn_Icc
  have hmajor : IntegrableOn (fun p : ℝ × ℝ => K * Real.exp (E p.1 j) *
      Real.exp (E (i + 1) p.2)) (U ×ˢ V) (volume.prod volume) :=
    (((hE1.comp continuous_fst).const_mul K).mul (hE2.comp continuous_snd)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hFi, h1, h2, ?_⟩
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

end KPZErgodicity

end
