module

public import KPZErgodicity.Main.Shape.GreenDampedCell

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The estimate `green-upper-damped-global` follows from
`green_upper_damped_cell_integral_bound_ae` by the integer-cell cover, as recorded in
run `KM-PROVE-DAMPED-EXHAUSTION/r1-terra-first`. -/
theorem green_upper_damped_global_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Set.Icc (1 / 4) (1 / 2) →
      t - b ∈ Set.Icc (1 / 4) (1 / 2) → 1 / 4 ≤ b - a →
      ∀ (hab : a < b),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
      let F := fun p : ℝ × ℝ =>
        GreensCDRP.heat (t - b) (y - p.2) * GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      let D := fun ij : ℤ × ℤ =>
        ((2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) +
          α * (b - a) - E ((ij.1 : ℝ) + 1) (ij.2 : ℝ) -
          (((ij.1 : ℝ) - x) ^ 2 + ((ij.2 : ℝ) - y) ^ 2) / 4)) *
          (∫ u in Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ) + 1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ) + 1), Real.exp (E ((ij.1 : ℝ) + 1) w))
      (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
        ∑' ij : ℤ × ℤ, ENNReal.ofReal (D ij) := by
  classical
  -- One event supplies every cell estimate and the Green-field positivity.
  filter_upwards [green_upper_damped_cell_integral_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hc hp
  intro s a b t x y α hs ht hm hab
  dsimp only
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
    GreensCDRP.heat (a - s) (p.1 - x) *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let D := fun ij : ℤ × ℤ =>
    ((2 / Real.pi) * Real.exp (9 - (y - x) ^ 2 / (4 * (t - s)) +
      α * (b - a) - E ((ij.1 : ℝ) + 1) (ij.2 : ℝ) -
      (((ij.1 : ℝ) - x) ^ 2 + ((ij.2 : ℝ) - y) ^ 2) / 4)) *
      (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ) + 1), Real.exp (E u (ij.2 : ℝ))) *
      (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ) + 1), Real.exp (E ((ij.1 : ℝ) + 1) w))
  let C := fun ij : ℤ × ℤ => Icc (ij.1 : ℝ) ((ij.1 : ℝ) + 1) ×ˢ
    Icc (ij.2 : ℝ) ((ij.2 : ℝ) + 1)
  -- Integer floors put every point in a closed cell.
  have hcover : (⋃ ij, C ij) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    simp only [mem_iUnion]
    refine ⟨(⌊p.1⌋, ⌊p.2⌋), ?_⟩
    exact ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    have hts : 0 < t - b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1
    have has : 0 < a - s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hs.1
    exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos hts _)
      (GreensCDRP.HeatKernel.heat_pos has _))
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
        (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩))).le
  -- Integrability and nonnegativity convert each real cell estimate.
  have hcell (ij : ℤ × ℤ) :
      (∫⁻ p in C ij, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
        ENNReal.ofReal (D ij) := by
    have h := hc s a b t x y α hs ht hm hab ij.1 ij.2
    change IntegrableOn F (C ij) (volume.prod volume) ∧ _ at h
    calc
      _ = ENNReal.ofReal (∫ p in C ij, F p ∂(volume.prod volume)) :=
        (ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal (D ij) := ENNReal.ofReal_le_ofReal h.2.2.2.2
  -- Countable subadditivity handles overlaps and permits an infinite sum.
  calc
    _ = ∫⁻ p in ⋃ ij, C ij, ENNReal.ofReal (F p) ∂(volume.prod volume) := by
      rw [hcover, Measure.restrict_univ]
    _ ≤ ∑' ij, ∫⁻ p in C ij, ENNReal.ofReal (F p) ∂(volume.prod volume) :=
      lintegral_iUnion_le C _
    _ ≤ _ := ENNReal.tsum_le_tsum hcell

end KPZErgodicity

end
