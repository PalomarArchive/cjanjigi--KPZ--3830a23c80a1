module

public import KPZErgodicity.Main.Shape.GreenShapeLowerCK
public import KPZErgodicity.Main.Shape.GreenShapeUpperGeometry

/-! Upper cell crossing from `green_lower_crossing_ae` and
`green_upper_corner_abs_le_two`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The upper cell estimate for `thm:Z-cont` uses the corner correction in `aux0003`. -/
theorem green_upper_crossing_cell_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (a b : ℝ) (hab : a < b) (i j u w α : ℝ),
      u ∈ Set.Icc i (i + 1) → w ∈ Set.Icc j (j + 1) →
      let E := fun x y => Real.log (GreensCDRP.greenFunction (Z ω) 1 a x b y hab) -
        α * (b - a) + (y - x) ^ 2 / (2 * (b - a))
      E u w ≤ E (i + 1) w + E u j - E (i + 1) j + 1 / (b - a) := by
  -- Positivity and crossing hold simultaneously for all endpoints.
  filter_upwards [green_lower_crossing_ae P W hW Z hZ] with ω hω
  obtain ⟨hz, hc⟩ := hω
  intro a b hab i j u w α hu hw
  have hp (x y : ℝ) : 0 < GreensCDRP.greenFunction (Z ω) 1 a x b y hab :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
      (hz ⟨(a, x, b, y), hab.le⟩)
  have hcross := hc a b hab u j (i + 1) w hu.2 hw.1
  -- Take logarithms using the positivity of every factor.
  have hlog := Real.log_le_log (div_pos (mul_pos (hp u w) (hp (i + 1) j))
    (hp u j)) hcross
  rw [Real.log_div (mul_pos (hp u w) (hp (i + 1) j)).ne' (hp u j).ne',
    Real.log_mul (hp u w).ne' (hp (i + 1) j).ne'] at hlog
  -- The quadratic corner correction is bounded on the closed unit cells.
  have hcorner := (abs_le.mp (green_upper_corner_abs_le_two i j u w hu hw)).1
  have hd : 0 < 2 * (b - a) := by linarith only [hab]
  have hquad : - (1 / (b - a)) ≤
      ((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2 - (w - u) ^ 2) /
        (2 * (b - a)) := by
    apply (le_div_iff₀ hd).2
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp
    linarith only [hcorner]
  dsimp only
  rw [show w - (i + 1) = w - i - 1 by ring,
    show j - (i + 1) = j - i - 1 by ring]
  rw [sub_div, sub_div, add_div] at hquad
  linarith only [hlog, hquad]

end KPZErgodicity

end
