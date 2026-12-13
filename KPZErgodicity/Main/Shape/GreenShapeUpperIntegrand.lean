module

public import KPZErgodicity.Main.Shape.GreenShapeUpperCrossing

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The pointwise upper integrand estimate follows from
`green_upper_crossing_cell_ae`, `green_lower_crossing_ae`, and
`green_upper_integrand_heat`, simultaneously on all closed cells. -/
theorem green_upper_integrand_bound_ae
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
        (2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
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
  have hheat := green_upper_integrand_heat s a b t x y i j u w hs ht hm hu hw
  have hconn : 0 ≤ GreensCDRP.heat (t - b) (y - w) *
      GreensCDRP.heat (a - s) (u - x) := by
    apply mul_nonneg <;> apply (GreensCDRP.HeatKernel.heat_pos (by linarith only [hs.1, ht.1]) _).le
  calc
    _ ≤ (GreensCDRP.heat (t - b) (y - w) * GreensCDRP.heat (a - s) (u - x) *
      Real.exp (-((w - i - 1) ^ 2 + (j - u) ^ 2 - (j - i - 1) ^ 2) / (2 * (b - a)))) *
      Real.exp (4 + α * (b - a) + E (i + 1) w + E u j - E (i + 1) j) := by
        conv_rhs => rw [mul_assoc, ← Real.exp_add]
        convert mul_le_mul_of_nonneg_left hgreen' hconn using 1; congr 2; ring
    _ ≤ ((2 / Real.pi) * Real.exp (4 - (y - x) ^ 2 / (2 * (t - s)))) *
      Real.exp (4 + α * (b - a) + E (i + 1) w + E u j - E (i + 1) j) :=
        mul_le_mul_of_nonneg_right hheat (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end KPZErgodicity

end
