module

public import KPZErgodicity.Main.Shape.GreenDampedExhaustion
public import KPZErgodicity.Main.Shape.GreenUpperExteriorGaussian

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The exterior-cell estimate for `thm:Z-cont` transfers
`green_upper_damped_cell_integral_bound_ae` to the actual Green convolution and then
uses `green_upper_exterior_damped_sum_bound`. The latter is a deterministic bound;
the cell estimate supplies its integrability inputs, not conversely. -/
theorem green_upper_exterior_transfer_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (C K : ℝ), 0 ≤ C → 0 ≤ K →
      ∃ N : ℝ, ∀ (n s a b t x y α M : ℝ), N ≤ n → 1 ≤ n →
        |x| ≤ C*n → |y| ≤ C*n → 1 ≤ t-s →
        a-s ∈ Icc (1/4) (1/2) → t-b ∈ Icc (1/4) (1/2) →
        1/4 ≤ b-a → ∀ (hab : a < b),
        8*(C+1)*n ≤ M →
        let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
          α*(b-a) + (q-p)^2/(2*(b-a))
        (∀ p q, |E p q| ≤ K*(n+|p|+|q|+1)) →
        (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // M < max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
            Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ)+1) ×ˢ
              Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ)+1),
          ENNReal.ofReal (GreensCDRP.heat (t-b) (y-p.2) *
            GreensCDRP.heat (a-s) (p.1-x) *
            GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (α*(b-a)-(y-x)^2/(2*(t-s)))) := by
  classical
  -- The cell estimate and positivity hold simultaneously for every parameter.
  filter_upwards [green_upper_damped_cell_integral_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hc hp
  intro C K hC hK
  obtain ⟨N, hN⟩ := green_upper_exterior_damped_sum_bound C K hC hK
  refine ⟨N, ?_⟩
  intro n s a b t x y α M hn hn1 hx hy hd hs ht hm hab hM
  dsimp only
  intro hE
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α*(b-a) + (q-p)^2/(2*(b-a))
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t-b) (y-p.2) *
    GreensCDRP.heat (a-s) (p.1-x) * GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let D := fun ij : ℤ × ℤ => (2/Real.pi) * Real.exp (9-(y-x)^2/(4*(t-s)) + α*(b-a) -
    E ((ij.1 : ℝ)+1) (ij.2 : ℝ) - (((ij.1 : ℝ)-x)^2+((ij.2 : ℝ)-y)^2)/4) *
    (∫ u in Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1), Real.exp (E u (ij.2 : ℝ))) *
    (∫ w in Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1), Real.exp (E ((ij.1 : ℝ)+1) w))
  let cell := fun ij : ℤ × ℤ => Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1) ×ˢ
    Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1)
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    have hts : 0 < t-b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) ht.1
    have has : 0 < a-s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hs.1
    exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos hts _)
      (GreensCDRP.HeatKernel.heat_pos has _))
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
        (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩))).le
  -- Convert each real cell bound and retain both slice integrability certificates.
  have hcell (ij : ℤ × ℤ) :
      IntegrableOn (fun u => Real.exp (E u (ij.2 : ℝ))) (Icc (ij.1 : ℝ) ((ij.1 : ℝ)+1)) ∧
      IntegrableOn (fun w => Real.exp (E ((ij.1 : ℝ)+1) w)) (Icc (ij.2 : ℝ) ((ij.2 : ℝ)+1)) ∧
      (∫⁻ p in cell ij, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤ ENNReal.ofReal (D ij) := by
    have h := hc s a b t x y α hs ht hm hab ij.1 ij.2
    change IntegrableOn F (cell ij) (volume.prod volume) ∧ _ at h
    refine ⟨h.2.1, h.2.2.1, ?_⟩
    calc
      _ = ENNReal.ofReal (∫ p in cell ij, F p ∂(volume.prod volume)) :=
        (ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal (D ij) := ENNReal.ofReal_le_ofReal h.2.2.2.2
  have hsum := hN n s a b t x y α E hn hn1 hx hy hd hE
    (fun i j => (hcell (i,j)).1) (fun i j => (hcell (i,j)).2.1)
  -- Sum on the exterior subtype, then extend by zero to the larger cutoff.
  calc
    _ ≤ ∑' ij : {ij : ℤ × ℤ // M < max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
        ∫⁻ p in cell ij.1, ENNReal.ofReal (F p) ∂(volume.prod volume) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' ij : {ij : ℤ × ℤ // M < max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
        ENNReal.ofReal (D ij.1) := ENNReal.tsum_le_tsum (fun ij => (hcell ij.1).2.2)
    _ ≤ ∑' ij : ℤ × ℤ, if 8*(C+1)*n < max |(ij.1 : ℝ)| |(ij.2 : ℝ)| then
        ENNReal.ofReal (D ij) else 0 := by
      apply ENNReal.summable.tsum_le_tsum_of_inj (↑) Subtype.val_injective
        (fun _ _ => bot_le)
      · intro ij
        split_ifs with h
        · exact le_rfl
        · exact (h (lt_of_le_of_lt hM ij.2)).elim
      · exact ENNReal.summable
    _ ≤ _ := hsum

end KPZErgodicity

end
