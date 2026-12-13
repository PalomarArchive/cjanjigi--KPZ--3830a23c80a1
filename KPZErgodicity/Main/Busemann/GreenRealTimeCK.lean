module

public import KPZErgodicity.Main.Busemann.GreenRealTimeLimit

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- Rational testing and Chapman–Kolmogorov give an integrable weighted mass
with a finite eventual bound (`cor:what->w`, `eq:buslimhat`). -/
theorem green_real_time_weighted_mass_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (lam : ℚ) (b : ContinuousCocycle),
      is_dense_green_ratio_limit (Z ω) lam b →
      ∀ (d e : ℚ) (hde : (d : ℝ) < e),
      ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (hrd : -((n : ℝ) + 1) < (d : ℝ))
          (hr0 : -((n : ℝ) + 1) < 0),
          Integrable (fun u : ℝ =>
            (GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) d u hrd /
              GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
                ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0) *
              GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde) ∧
          (∫ u : ℝ, (GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) d u hrd /
              GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
                ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0) *
              GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde) =
            GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) e 0 (hrd.trans hde) /
              GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
                ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0 ∧
          (∫ u : ℝ, (GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) d u hrd /
              GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
                ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0) *
              GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde) ≤ M := by
  filter_upwards [green_chapman_kolmogorov_ae Ω P W hW Z hZ] with ω hck
  intro lam b hlim d e hde
  -- Rational testing bounds the terminal ratio on a tail.
  obtain ⟨v, hv, hvlim⟩ := hlim (((0 : ℚ), 0), (e, 0))
  let L := Real.exp (b (rationalCocycleEndpoint (((0 : ℚ), 0), (e, 0))))
  have hL : 0 < L := Real.exp_pos _
  have hbound : ∀ᶠ n in atTop, v n < L + 1 :=
    hvlim.eventually (gt_mem_nhds (lt_add_one L))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.and hbound)
  refine ⟨L + 1, by linarith, N, ?_⟩
  intro n hn hrd hr0
  obtain ⟨hsource, hbound⟩ := hN n hn
  obtain ⟨_, _, _, he⟩ := hsource
  -- CK gives both integrability and the exact weighted mass.
  obtain ⟨hi, hckeq⟩ := hck (-((n : ℝ) + 1))
    ((lam : ℝ) * ((n : ℝ) + 1)) d e 0 hrd hde
  have hi' := hi.div_const (GreensCDRP.greenFunction (Z ω) 1
    (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0)
  constructor
  · simpa only [AppendixC.green, div_mul_eq_mul_div, mul_comm (GreensCDRP.greenFunction (Z ω) 1 (d : ℝ) _ (e : ℝ) 0 hde)] using hi'
  · have heq : (∫ u : ℝ, (GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) d u hrd /
          GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
            ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0) *
          GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde) =
        GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) e 0 (hrd.trans hde) /
          GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
            ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0 := by
      simp only [div_mul_eq_mul_div, integral_div]
      rw [show (fun u : ℝ => GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1)) d u hrd * GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde) = (fun u => AppendixC.green (Z ω) d u e 0 hde * AppendixC.green (Z ω) (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1)) d u hrd) from by funext u; exact mul_comm _ _, ← hckeq]
      rfl
    refine ⟨heq, ?_⟩
    rw [heq]
    rw [he] at hbound
    simpa only [AppendixC.green, Rat.cast_zero] using hbound.le


/-- The normalized CDRP Green profiles are eventually equicontinuous in the
terminal time, uniformly over the remote source sequence. The proof combines
`green_short_gap_ratio_uniform_time` with the CK mass bound
(`cor:what->w`, `eq:buslimhat`). -/
theorem green_real_time_equicontinuous_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (lam : ℚ) (b : ContinuousCocycle),
      is_dense_green_ratio_limit (Z ω) lam b →
      ∀ (d e : ℚ) (t y : ℝ), (d : ℝ) < t → t < (e : ℝ) →
        (e : ℝ) - (d : ℝ) < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
        ∀ n : ℕ, N ≤ n → ∀ (t' : ℝ)
          (hr0 : -((n : ℝ) + 1) < 0) (hrt : -((n : ℝ) + 1) < t)
          (hrt' : -((n : ℝ) + 1) < t') (_hdt' : (d : ℝ) < t'),
          |t' - t| < δ →
          |GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) t' y hrt' /
              GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
                ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0 -
            GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
              ((lam : ℝ) * ((n : ℝ) + 1)) t y hrt /
              GreensCDRP.greenFunction (Z ω) 1 (-((n : ℝ) + 1))
                ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 hr0| < ε := by
  filter_upwards [green_real_time_weighted_mass_ae P W hW Z hZ,
    green_chapman_kolmogorov_ae Ω P W hW Z hZ,
    green_short_gap_ratio_uniform_time P W hW Z hZ,
    green_short_gap_log_eventually_lt P W hW Z hZ] with ω hmass hck hshort hpositive
  obtain ⟨hz, _⟩ := hpositive
  intro lam b hlim d e t y hdt hte hgap ε hε
  have hde : (d : ℝ) < e := hdt.trans hte
  -- Rational testing bounds the weighted mass on a tail.
  obtain ⟨M, hM, N₁, hN₁⟩ := hmass lam b hlim d e hde
  -- Uniform quotient control uses a strict margin in the final estimate.
  obtain ⟨δ, hδ, hδq⟩ := hshort d t e y hdt hte hgap
    (ε / (2 * M)) (by positivity)
  have htail : ∀ᶠ n : ℕ in atTop, -((n : ℝ) + 1) < (d : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_gt_atTop (-(d : ℝ)))
    filter_upwards [h] with n hn
    linarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 htail
  refine ⟨δ, hδ, max N₁ N₂, ?_⟩
  intro n hn t' hr0 hrt hrt' hdt' ht'
  have hrd := hN₂ n ((le_max_right _ _).trans hn)
  let r : ℝ := -((n : ℝ) + 1)
  let v : ℝ := (lam : ℝ) * ((n : ℝ) + 1)
  let A : ℝ → ℝ := fun u => GreensCDRP.greenFunction (Z ω) 1 r v d u hrd /
    GreensCDRP.greenFunction (Z ω) 1 r v 0 0 hr0
  let K : ℝ → ℝ := fun u => GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde
  let F : ℝ → ℝ := fun u => GreensCDRP.greenFunction (Z ω) 1 d u t' y hdt'
  let H : ℝ → ℝ := fun u => GreensCDRP.greenFunction (Z ω) 1 d u t y hdt
  have gpos (s x q z : ℝ) (hsq : s < q) :
      0 < GreensCDRP.greenFunction (Z ω) 1 s x q z hsq :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsq) _) (hz ⟨(s,x,q,z), hsq.le⟩)
  have hA (u : ℝ) : 0 ≤ A u := (div_pos (gpos r v d u hrd) (gpos r v 0 0 hr0)).le
  have hK (u : ℝ) : 0 < K u := gpos d u e 0 hde
  -- CK and integrability identify the normalized terminal values.
  have hCK (q : ℝ) (hdq : (d : ℝ) < q) :
      Integrable (fun u => A u * GreensCDRP.greenFunction (Z ω) 1 d u q y hdq) ∧
      (∫ u, A u * GreensCDRP.greenFunction (Z ω) 1 d u q y hdq) =
        GreensCDRP.greenFunction (Z ω) 1 r v q y (hrd.trans hdq) /
          GreensCDRP.greenFunction (Z ω) 1 r v 0 0 hr0 := by
    obtain ⟨hi, he⟩ := hck r v d q y hrd hdq
    have hi' := hi.div_const (GreensCDRP.greenFunction (Z ω) 1 r v 0 0 hr0)
    constructor
    · simpa only [A, AppendixC.green, div_mul_eq_mul_div,
        mul_comm (GreensCDRP.greenFunction (Z ω) 1 (d : ℝ) _ q y hdq)] using hi'
    · simp only [A, div_mul_eq_mul_div, integral_div]
      rw [show (fun u : ℝ => GreensCDRP.greenFunction (Z ω) 1 r v d u hrd *
          GreensCDRP.greenFunction (Z ω) 1 d u q y hdq) =
          (fun u => AppendixC.green (Z ω) d u q y hdq *
            AppendixC.green (Z ω) r v d u hrd) from by funext u; exact mul_comm _ _, ← he]
      rfl
  have hF := hCK t' hdt'
  have hH := hCK t hdt
  have hmass' := hN₁ n ((le_max_left _ _).trans hn) hrd hr0
  have hIK : Integrable (fun u => A u * K u) := hmass'.1
  have hmassbound : (∫ u, A u * K u) ≤ M := hmass'.2.2
  have hIF : Integrable (fun u => A u * F u) := hF.1
  have hIH : Integrable (fun u => A u * H u) := hH.1
  have hdiff : Integrable (fun u => A u * F u - A u * H u) := hIF.sub hIH
  have hpoint (u : ℝ) : |A u * F u - A u * H u| ≤
      (ε / (2 * M)) * (A u * K u) := by
    have hq := (hδq u t' hdt' ht').le
    change |F u / K u - H u / K u| ≤ ε / (2 * M) at hq
    have hq' : |F u - H u| ≤ (ε / (2 * M)) * K u := by
      rw [← sub_div, abs_div, abs_of_pos (hK u)] at hq
      exact (div_le_iff₀ (hK u)).mp hq
    rw [← mul_sub, abs_mul, abs_of_nonneg (hA u)]
    nlinarith only [mul_le_mul_of_nonneg_left hq' (hA u)]
  -- Integrate the controlled difference against the nonnegative CK mass.
  have hbound : (∫ u, |A u * F u - A u * H u|) ≤
      (ε / (2 * M)) * M := by
    calc
      (∫ u, |A u * F u - A u * H u|) ≤
          ∫ u, (ε / (2 * M)) * (A u * K u) :=
        integral_mono hdiff.abs (hIK.const_mul _) hpoint
      _ = (ε / (2 * M)) * (∫ u, A u * K u) := integral_const_mul _ _
      _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left hmassbound (by positivity)
  have hidentity : (∫ u, A u * F u - A u * H u) =
      GreensCDRP.greenFunction (Z ω) 1 r v t' y hrt' /
          GreensCDRP.greenFunction (Z ω) 1 r v 0 0 hr0 -
        GreensCDRP.greenFunction (Z ω) 1 r v t y hrt /
          GreensCDRP.greenFunction (Z ω) 1 r v 0 0 hr0 := by
    rw [integral_sub hIF hIH, hF.2, hH.2]
  rw [← hidentity]
  calc
    |∫ u, A u * F u - A u * H u| ≤ ∫ u, |A u * F u - A u * H u| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => A u * F u - A u * H u)
    _ ≤ (ε / (2 * M)) * M := hbound
    _ < ε := by field_simp; linarith

end KPZErgodicity

end
