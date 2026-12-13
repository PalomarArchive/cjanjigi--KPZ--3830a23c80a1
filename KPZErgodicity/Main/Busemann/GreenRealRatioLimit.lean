module

public import KPZErgodicity.Main.Busemann.GreenRealLimit
public import KPZErgodicity.Main.Busemann.GreenRealTimeCK
import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The normalized Green ratio with reference (0,0) converges at every real
terminal time and position, simultaneously on one event. This transfers
`green_ratio_limit_real_space` using `green_real_time_equicontinuous_ae`
(`cor:what->w`, `eq:buslimhat`). -/
theorem green_real_time_normalized_limit_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (lam : ℚ) (b : ContinuousCocycle),
      is_dense_green_ratio_limit (Z ω) lam b → ∀ t y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio (Z ω) (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) 0 0 t y (v n)) ∧
        Tendsto v atTop (nhds (Real.exp (b (((0 : ℝ), 0), (t, y))))) := by
  -- Intersect the field events before choosing any parameters.
  filter_upwards [green_real_time_equicontinuous_ae P W hW Z hZ,
    green_chapman_kolmogorov_ae Ω P W hW Z hZ,
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ] with ω heq hck hg
  intro lam b hlim t y
  obtain ⟨d, hdt0, hdt⟩ := exists_rat_btwn (show t - 1 / 2 < t by linarith)
  obtain ⟨e, hte, hte0⟩ := exists_rat_btwn (show t < t + 1 / 2 by linarith)
  have hgap : (e : ℝ) - (d : ℝ) < 1 := by linarith
  let r : ℕ → ℝ := fun n => -((n : ℝ) + 1)
  let z : ℕ → ℝ := fun n => (lam : ℝ) * ((n : ℝ) + 1)
  let v : ℕ → ℝ := fun n => if h : r n < 0 ∧ r n < t then
    AppendixC.green (Z ω) (r n) (z n) t y h.2 /
      AppendixC.green (Z ω) (r n) (z n) 0 0 h.1 else 0
  have htail (a : ℝ) : ∀ᶠ n : ℕ in atTop, r n < a := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-a)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [r]
    linarith
  have hpos (n : ℕ) (h : r n < 0) : 0 < AppendixC.green (Z ω) (r n) (z n) 0 0 h := by
    have hp := hg 1 (by decide) (r n) 0 h 1 (fun _ => 0) (fun _ => z n)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green (Z ω) (r n) (z n) 0 0 h)) at hp
    rw [Matrix.det_fin_one] at hp
    exact hp
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [htail 0, htail t] with n hn0 hnt
    refine ⟨hn0, hnt, hpos n hn0, ?_⟩
    dsimp only [v]
    rw [dite_eq_left (show r n < 0 ∧ r n < t from ⟨hn0, hnt⟩)]
  · -- Rational testing and equicontinuity transfer the limit to real times.
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, N, hN⟩ := heq lam b hlim d e t y hdt hte hgap (ε / 3) (by positivity)
    have hc : Continuous (fun u : ℝ => Real.exp (b (((0 : ℝ), 0), (u, y)))) :=
      Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp (hc.continuousAt) (ε / 3) (by positivity)
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show t - min (min δ η) (t - d) < t by linarith [lt_min (lt_min hδ hη) (sub_pos.mpr hdt)])
    have hqt : |(q : ℝ) - t| < δ := by rw [abs_of_neg (by linarith)]; linarith [min_le_left (min δ η) (t - d), min_le_left δ η]
    have hqc : |(q : ℝ) - t| < η := by rw [abs_of_neg (by linarith)]; linarith [min_le_left (min δ η) (t - d), min_le_right δ η]
    obtain ⟨w, hw, hwlim⟩ := green_ratio_limit_real_space (Z ω) hg hck lam b hlim 0 q 0 y
    have hclose : ∀ᶠ n in atTop, dist (w n) (Real.exp (b (((0 : ℝ), 0), ((q : ℝ), y)))) < ε / 3 :=
      by simpa only [Rat.cast_zero] using hwlim.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))
    have hct := hηc (x := (q : ℝ)) (by simpa only [Real.dist_eq] using hqc)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (hw.and (hclose.and ((htail 0).and ((htail t).and (htail (q : ℝ))))))
    refine ⟨max N N', ?_⟩
    intro n hn
    obtain ⟨hwn, hclose, hn0, hnt, hnq⟩ := hN' n ((le_max_right _ _).trans hn)
    obtain ⟨_, _, _, hwval⟩ := hwn
    have hdq : (d : ℝ) < q := by
      linarith [min_le_right (min δ η) (t - d)]
    have ht := hN n ((le_max_left _ _).trans hn) q hn0 hnt hnq hdq hqt
    dsimp only [v]
    rw [dite_eq_left (show r n < 0 ∧ r n < t from ⟨hn0, hnt⟩)]
    rw [hwval] at hclose
    simp only [Real.dist_eq, AppendixC.green, Rat.cast_zero] at hclose ht hct ⊢
    have htri := abs_sub_le (GreensCDRP.greenFunction (Z ω) 1 (r n) (z n) t y hnt /
      GreensCDRP.greenFunction (Z ω) 1 (r n) (z n) 0 0 hn0)
      (GreensCDRP.greenFunction (Z ω) 1 (r n) (z n) (q : ℝ) y hnq /
      GreensCDRP.greenFunction (Z ω) 1 (r n) (z n) 0 0 hn0)
      (Real.exp (b (((0 : ℝ), 0), ((q : ℝ), y))))
    have htri2 := abs_sub_le (GreensCDRP.greenFunction (Z ω) 1 (r n) (z n) t y hnt /
      GreensCDRP.greenFunction (Z ω) 1 (r n) (z n) 0 0 hn0)
      (Real.exp (b (((0 : ℝ), 0), ((q : ℝ), y))))
      (Real.exp (b (((0 : ℝ), 0), (t, y))))
    rw [abs_sub_comm] at ht
    linarith


private theorem ratio_compatibility
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (r v d t y : ℝ) (hrd : r < d) (hdt : d < t),
      Integrable (fun u : ℝ => AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd) ∧
      AppendixC.green g r v t y (hrd.trans hdt) =
        ∫ u : ℝ, AppendixC.green g d u t y hdt * AppendixC.green g r v d u hrd)
    (lam : ℚ) (b : ContinuousCocycle) (hlim : is_dense_green_ratio_limit g lam b)
    (s t x y : ℝ) :
    Real.exp (b (((0 : ℝ), 0), (t,y))) / Real.exp (b (((0 : ℝ), 0), (s,x))) =
      Real.exp (b ((s,x),(t,y))) := by
  have hrat (s t : ℚ) :
      Real.exp (b (((0 : ℝ), 0), ((t : ℝ),y))) /
        Real.exp (b (((0 : ℝ), 0), ((s : ℝ),x))) =
      Real.exp (b (((s : ℝ),x),((t : ℝ),y))) := by
    obtain ⟨v, hv, hvl⟩ := green_ratio_limit_real_space g hg hck lam b hlim 0 t 0 y
    obtain ⟨w, hw, hwl⟩ := green_ratio_limit_real_space g hg hck lam b hlim 0 s 0 x
    obtain ⟨u, hu, hul⟩ := green_ratio_limit_real_space g hg hck lam b hlim s t x y
    have he : (fun n => v n / w n) =ᶠ[atTop] u := by
      filter_upwards [hv, hw, hu] with n hn hm hk
      obtain ⟨_, _, h0, hvn⟩ := hn
      obtain ⟨_, _, _, hwn⟩ := hm
      obtain ⟨_, _, _, hun⟩ := hk
      rw [hvn, hwn, hun]
      exact div_div_div_cancel_right₀ (ne_of_gt h0) _ _
    have h := tendsto_nhds_unique_of_eventuallyEq (hvl.div hwl (Real.exp_ne_zero _)) hul he
    simpa only [Rat.cast_zero] using h
  have hc₁ (t : ℝ) : Continuous (fun s : ℝ =>
      Real.exp (b (((0 : ℝ),0),(t,y))) / Real.exp (b (((0 : ℝ),0),(s,x)))) := by
    apply continuous_const.div
    · exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
    · intro s; exact Real.exp_ne_zero _
  have hc₂ (s : ℝ) : Continuous (fun t : ℝ =>
      Real.exp (b (((0 : ℝ),0),(t,y))) / Real.exp (b (((0 : ℝ),0),(s,x)))) := by
    apply Continuous.div_const
    exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hc₃ (t : ℝ) : Continuous (fun s : ℝ => Real.exp (b ((s,x),(t,y)))) :=
    Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hc₄ (s : ℝ) : Continuous (fun t : ℝ => Real.exp (b ((s,x),(t,y)))) :=
    Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hr (q : ℚ) : ∀ s : ℝ,
      Real.exp (b (((0 : ℝ),0),((q : ℝ),y))) /
        Real.exp (b (((0 : ℝ),0),(s,x))) = Real.exp (b ((s,x),((q : ℝ),y))) := by
    have h := (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).equalizer
      (hc₁ q) (hc₃ q) (funext (fun p => hrat p q))
    exact congr_fun h
  have h := (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).equalizer
    (hc₂ s) (hc₄ s) (funext (fun q => hr q s))
  exact congr_fun h t

/-- Dense Green ratios converge at arbitrary real endpoints on one common
field event (`cor:what->w`, `eq:buslimhat`); the real-time transfer uses
`green_real_time_equicontinuous_ae`. -/
theorem green_ratio_limit_real_time_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (lam : ℚ) (b : ContinuousCocycle),
      is_dense_green_ratio_limit (Z ω) lam b → ∀ s t x y : ℝ,
      ∃ v : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, is_point_source_ratio (Z ω) (-((n : ℝ) + 1))
          ((lam : ℝ) * ((n : ℝ) + 1)) s x t y (v n)) ∧
        Tendsto v atTop (nhds (Real.exp (b ((s,x),(t,y))))) := by
  -- Event intersection precedes all parameter choices.
  filter_upwards [green_real_time_normalized_limit_ae P W hW Z hZ,
    green_chapman_kolmogorov_ae Ω P W hW Z hZ,
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ] with ω hn hck hg
  intro lam b hlim s t x y
  obtain ⟨v, hv, hvl⟩ := hn lam b hlim t y
  obtain ⟨w, hw, hwl⟩ := hn lam b hlim s x
  -- Quotient assembly uses the common positive reference kernel.
  refine ⟨fun n => v n / w n, ?_, ?_⟩
  · filter_upwards [hv, hw] with n hvn hwn
    obtain ⟨_, hrt, h0, hvn⟩ := hvn
    obtain ⟨_, hrs, _, hwn⟩ := hwn
    refine ⟨hrs, hrt, ?_, ?_⟩
    · have hp := hg 1 (by decide) _ _ hrs 1 (fun _ => x)
        (fun _ => (lam : ℝ) * ((n : ℝ) + 1))
        (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
        (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
        AppendixC.green (Z ω) (-((n : ℝ) + 1)) ((lam : ℝ) * ((n : ℝ) + 1)) s x hrs)) at hp
      rw [Matrix.det_fin_one] at hp
      exact hp
    · rw [hvn, hwn]
      exact div_div_div_cancel_right₀ (ne_of_gt h0) _ _
  · have h := hvl.div hwl (Real.exp_ne_zero _)
    rw [ratio_compatibility (Z ω) hg hck lam b hlim s t x y] at h
    exact h

end KPZErgodicity
end
