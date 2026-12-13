module

public import KPZErgodicity.Main.Busemann.OriginalRecoveryRational
public import KPZErgodicity.Main.Shape.GreenShortGapRatio
public import KPZErgodicity.Main.Busemann.GreenRealRatioLimit
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- Convergent endpoint ratios give an eventual bound over the whole compact
interval, by `green_compact_endpoint_bound` (`cor:what->w`, `eq:buslimhat`). -/
theorem green_ratio_eventually_bounded_on_compact
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (a v d r y : ℝ) (had : a < d) (hdr : d < r),
      Integrable (fun z : ℝ => AppendixC.green g d z r y hdr *
        AppendixC.green g a v d z had) ∧
      AppendixC.green g a v r y (had.trans hdr) =
        ∫ z : ℝ, AppendixC.green g d z r y hdr * AppendixC.green g a v d z had)
    (d r l h : ℝ) (hdr : d < r) (hlh : l ≤ h)
    (a v den vl vh : ℕ → ℝ) (L H : ℝ)
    (hvl : Tendsto vl atTop (nhds L)) (hvh : Tendsto vh atTop (nhds H))
    (hguard : ∀ᶠ n in atTop, ∃ had : a n < d, 0 < den n ∧
      vl n = AppendixC.green g (a n) (v n) r l (had.trans hdr) / den n ∧
      vh n = AppendixC.green g (a n) (v n) r h (had.trans hdr) / den n) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ (had : a n < d) (w : ℝ),
      w ∈ Set.Icc l h → AppendixC.green g (a n) (v n) r w (had.trans hdr) / den n ≤ M := by
  obtain ⟨C, hC, hbound⟩ := green_compact_endpoint_bound g hg hck d r l h hdr hlh
  -- Convergence bounds both endpoint ratios on a common tail.
  have hleft : ∀ᶠ n in atTop, vl n < L + 1 :=
    hvl.eventually (Iio_mem_nhds (by linarith))
  have hright : ∀ᶠ n in atTop, vh n < H + 1 :=
    hvh.eventually (Iio_mem_nhds (by linarith))
  refine ⟨max (C * (L + H + 2)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [hguard, hleft, hright] with n hn hnleft hnright
  obtain ⟨had, hden, hvl', hvh'⟩ := hn
  intro had' w hw
  have hb := hbound (a n) (v n) w had hw
  have hb' := (div_le_div_iff_of_pos_right hden).2 hb
  rw [mul_div_assoc, add_div, ← hvl', ← hvh'] at hb'
  have hc : C * (vl n + vh n) ≤ C * (L + H + 2) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [hnleft, hnright]
  exact (hb'.trans hc).trans (le_max_left _ _)

/-- Compact integral convergence from `green_ratio_eventually_bounded_on_compact`
and dominated convergence (`cor:what->w`, `eq:buslimhat`). The kernel and limit
are continuous, and the guarded finite-source ratios are nonnegative. -/
theorem green_ratio_compact_integral_tendsto
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (a v d r y : ℝ) (had : a < d) (hdr : d < r),
      Integrable (fun z : ℝ => AppendixC.green g d z r y hdr *
        AppendixC.green g a v d z had) ∧
      AppendixC.green g a v r y (had.trans hdr) =
        ∫ z : ℝ, AppendixC.green g d z r y hdr * AppendixC.green g a v d z had)
    (d r l h : ℝ) (hdr : d < r) (hlh : l ≤ h)
    (a v den vl vh : ℕ → ℝ) (L H : ℝ)
    (hvl : Tendsto vl atTop (nhds L)) (hvh : Tendsto vh atTop (nhds H))
    (hguard : ∀ᶠ n in atTop, ∃ had : a n < d, 0 < den n ∧
      vl n = AppendixC.green g (a n) (v n) r l (had.trans hdr) / den n ∧
      vh n = AppendixC.green g (a n) (v n) r h (had.trans hdr) / den n)
    (F : ℕ → ℝ → ℝ) (f K : ℝ → ℝ)
    (hF : ∀ᶠ n in atTop, Continuous (F n)) (hf : Continuous f)
    (hK : Continuous K) (hKpos : ∀ w ∈ Set.Icc l h, 0 ≤ K w)
    (hvalue : ∀ᶠ n in atTop, ∃ had : a n < d, ∀ w ∈ Set.Icc l h,
      F n w = AppendixC.green g (a n) (v n) r w (had.trans hdr) / den n)
    (hFpos : ∀ᶠ n in atTop, ∀ w ∈ Set.Icc l h, 0 ≤ F n w)
    (hlim : ∀ w ∈ Set.Icc l h, Tendsto (fun n => F n w) atTop (nhds (f w))) :
    IntegrableOn (fun w => K w * f w) (Set.Icc l h) ∧
      Tendsto (fun n => ∫ w in Set.Icc l h, K w * F n w) atTop
        (nhds (∫ w in Set.Icc l h, K w * f w)) := by
  obtain ⟨M, hM, hbound⟩ :=
    green_ratio_eventually_bounded_on_compact g hg hck d r l h hdr hlh
      a v den vl vh L H hvl hvh hguard
  have hmajor : IntegrableOn (fun w => M * K w) (Set.Icc l h) :=
    (continuous_const.mul hK).continuousOn.integrableOn_Icc
  refine ⟨(hK.mul hf).continuousOn.integrableOn_Icc, ?_⟩
  -- The endpoint bound and positivity provide one integrable compact majorant.
  apply tendsto_integral_filter_of_dominated_convergence (fun w => M * K w)
  · filter_upwards [hF] with n hn
    exact (hK.mul hn).aestronglyMeasurable.restrict
  · filter_upwards [hbound, hvalue, hFpos] with n hn hv hp
    obtain ⟨had, hv⟩ := hv
    filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    have hb : F n w ≤ M := by rw [hv w hw]; exact hn had w hw
    have hpw := hp w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKpos w hw) hpw)]
    simpa only [mul_comm M] using mul_le_mul_of_nonneg_left hb (hKpos w hw)
  · exact hmajor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
    exact tendsto_const_nhds.mul (hlim w hw)

/-- The exterior finite-source mass is controlled by the later CK ratio when
the kernel comparison supplied by `green_short_gap_ratio_eventually_small`
holds there (`cor:what->w`, `eq:buslimhat`). -/
theorem green_ratio_exterior_integral_bound
    (g : GreensCDRP.NormalizedGreenFunction)
    (hg : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction g)
    (hck : ∀ (a v d r y : ℝ) (had : a < d) (hdr : d < r),
      Integrable (fun z : ℝ => AppendixC.green g d z r y hdr *
        AppendixC.green g a v d z had) ∧
      AppendixC.green g a v r y (had.trans hdr) =
        ∫ z : ℝ, AppendixC.green g d z r y hdr * AppendixC.green g a v d z had)
    (a v r t e y den ε : ℝ) (har : a < r) (hrt : r < t) (hre : r < e)
    (hden : 0 < den) (hε : 0 ≤ ε) (S : Set ℝ) (hS : MeasurableSet S)
    (hcompare : ∀ w ∈ S, AppendixC.green g r w t y hrt ≤
      ε * AppendixC.green g r w e 0 hre) :
    IntegrableOn (fun w => AppendixC.green g r w t y hrt *
      (AppendixC.green g a v r w har / den)) S ∧
    (∫ w in S, AppendixC.green g r w t y hrt *
      (AppendixC.green g a v r w har / den)) ≤
        ε * (AppendixC.green g a v e 0 (har.trans hre) / den) := by
  have hpos (b c u x : ℝ) (hbc : b < c) : 0 < AppendixC.green g b u c x hbc := by
    have h := hg 1 (by decide) b c hbc 1 (fun _ => x) (fun _ => u)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green g b u c x hbc)) at h
    rwa [Matrix.det_fin_one] at h
  have hi (q z : ℝ) (hrq : r < q) :
      Integrable (fun w => AppendixC.green g r w q z hrq *
        (AppendixC.green g a v r w har / den)) := by
    convert (hck a v r q z har hrq).1.div_const den using 1
    ext w
    ring
  refine ⟨(hi t y hrt).integrableOn, ?_⟩
  calc
    (∫ w in S, AppendixC.green g r w t y hrt *
        (AppendixC.green g a v r w har / den)) ≤
        ∫ w in S, ε * (AppendixC.green g r w e 0 hre *
          (AppendixC.green g a v r w har / den)) := by
      apply integral_mono_ae (hi t y hrt).integrableOn ((hi e 0 hre).const_mul ε).integrableOn
      filter_upwards [ae_restrict_mem hS] with w hw
      have hh := mul_le_mul_of_nonneg_right (hcompare w hw)
        (div_nonneg (hpos a r v w har).le hden.le)
      nlinarith only [hh]
    _ ≤ ∫ w, ε * (AppendixC.green g r w e 0 hre *
          (AppendixC.green g a v r w har / den)) := by
      apply integral_mono_measure Measure.restrict_le_self _ ((hi e 0 hre).const_mul ε)
      filter_upwards with w
      exact mul_nonneg hε (mul_nonneg (hpos r e w 0 hre).le
        (div_nonneg (hpos a r v w har).le hden.le))
    _ = ε * (AppendixC.green g a v e 0 (har.trans hre) / den) := by
      rw [integral_const_mul]
      congr 1
      have he : (fun w => AppendixC.green g r w e 0 hre *
          (AppendixC.green g a v r w har / den)) = (fun w =>
          (AppendixC.green g r w e 0 hre * AppendixC.green g a v r w har) / den) := by
        ext w
        ring
      rw [he, integral_div, ← (hck a v r e 0 har hre).2]

/-- The accepted `green_short_gap_ratio_eventually_small` event and
`green_ratio_exterior_integral_bound` give a uniform finite-source exterior
mass bound (`cor:what->w`, `eq:buslimhat`). -/
theorem green_short_gap_exterior_mass_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t e y : ℝ) (hrt : r < t) (hte : t < e), e - r < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
        ∀ (a v den : ℝ) (har : a < r), 0 < den →
          IntegrableOn (fun w => AppendixC.green (Z ω) r w t y hrt *
            (AppendixC.green (Z ω) a v r w har / den)) (Set.Icc (-R) R)ᶜ ∧
          (∫ w in (Set.Icc (-R) R)ᶜ, AppendixC.green (Z ω) r w t y hrt *
            (AppendixC.green (Z ω) a v r w har / den)) ≤
              ε * (AppendixC.green (Z ω) a v e 0 (har.trans (hrt.trans hte)) / den) := by
  -- Intersect the field events before fixing any real parameters or sources.
  filter_upwards [green_short_gap_ratio_eventually_small P W hW Z hZ,
    green_chapman_kolmogorov_ae Ω P W hW Z hZ,
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ]
      with ω hsmall hck hg
  intro r t e y hrt hte hgap ε hε
  obtain ⟨δ, R, hδ, hbound⟩ := hsmall r t e y hrt hte hgap ε hε
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro a v den har hden
  -- Later testing time and CK turn kernel decay into exterior tightness.
  apply green_ratio_exterior_integral_bound (Z ω) hg hck a v r t e y den ε
    har hrt (hrt.trans hte) hden hε.le _ measurableSet_Icc.compl
  intro w hw
  have hwabs : max R 0 < |w| := by
    by_contra hh
    have hh' : |w| ≤ max R 0 := le_of_not_gt hh
    exact hw ⟨(abs_le.mp hh').1, (abs_le.mp hh').2⟩
  have hc := hbound w t hrt (by simpa only [sub_self, abs_zero] using hδ)
    ((le_max_left R 0).trans hwabs.le)
  have hp : 0 < AppendixC.green (Z ω) r w e 0 (hrt.trans hte) := by
    have h := hg 1 (by decide) r e (hrt.trans hte) 1 (fun _ => 0) (fun _ => w)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green (Z ω) r w e 0 (hrt.trans hte))) at h
    rwa [Matrix.det_fin_one] at h
  exact ((div_lt_iff₀ hp).mp hc).le

private theorem recovery_integral_of_compact_limits
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (L : ℝ)
    (hF : ∀ᶠ n in atTop, Integrable (F n) ∧ ∀ w, 0 ≤ F n w)
    (hf : ∀ w, 0 ≤ f w)
    (hfull : Tendsto (fun n => ∫ w, F n w) atTop (nhds L))
    (hcompact : ∀ R : ℝ, 0 ≤ R → IntegrableOn f (Set.Icc (-R) R) ∧
      Tendsto (fun n => ∫ w in Set.Icc (-R) R, F n w) atTop
        (nhds (∫ w in Set.Icc (-R) R, f w)))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ n in atTop, (∫ w in (Set.Icc (-R) R)ᶜ, F n w) ≤ ε) :
    Integrable f ∧ (∫ w, f w) = L := by
  -- Increasing compact intervals control the limiting mass before integrability is claimed.
  have hle (R : ℝ) (hR : 0 ≤ R) : (∫ w in Set.Icc (-R) R, f w) ≤ L := by
    apply le_of_tendsto_of_tendsto (hcompact R hR).2 hfull
    filter_upwards [hF] with n hn
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall hn.2) hn.1
  have hcover : AECover (volume : Measure ℝ) atTop
      (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) :=
    aecover_Icc (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hi : Integrable f := hcover.integrable_of_integral_bounded_of_nonneg_ae L
    (fun n => (hcompact n (Nat.cast_nonneg n)).1) (Eventually.of_forall hf)
    (Eventually.of_forall (fun n => hle n (Nat.cast_nonneg n)))
  refine ⟨hi, le_antisymm ?_ ?_⟩
  · exact le_of_tendsto (hcover.integral_tendsto_of_countably_generated hi)
      (Eventually.of_forall (fun n => hle n (Nat.cast_nonneg n)))
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨R, hR, htail⟩ := htight ε hε
    have hdiff : L - (∫ w in Set.Icc (-R) R, f w) ≤ ε := by
      apply le_of_tendsto (hfull.sub (hcompact R hR).2)
      filter_upwards [hF, htail] with n hn hnt
      have hs := integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc hn.1
      linarith only [hs, hnt]
    have hm : (∫ w in Set.Icc (-R) R, f w) ≤ ∫ w, f w :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hf) hi
    linarith only [hdiff, hm]

/-- Rational-minus short-gap recovery on the original noise space
(`main:Bus`, `cor:what->w`, `eq:buslimhat`), using
`green_ratio_limit_real_time_ae`, `green_compact_endpoint_bound`, and
`green_short_gap_ratio_eventually_small`. -/
theorem original_busemann_rational_short_gap_recovery_ae
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      ∀ (lam : ℚ) (r t s x y : ℝ) (hrt : r < t), t - r < 1 →
        let g := signedRecoveryIntegrand (Z ω) (B ω (lam : ℝ) .minus) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
        Real.exp (B ω (lam : ℝ) .minus ((s,x),(t,y))) = ∫ w, g w := by
  -- Completion preserves the common field event; intersect before parameters.
  have hckae := green_chapman_kolmogorov_ae HermiteSobolev.HDual P W hW Z hZ
  have hposae := GreensCDRP.Provider.greenFunction_strict_total_positivity_ae
    HermiteSobolev.HDual P W hW Z hZ
  have hlim := green_ratio_limit_real_time_ae P W hW Z hZ
  have hmass := green_short_gap_exterior_mass_ae P W hW Z hZ
  change ∀ᵐ ω ∂P.completion, _
  rw [Measure.ae_completion]
  have hBae := hB.2.2.2
  change ∀ᵐ ω ∂P.completion, _ at hBae
  rw [Measure.ae_completion] at hBae
  filter_upwards [hckae, hposae, hlim, hmass, hBae] with ω hck hg hreal htail hBω
  intro lam r t s x y hrt hgap
  let b := B ω (lam : ℝ) .minus
  have hrat : is_dense_green_ratio_limit (Z ω) lam b := hBω.1 lam
  have hp (a q v u : ℝ) (haq : a < q) : 0 < AppendixC.green (Z ω) a v q u haq := by
    have h := hg 1 (by decide) a q haq 1 (fun _ => u) (fun _ => v)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
      (by intro i j hij; exact (ne_of_lt hij (Subsingleton.elim i j)).elim)
    change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) =>
      AppendixC.green (Z ω) a v q u haq)) at h
    rwa [Matrix.det_fin_one] at h
  let d := min r s - 1
  have hdr : d < r := by dsimp only [d]; linarith only [min_le_left r s]
  have hds : d < s := by dsimp only [d]; linarith only [min_le_right r s]
  let a := fun n : ℕ => -((n : ℝ) + 1)
  let z := fun n : ℕ => (lam : ℝ) * ((n : ℝ) + 1)
  have hguard : ∀ᶠ n in atTop, a n < d := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-d)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc : (N : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [a]
    linarith only [hN, hc]
  -- Totalized witnesses are used only through their eventual strict-time guards.
  let den := fun n => if h : a n < d then
    AppendixC.green (Z ω) (a n) (z n) s x (h.trans hds) else 1
  let T := fun (q u : ℝ) (hdq : d < q) n => if h : a n < d then
    AppendixC.green (Z ω) (a n) (z n) q u (h.trans hdq) / den n else 0
  have hT (q u : ℝ) (hdq : d < q) :
      Tendsto (T q u hdq) atTop (nhds (Real.exp (b ((s,x),(q,u))))) := by
    obtain ⟨v, hv, hvl⟩ := hreal lam b hrat s q x u
    apply hvl.congr'
    filter_upwards [hguard, hv] with n hn hvn
    obtain ⟨_, _, _, he⟩ := hvn
    simpa only [T, den, dite_eq_left hn] using he
  let F := fun n w => T r w hdr n
  let K := fun w => AppendixC.green (Z ω) r w t y hrt
  let f := fun w => Real.exp (b ((s,x),(r,w)))
  have hcgreen (a q : ℝ) (haq : a < q) (v : ℝ) :
      Continuous (fun u => AppendixC.green (Z ω) a v q u haq) := by
    have hfield : Continuous (fun u : ℝ =>
        (Z ω) (⟨(a,v,q,u), haq.le⟩, (1 : ℝ))) := by
      apply (Z ω).continuous.comp
      fun_prop
    have hheat : Continuous (fun u : ℝ => GreensCDRP.heat (q-a) (u-v)) := by
      unfold GreensCDRP.heat
      fun_prop
    exact hheat.mul hfield
  have hK : Continuous K := by
    exact (GreensCDRP.sheGreen (Z ω) 1).continuous.comp
      (show Continuous (fun w : ℝ => (⟨(r,w,t,y), hrt⟩ :
        GreensCDRP.strictTimeOrderedQuadruples)) from by fun_prop)
  have hf : Continuous f := Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hFcont : ∀ᶠ n in atTop, Continuous (F n) := by
    filter_upwards [hguard] with n hn
    simpa only [F, T, dite_eq_left hn] using
      (hcgreen (a n) r (hn.trans hdr) (z n)).div_const (den n)
  have hFpos : ∀ᶠ n in atTop, ∀ w, 0 ≤ F n w := by
    filter_upwards [hguard] with n hn
    intro w
    simp only [F, T, den, dite_eq_left hn]
    exact (div_pos (hp _ _ _ _ _) (hp _ _ _ _ _)).le
  -- Finite-source CK supplies integrability and the exact full mass.
  have hfinite : ∀ᶠ n in atTop,
      Integrable (fun w => K w * F n w) ∧
      (∫ w, K w * F n w) = T t y (hdr.trans hrt) n := by
    filter_upwards [hguard] with n hn
    have he : (fun w => K w * F n w) = (fun w =>
        (AppendixC.green (Z ω) r w t y hrt *
          AppendixC.green (Z ω) (a n) (z n) r w (hn.trans hdr)) / den n) := by
      funext w
      simp only [K, F, T, dite_eq_left hn]
      ring
    rw [he]
    refine ⟨(hck (a n) (z n) r t y (hn.trans hdr) hrt).1.div_const _, ?_⟩
    rw [integral_div, ← (hck (a n) (z n) r t y (hn.trans hdr) hrt).2]
    simp only [T, dite_eq_left hn]
  have hcompact (R : ℝ) (hR : 0 ≤ R) :
      IntegrableOn (fun w => K w * f w) (Set.Icc (-R) R) ∧
      Tendsto (fun n => ∫ w in Set.Icc (-R) R, K w * F n w) atTop
        (nhds (∫ w in Set.Icc (-R) R, K w * f w)) := by
    -- Compact domination uses convergent endpoints at one fixed earlier time.
    apply green_ratio_compact_integral_tendsto (Z ω) hg hck d r (-R) R hdr
      (by linarith only [hR]) a z den (T r (-R) hdr) (T r R hdr)
      (f (-R)) (f R) (hT r (-R) hdr) (hT r R hdr)
    · filter_upwards [hguard] with n hn
      exact ⟨hn, by simpa only [den, dite_eq_left hn] using hp (a n) s (z n) x (hn.trans hds),
        by simp only [T, dite_eq_left hn], by simp only [T, dite_eq_left hn]⟩
    · exact hFcont
    · exact hf
    · exact hK
    · intro w _
      exact (hp r t w y hrt).le
    · filter_upwards [hguard] with n hn
      exact ⟨hn, fun _ _ => by simp only [F, T, dite_eq_left hn]⟩
    · exact hFpos.mono (fun _ hn w _ => hn w)
    · intro w _
      exact hT r w hdr
  have htight (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ n in atTop, (∫ w in (Set.Icc (-R) R)ᶜ, K w * F n w) ≤ ε := by
    -- A later rational testing time controls both exterior tails.
    obtain ⟨e, hte, her⟩ := exists_rat_btwn (show t < r + 1 by linarith only [hgap])
    let M := Real.exp (b ((s,x),((e : ℝ),0))) + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    obtain ⟨R, hR, hb⟩ := htail r t e y hrt hte (by linarith only [her])
      (ε / M) (div_pos hε hM)
    refine ⟨R, hR, ?_⟩
    have hevent : ∀ᶠ n in atTop, T e 0 (hdr.trans (hrt.trans hte)) n < M :=
      (hT e 0 (hdr.trans (hrt.trans hte))).eventually
        (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hguard, hevent] with n hn hne
    have hd : 0 < den n := by
      simpa only [den, dite_eq_left hn] using hp (a n) s (z n) x (hn.trans hds)
    have hb' := (hb (a n) (z n) (den n) (hn.trans hdr) hd).2
    change (∫ w in (Set.Icc (-R) R)ᶜ, K w * F n w) ≤ ε
    have heq : (fun w => K w * F n w) = (fun w => AppendixC.green (Z ω) r w t y hrt *
        (AppendixC.green (Z ω) (a n) (z n) r w (hn.trans hdr) / den n)) := by
      funext w
      simp only [K, F, T, dite_eq_left hn]
    rw [heq]
    have hne' : AppendixC.green (Z ω) (a n) (z n) e 0
        ((hn.trans hdr).trans (hrt.trans hte)) / den n < M := by
      simpa only [T, dite_eq_left hn] using hne
    exact hb'.trans ((mul_le_mul_of_nonneg_left hne'.le (div_pos hε hM).le).trans
      (le_of_eq (div_mul_cancel₀ ε hM.ne')))
  -- First prove integrability, then identify the limiting mass.
  obtain ⟨hi, he⟩ := recovery_integral_of_compact_limits
    (fun n w => K w * F n w) (fun w => K w * f w)
    (Real.exp (b ((s,x),(t,y))))
    (by
      filter_upwards [hfinite, hFpos] with n hn hpn
      exact ⟨hn.1, fun w => mul_nonneg (hp r t w y hrt).le (hpn w)⟩)
    (fun w => mul_nonneg (hp r t w y hrt).le (Real.exp_pos _).le)
    ((hT t y (hdr.trans hrt)).congr' (hfinite.mono (fun _ hn => hn.2.symm)))
    hcompact htight
  change Integrable (fun w => K w * f w) ∧ 0 < ∫ w, K w * f w ∧
    Real.exp (b ((s,x),(t,y))) = ∫ w, K w * f w
  exact ⟨hi, he.symm ▸ Real.exp_pos _, he.symm⟩

end KPZErgodicity
end
