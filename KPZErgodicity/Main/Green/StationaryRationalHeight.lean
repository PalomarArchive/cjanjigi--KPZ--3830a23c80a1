module

public import KPZErgodicity.Main.Green.StationaryRealHeight
public import KPZErgodicity.Main.Green.StationaryCommonSubsequence
public import KPZErgodicity.Main.Busemann.BrownianStartProofs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZErgodicity

-- The positive totalization agrees with the physical duration eventually.
private theorem duration_eventually (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, max 1 ((n : ℝ) + t) = (n : ℝ) + t := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with n hn
  exact max_eq_right hn

-- The totalized durations tend to infinity for each fixed terminal time.
private theorem duration_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => max 1 ((n : ℝ) + t)) atTop atTop := by
  apply (tendsto_atTop_add_const_right atTop t tendsto_natCast_atTop_atTop).congr'
  filter_upwards [duration_eventually t] with n hn
  exact hn.symm

-- A countable intersection retains the physical solutions on one measurable event.
private theorem physical_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : GreensCDRP.NormalizedGreenField Ω) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure BM] (V : BrownianStartFamily Ω)
    (hV : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) :
    ∃ E : Set (BrownianStartSample Ω), MeasurableSet E ∧ P.prod BM E = 1 ∧
      ∀ p ∈ E, ∀ (n : ℕ) (lam : ℚ),
        is_brownian_start_solution (Z p.1) p.2 (lam : ℝ) (-(n : ℝ))
          (V (-(n : ℝ), (lam : ℝ)) p) := by
  classical
  have h : ∀ᵐ p ∂P.prod BM, ∀ (i : ℕ × ℚ),
      is_brownian_start_solution (Z p.1) p.2 (i.2 : ℝ) (-(i.1 : ℝ))
        (V (-(i.1 : ℝ), (i.2 : ℝ)) p) :=
    ae_all_iff.2 (fun i => hV (-(i.1 : ℝ)) (i.2 : ℝ))
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Nᶜ, hNm.compl, ?_, ?_⟩
  · simp [measure_compl hNm (measure_ne_top (P.prod BM) N), hNzero]
  · intro p hp n lam
    by_contra hbad
    exact hp (hNsub (by simpa using ⟨n, lam, hbad⟩))

/-- A single deterministic subsequence gives rational height limits, by
`stationary_brownian_start_drift_real_height_L1`,
`exists_common_subseq_of_integral_abs_tendsto_zero`, and
`exists_measurable_brownian_start_family_provider`. -/
theorem exists_stationary_rational_height_subsequence
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ (V : BrownianStartFamily HermiteSobolev.HDual) (u : ℕ → ℕ)
      (E : Set (BrownianStartSample HermiteSobolev.HDual)),
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      Integrable (fun p => Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
        Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0)) (P.1.prod BM) ∧
      StrictMono u ∧ MeasurableSet E ∧ P.1.prod BM E = 1 ∧
      (∀ p ∈ E, ∀ (n : ℕ) (lam : ℚ),
        is_brownian_start_solution (Z p.1) p.2 (lam : ℝ) (-(n : ℝ))
          (V (-(n : ℝ), (lam : ℝ)) p)) ∧
      ∀ p ∈ E, ∀ (lam t x : ℚ),
        let d : ℕ → ℝ := fun n => max 1 ((n : ℝ) + (t : ℝ))
        let s : ℕ → ℝ := fun n => (t : ℝ) - d n
        let a := ∫ p, Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
          Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0) ∂P.1.prod BM
        (∀ᶠ k in atTop, s (u k) = -(u k : ℝ) ∧ d (u k) = (u k : ℝ) + (t : ℝ)) ∧
        Tendsto (fun k => Real.log (brownianStartValue (s (u k))
          (V (s (u k), (lam : ℝ)) p) (s (u k) + d (u k))
          (le_add_of_nonneg_right (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)))
          (x : ℝ)) / d (u k)) atTop (𝓝 (a + (lam : ℝ) ^ 2 / 2)) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  -- Select one jointly measurable family and keep its deterministic-start laws.
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider P.1 W hW Z hZ BM hBM
  let a := ∫ p, Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
    Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0) ∂μ
  let d (i : ℚ × ℚ × ℚ) (n : ℕ) : ℝ := max 1 ((n : ℝ) + (i.2.1 : ℝ))
  let s (i : ℚ × ℚ × ℚ) (n : ℕ) : ℝ := (i.2.1 : ℝ) - d i n
  let H (i : ℚ × ℚ × ℚ) (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    Real.log (brownianStartValue (s i n) (V (s i n, (i.1 : ℝ)) p) (s i n + d i n)
      (le_add_of_nonneg_right (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))) (i.2.2 : ℝ))
  let e (i : ℚ × ℚ × ℚ) (n : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) :=
    H i n p / d i n - (a + (i.1 : ℝ) * (i.2.2 : ℝ) / d i n + (i.1 : ℝ) ^ 2 / 2)
  have hVm0 : Measurable (V (0, 0)) := hVm.comp (measurable_const.prodMk measurable_id)
  -- The two height moments give an integrable one-unit increment.
  have ha : Integrable (fun p => Real.log (brownianStartValue 0 (V (0, 0) p) 1 (by norm_num) 0) -
      Real.log (brownianStartValue 0 (V (0, 0) p) 0 (by norm_num) 0)) μ := by
    exact (stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM
      (V (0, 0)) hVm0 (hV 0 0) ⟨1, by norm_num⟩ 0).1.sub
      (stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM
        (V (0, 0)) hVm0 (hV 0 0) ⟨0, by norm_num⟩ 0).1
  -- Positive totalization permits the real-duration theorem for every index.
  have hL (i : ℚ × ℚ × ℚ) : (∀ n, Integrable (H i n) μ) ∧
      (∀ n, Integrable (fun p => |e i n p|) μ) ∧
      Tendsto (fun n => ∫ p, |e i n p| ∂μ) atTop (𝓝 0) := by
    have hd (n : ℕ) : 0 < d i n := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hx : ∀ᶠ n in atTop, |(i.2.2 : ℝ)| ≤ |(i.2.2 : ℝ)| * d i n := by
      exact Eventually.of_forall fun n => by
        nlinarith [le_max_left (1 : ℝ) ((n : ℝ) + (i.2.1 : ℝ)), abs_nonneg (i.2.2 : ℝ)]
    exact stationary_brownian_start_drift_real_height_L1 ι U R P W hW hrecall Z hZ BM hBM
      (V (0, 0)) hVm0 (hV 0 0) (i.1 : ℝ) (s i) (fun _ => (i.2.2 : ℝ)) (d i)
      hd (duration_tendsto (i.2.1 : ℝ)) (fun n => V (s i n, (i.1 : ℝ)))
      (fun _ => V (0, (i.1 : ℝ))) (fun n => hV (s i n) (i.1 : ℝ))
      (fun _ => hV 0 (i.1 : ℝ)) |(i.2.2 : ℝ)| (abs_nonneg _) hx
  have he (i : ℚ × ℚ × ℚ) (n : ℕ) : Integrable (e i n) μ :=
    ((hL i).1 n).div_const _ |>.sub (integrable_const _)
  -- One subsequence works simultaneously for all three rational parameters.
  obtain ⟨u, F, hu, hFm, hFfull, hF⟩ :=
    exists_common_subseq_of_integral_abs_tendsto_zero μ e he (fun i => (hL i).2.2)
  -- Intersect it with the countable physical-solution event.
  obtain ⟨G, hGm, hGfull, hG⟩ := physical_event P.1 Z BM V hV
  refine ⟨V, u, F ∩ G, hVm, hV, ha, hu, hFm.inter hGm, ?_, ?_, ?_⟩
  · have hf : μ Fᶜ = 0 := by
      rw [measure_compl hFm (measure_ne_top μ F), hFfull, measure_univ]
      simp
    have hg : μ Gᶜ = 0 := by
      rw [measure_compl hGm (measure_ne_top μ G), hGfull, measure_univ]
      simp
    have hfg : μ (F ∩ G)ᶜ = 0 := by
      rw [Set.compl_inter]
      exact measure_union_null hf hg
    simpa using measure_of_measure_compl_eq_zero hfg
  · intro p hp n lam
    exact hG p hp.2 n lam
  · intro p hp lam t x
    let i : ℚ × ℚ × ℚ := (lam, t, x)
    have huto : Tendsto u atTop atTop := hu.tendsto_atTop
    constructor
    · filter_upwards [(duration_eventually (t : ℝ)).filter_mono huto] with k hk
      dsimp [d, s] at hk ⊢
      constructor <;> linarith
    -- The deterministic tilt correction vanishes for each fixed rational endpoint.
    · have hc : Tendsto (fun k => (lam : ℝ) * (x : ℝ) / d i (u k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((duration_tendsto (t : ℝ)).comp huto)
      have hh := (hF p hp.1 i).add (((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).add hc).add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (lam : ℝ) ^ 2 / 2) atTop (𝓝 ((lam : ℝ) ^ 2 / 2))))
      convert hh using 1
      · funext k
        dsimp [e, H, i, d, s]
        ring
      · simp only [zero_add, add_zero, a, μ]

end KPZErgodicity
