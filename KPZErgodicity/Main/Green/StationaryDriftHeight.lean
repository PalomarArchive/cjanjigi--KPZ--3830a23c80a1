module

public import KPZErgodicity.Main.Green.StationaryHeightL1
public import KPZErgodicity.Main.Green.StationaryTimeOrigin

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The moving-start tilted heights and their centered errors are integrable,
by `brownian_start_height_time_origin_tilt_law` and
`stationary_brownian_start_height_integrable`. -/
theorem stationary_brownian_start_drift_height_integrable
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (lam : ℝ) (s x : ℕ → ℝ)
    (VS V0 : ℕ → BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVS : ∀ n, ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam (s n) (VS n p))
    (hV0 : ∀ n, ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V0 n p)) :
    let a := ∫ p, (Real.log (brownianStartValue 0 (V p) 1 (by positivity) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0)) ∂P.1.prod BM
    let H := fun n p => Real.log (brownianStartValue (s n) (VS n p)
      (s n + ((n + 1 : ℕ) : ℝ)) (le_add_of_nonneg_right (by positivity)) (x n))
    (∀ n, Integrable (H n) (P.1.prod BM)) ∧
    (∀ n, Integrable (fun p => |H n p / ((n + 1 : ℕ) : ℝ) -
      (a + lam * x n / ((n + 1 : ℕ) : ℝ) + lam ^ 2 / 2)|) (P.1.prod BM)) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Transfer the integrable zero-slope height through the moving-origin tilt law.
  have hheight (n : ℕ) : Integrable (fun p => Real.log (brownianStartValue (s n) (VS n p)
      (s n + ((n + 1 : ℕ) : ℝ)) (le_add_of_nonneg_right (by positivity)) (x n)))
      (P.1.prod BM) := by
    have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlaw := brownian_start_height_time_origin_tilt_law ι U R P W hW hrecall Z hZ BM hBM
      (s n) ((n + 1 : ℕ) : ℝ) hd lam (x n) (VS n) (V0 n) V (hVS n) (hV0 n) hV
    apply hlaw.integrable_iff.mpr
    exact (((stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM V hVm hV
      ⟨((n + 1 : ℕ) : ℝ), hd.le⟩ (x n + lam * ((n + 1 : ℕ) : ℝ))).1).add
      (integrable_const _)).add (integrable_const _)
  -- Scaling, centering and taking absolute values preserve integrability.
  refine ⟨hheight, ?_⟩
  intro n
  exact (((hheight n).div_const _).sub (integrable_const _)).abs


-- Reindex the accepted spatial limit to durations n + 1.
private theorem drift_spatial_succ_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample Ω → BrownianStartSolution)
    (hV : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (x : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ᶠ n in atTop, |x n| ≤ C * ((n + 1 : ℕ) : ℝ)) :
    Tendsto (fun n : ℕ => (∫ p, |Real.log (brownianStartValue 0 (V p) ((n + 1 : ℕ) : ℝ) (by positivity) (x n)) -
      Real.log (brownianStartValue 0 (V p) ((n + 1 : ℕ) : ℝ) (by positivity) 0)| ∂P.prod BM) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  -- Shift the endpoints back one index to use the accepted spatial limit.
  let t : ℕ → Set.Ici (0 : ℝ) := fun k => ⟨(k : ℝ), by exact (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))⟩
  let xx : ℕ → ℝ := fun k => x (k - 1)
  have hxx : ∀ᶠ k in atTop, |xx k| ≤ C * (k : ℝ) := by
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hx, eventually_ge_atTop 1] with k hk hk1
    have heq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    simpa only [xx, heq] using hk
  -- Compose the normalized spatial limit with the successor map.
  have hh := stationary_brownian_start_spatial_normalized_tendsto P W hW Z hZ BM hBM V hV t xx C hC hxx
  simpa only [Function.comp_def, Nat.add_sub_cancel, t, xx] using hh.comp (tendsto_add_atTop_nat 1)

private theorem drift_error_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : Ω → ℝ) (d a l x : ℝ) (hd : d ≠ 0)
    (h : IdentDistrib F (fun p => G p + l*x + l^2*d/2) μ μ) :
    IdentDistrib (fun p => |F p / d - (a + l*x/d + l^2/2)|)
      (fun p => |G p / d - a|) μ μ := by
  -- Push the error readout through the common height law.
  have hm : Measurable (fun z : ℝ => |z/d - (a + l*x/d + l^2/2)|) :=
    ((measurable_id.div_const _).sub measurable_const).abs
  -- The deterministic tilt correction cancels for every nonzero duration.
  have hh : IdentDistrib (fun p => |F p / d - (a + l*x/d + l^2/2)|)
      (fun p => |(G p + l*x + l^2*d/2)/d - (a + l*x/d + l^2/2)|) μ μ := h.comp hm
  have he : (fun p => |(G p + l*x + l^2*d/2)/d - (a + l*x/d + l^2/2)|) =
      (fun p => |G p/d-a|) := by
    funext p
    congr 1
    field_simp [hd]
    ring
  rw [he] at hh
  exact hh



private theorem drift_integral_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G B : Ω → ℝ) (d a : ℝ) (hd : 0 < d)
    (hF : Integrable F μ) (hD : Integrable (fun p => |F p - G p|) μ)
    (hE : Integrable (fun p => |(G p - B p) / d - a|) μ)
    (hB : ∀ᵐ p ∂μ, B p = 0) :
    (∫ p, |F p / d - a| ∂μ) ≤
      (∫ p, |F p - G p| ∂μ) / d + ∫ p, |(G p - B p) / d - a| ∂μ := by
  -- Use the pinned initial value to split into spatial and temporal errors.
  have hb : ∀ᵐ p ∂μ, |F p / d - a| ≤ |F p - G p| / d + |(G p - B p) / d - a| := by
    filter_upwards [hB] with p hp
    have he : F p / d - a = (F p - G p) / d + ((G p - B p) / d - a) := by rw [hp]; ring
    rw [he]
    simpa only [abs_div, abs_of_pos hd] using abs_add_le ((F p - G p) / d) ((G p - B p) / d - a)
  -- Integrate the triangle bound, retaining integrability of both majorants.
  calc
    _ ≤ ∫ p, (|F p - G p| / d + |(G p - B p) / d - a|) ∂μ :=
      integral_mono_ae ((hF.div_const d).sub (integrable_const a)).abs ((hD.div_const d).add hE) hb
    _ = _ := by rw [integral_add (hD.div_const d) hE, integral_div]

private theorem drift_center_succ
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p)) :
    let a := ∫ p, Real.log (brownianStartValue 0 (V p) 1 (by positivity) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0) ∂P.1.prod BM
    (∀ n : ℕ, Integrable (fun p => |(Real.log (brownianStartValue 0 (V p) ((n+1 : ℕ) : ℝ) (by positivity) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0)) / ((n+1 : ℕ) : ℝ) - a|) (P.1.prod BM)) ∧
    Tendsto (fun n : ℕ => ∫ p, |(Real.log (brownianStartValue 0 (V p) ((n+1 : ℕ) : ℝ) (by positivity) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0)) / ((n+1 : ℕ) : ℝ) - a| ∂P.1.prod BM) atTop (𝓝 0) := by
  -- Use only positive integer durations of the accepted centered theorem.
  have h := (stationary_brownian_start_centered_height_L1 ι U R P W hW hrecall Z hZ BM hBM V hVm hV).2
  dsimp only at h
  simp only [Nat.cast_one, Nat.cast_zero] at h
  refine ⟨fun n => h.1 (n+1), ?_⟩
  exact h.2.comp (tendsto_add_atTop_nat 1)

/-- Moving-start drift growth follows from `brownian_start_height_time_origin_tilt_law`,
`stationary_brownian_start_centered_height_L1`, `brownian_start_initial_height`, and
`stationary_brownian_start_spatial_abs_bound`,
`PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider`, and
`stationary_brownian_start_spatial_normalized_tendsto`. The time-origin transfer
is valid separately for every deterministic start, without a bound on those starts. -/
theorem stationary_brownian_start_drift_height_L1
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (V : BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution) (hVm : Measurable V)
    (hV : ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 0 0 (V p))
    (lam : ℝ) (s x : ℕ → ℝ)
    (VS V0 : ℕ → BrownianStartSample HermiteSobolev.HDual → BrownianStartSolution)
    (hVS : ∀ n, ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam (s n) (VS n p))
    (hV0 : ∀ n, ∀ᵐ p ∂P.1.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (V0 n p))
    (C : ℝ) (hC : 0 ≤ C) (hx : ∀ᶠ n in atTop, |x n| ≤ C * ((n + 1 : ℕ) : ℝ)) :
    let a := ∫ p, (Real.log (brownianStartValue 0 (V p) 1 (by positivity) 0) -
      Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0)) ∂P.1.prod BM
    let H := fun n p => Real.log (brownianStartValue (s n) (VS n p)
      (s n + ((n + 1 : ℕ) : ℝ)) (le_add_of_nonneg_right (by positivity)) (x n))
    (∀ n, Integrable (H n) (P.1.prod BM)) ∧
    (∀ n, Integrable (fun p => |H n p / ((n + 1 : ℕ) : ℝ) -
      (a + lam * x n / ((n + 1 : ℕ) : ℝ) + lam ^ 2 / 2)|) (P.1.prod BM)) ∧
    Tendsto (fun n => ∫ p, |H n p / ((n + 1 : ℕ) : ℝ) -
      (a + lam * x n / ((n + 1 : ℕ) : ℝ) + lam ^ 2 / 2)| ∂P.1.prod BM) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let μ := P.1.prod BM
  let d : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  let y : ℕ → ℝ := fun n => x n + lam * d n
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  -- Transfer each moving start to the same zero-origin, zero-slope solution.
  have hlaw (n : ℕ) := brownian_start_height_time_origin_tilt_law ι U R P W hW hrecall Z hZ BM hBM
    (s n) (d n) (hd n) lam (x n) (VS n) (V0 n) V (hVS n) (hV0 n) hV
  -- Both signs of drift preserve the linear endpoint bound.
  have hlinear : ∀ᶠ n in atTop, |y n| ≤ (C + |lam|) * ((n + 1 : ℕ) : ℝ) := by
    filter_upwards [hx] with n hn
    calc
      |y n| ≤ |x n| + |lam| * d n := by simpa only [y, abs_mul, abs_of_pos (hd n)] using abs_add_le (x n) (lam * d n)
      _ ≤ (C + |lam|) * ((n + 1 : ℕ) : ℝ) := by
        calc
          _ ≤ C * d n + |lam| * d n := add_le_add hn le_rfl
          _ = _ := (add_mul C |lam| (d n)).symm
  have hc : 0 ≤ C + |lam| := add_nonneg hC (abs_nonneg _)
  have hcenter := drift_center_succ ι U R P W hW hrecall Z hZ BM hBM V hVm hV
  have hpin := (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider BM (fun B => B) 1 0 hBM).2
  -- The Brownian initial height at space zero vanishes almost everywhere.
  have hzero : ∀ᵐ p ∂μ, Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0) = 0 := by
    filter_upwards [hV, (Measure.quasiMeasurePreserving_snd (μ := P.1) (ν := BM)).ae hpin] with p hp hb
    rw [brownian_start_initial_height (Z p.1) p.2 0 0 (V p) hp 0, hb, mul_zero, add_zero]
  let a : ℝ := ∫ p, Real.log (brownianStartValue 0 (V p) 1 (by positivity) 0) -
    Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0) ∂μ
  -- Reindex the centered and spatial limits to positive durations n + 1.
  have hspatial' := drift_spatial_succ_tendsto P.1 W hW Z hZ BM hBM V hV y (C + |lam|) hc hlinear
  have hc' := hcenter.2
  let D := fun n p => Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (y n)) -
    Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0)
  let E := fun n p => |(Real.log (brownianStartValue 0 (V p) (d n) (hd n).le 0) -
    Real.log (brownianStartValue 0 (V p) 0 (by positivity) 0)) / d n - a|
  have hD (n : ℕ) : Integrable (fun p => |D n p|) μ :=
    (stationary_brownian_start_spatial_abs_bound P.1 W hW Z hZ BM hBM V hV ⟨d n, (hd n).le⟩ (y n)).2.1
  have hE (n : ℕ) : Integrable (E n) μ := hcenter.1 n
  have hslim : Tendsto (fun n => (∫ p, |D n p| ∂μ) / d n) atTop (𝓝 0) := by
    simpa only [D, d] using hspatial'
  have helim : Tendsto (fun n => ∫ p, E n p ∂μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, E, d, a] using hc'
  -- The tilt correction cancels exactly after division by the duration.
  have heq (n : ℕ) :
      (∫ p, |Real.log (brownianStartValue (s n) (VS n p) (s n + d n) (le_add_of_nonneg_right (hd n).le) (x n)) / d n -
        (a + lam * x n / d n + lam ^ 2 / 2)| ∂μ) =
      (∫ p, |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (y n)) / d n - a| ∂μ) := by
    exact (drift_error_law μ _ _ (d n) a lam (x n) (ne_of_gt (hd n)) (hlaw n)).integral_eq
  -- Split the zero-slope error into its spatial and centered temporal errors.
  have hbound (n : ℕ) :
      (∫ p, |Real.log (brownianStartValue 0 (V p) (d n) (hd n).le (y n)) / d n - a| ∂μ) ≤
      (∫ p, |D n p| ∂μ) / d n + ∫ p, E n p ∂μ := by
    exact drift_integral_bound μ _ _ _ (d n) a (hd n)
      (stationary_brownian_start_height_integrable P.1 W hW Z hZ BM hBM V hVm hV
        ⟨d n, (hd n).le⟩ (y n)).1 (hD n) (hE n) hzero
  -- Squeeze by the sum of the two vanishing nonnegative errors.
  have hi := stationary_brownian_start_drift_height_integrable ι U R P W hW hrecall Z hZ BM hBM V hVm hV lam s x VS V0 hVS hV0
  refine ⟨hi.1, hi.2, ?_⟩
  apply squeeze_zero' ?_ ?_ (by simpa only [zero_add] using hslim.add helim)
  · exact Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _
  · filter_upwards [] with n
    simpa only [← heq n] using hbound n
end KPZErgodicity

end
