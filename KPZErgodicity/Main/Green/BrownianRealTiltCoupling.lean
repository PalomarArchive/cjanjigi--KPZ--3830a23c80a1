module

public import KPZErgodicity.Main.Green.BrownianSharedNoiseCoupling
public import KPZErgodicity.Main.Green.StationaryTiltLaw
public import KPZErgodicity.Main.Green.BrownianReanchorMixing

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

private theorem real_tilt_base_shear_measurePreserving
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (lam : ℝ) :
    MeasurePreserving
      (HermiteSobolev.dualSymmetry R (.shear 0 (-lam))) P.1 P.1 := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let zero : C(ℝ, ℝ) := 0
  let δ : Measure C(ℝ, ℝ) := Measure.dirac zero
  let : IsProbabilityMeasure δ := inferInstance
  let θ := fun p : HermiteSobolev.HDual × C(ℝ, ℝ) =>
    (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1, p.2)
  -- The accepted product shear applies at the Dirac path without any Brownian hypothesis.
  have hprod := stationary_tilt_shear_measurePreserving ι U R P δ lam
  let i : HermiteSobolev.HDual → HermiteSobolev.HDual × C(ℝ, ℝ) :=
    fun ω => (ω, zero)
  have hi : MeasurePreserving i P.1 (P.1.prod δ) := by
    refine ⟨measurable_prodMk_right, ?_⟩
    change Measure.map (fun ω => (ω, zero)) P.1 = P.1.prod (Measure.dirac zero)
    rw [Measure.prod_dirac]
  -- The first marginal after the product shear is the shear of the original marginal.
  have hcomp : MeasurePreserving (fun ω => (θ (i ω)).1) P.1 P.1 := by
    have h := hprod.comp hi
    have hf := measurePreserving_fst (μ := P.1) (ν := δ)
    have h := hf.comp h
    -- Identify the pushed product marginal using map-map and the original first marginal.
    have hfirst : (P.1.prod δ).map Prod.fst = P.1 := by simp [δ]
    change MeasurePreserving
      (fun ω => (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) ω)) P.1 P.1
    simpa [i, θ, Function.comp_def, Measure.map_map, hfirst] using h
  simpa [i, θ] using hcomp

/-- One canonical shear and two Brownian reanchors preserve the shared-noise
product law, by `stationary_tilt_shear_measurePreserving` and
`brownian_reanchor_measurePreserving`. -/
theorem brownian_real_tilt_pair_measurePreserving
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam a : ℝ) :
    MeasurePreserving
      (fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
          (PathLaws.reanchorPath a p.2.1, PathLaws.reanchorPath a p.2.2)))
      (P.1.prod (BM.prod BM)) (P.1.prod (BM.prod BM)) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Preserve the noise under the canonical shear using the accepted product theorem.
  have hn := real_tilt_base_shear_measurePreserving ι U R P lam
  -- Both path coordinates are reanchored separately under their product law.
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  have hr := brownian_reanchor_measurePreserving BM hb a
  exact hn.prod (hr.prod hr)

/-- At terminal time zero the canonical shear fixes the terminal point and
shifts the source by `lam * s`. This is the physical covariance of
`greenFunction_and_normalizedGreen_shear_covariance`. -/
theorem brownian_real_tilt_green_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) (lam : ℝ) :
    ∀ᵐ ω ∂P.1, ∀ (s y x : ℝ) (h : s < 0),
      AppendixC.green (Z ω) s y 0 x h =
        Real.exp (lam * (x - y) + lam ^ 2 * (0 - s) / 2) *
          AppendixC.green (Z (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) ω))
            s (y + lam * s) 0 x h := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := HermiteSobolev.dualSymmetry R (.shear 0 (-lam))
  -- The inverse canonical shear induces the forward action on white noise.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp : MeasurePreserving θ P.1 P.1 :=
    real_tilt_base_shear_measurePreserving ι U R P lam
  have hnoise (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shearFun 0 lam f) :
      (fun ω => W f (θ ω)) =ᵐ[P.1] W g := by
    have heq : U.1 (.shear 0 lam) f = g :=
      Lp.ext ((U.property (.shear 0 lam) f).trans hg.symm)
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG (.shear 0 (-lam)) f] with ω hω
    change W f ((G (.shear 0 (-lam)) : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe] at hω
    simpa only [θ, HermiteSobolev.inverseSymmetry, neg_neg, heq] using hω
  have hcov := GreensCDRP.greenFunction_and_normalizedGreen_shear_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ 0 lam θ hmp hnoise
  -- Specialize the physical covariance at terminal time zero.
  filter_upwards [hcov] with ω hω
  intro s y x h
  have hg := hω.2 s y 0 x 1 h
  simpa only [sub_zero, mul_zero, add_zero, AppendixC.green,
    GreensCDRP.greenFunction, GreensCDRP.normalizedGreen] using hg.symm

private theorem real_tilt_physical_value
    (z z' : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam s : ℝ) (hs : s < 0) (v v' : BrownianStartSolution)
    (hv : is_brownian_start_solution z B lam s v)
    (hv' : is_brownian_start_solution z' (PathLaws.reanchorPath (-lam * s) B) 0 s v')
    (hc : ∀ y x, AppendixC.green z s y 0 x hs =
      Real.exp (lam * (x - y) + lam ^ 2 * (0 - s) / 2) *
        AppendixC.green z' s (y + lam * s) 0 x hs) (x : ℝ) :
    brownianStartValue s v 0 hs.le x =
      Real.exp (lam * x + lam ^ 2 * (0 - s) / 2 + B (-lam * s)) *
        brownianStartValue s v' 0 hs.le x := by
  -- Expand both physical values as their certified Green integrals.
  have ha := (brownianStartValue_solution z B lam s v hv 0 hs x).2.2.2.2.2.2
  have hb := (brownianStartValue_solution z' (PathLaws.reanchorPath (-lam * s) B)
    0 s v' hv' 0 hs x).2.2.2.2.2.2
  rw [ha, hb, ← integral_const_mul]
  -- Reanchoring and the shear exponential leave a factor independent of the source.
  calc
    _ = ∫ y : ℝ, Real.exp (lam * x + lam ^ 2 * (0 - s) / 2 + B (-lam * s)) *
        (AppendixC.green z' s (y + lam * s) 0 x hs *
          Real.exp (PathLaws.reanchorPath (-lam * s) B (y + lam * s) + 0 * (y + lam * s))) := by
      apply integral_congr_ae
      filter_upwards [] with y
      change AppendixC.green z s y 0 x hs * Real.exp (B y + lam * y) = _
      rw [hc]
      simp only [PathLaws.reanchorPath, ContinuousMap.coe_mk, zero_mul, add_zero]
      have hy : y + lam * s + -lam * s = y := by ring
      rw [hy]
      have hexp : Real.exp (lam * (x - y) + lam ^ 2 * (0 - s) / 2) *
          Real.exp (B y + lam * y) =
          Real.exp (lam * x + lam ^ 2 * (0 - s) / 2 + B (-lam * s)) *
            Real.exp (B y - B (-lam * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (Real.exp (lam * (x - y) + lam ^ 2 * (0 - s) / 2) *
          Real.exp (B y + lam * y)) * AppendixC.green z' s (y + lam * s) 0 x hs := by ring
        _ = _ := by rw [hexp]; ring
    _ = _ := by
      simpa only [brownianTiltFamily, KPZInvariance.initialProfile, ContinuousMap.coe_mk, AppendixC.green, zero_mul, add_zero] using
        (integral_add_right_eq_self (μ := volume) (fun y : ℝ =>
          Real.exp (lam * x + lam ^ 2 * (0 - s) / 2 + B (-lam * s)) *
            (AppendixC.green z' s y 0 x hs *
              Real.exp (PathLaws.reanchorPath (-lam * s) B y))) (lam * s))

/-- The two physical ratios share the same sheared noise and acquire the same
factor. This combines `brownian_real_tilt_green_ae`,
`brownianStartValue_solution`, and `brownian_shared_noise_event`. -/
theorem brownian_real_tilt_paired_ratio_ae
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
    (V : BrownianStartFamily HermiteSobolev.HDual)
    (hV : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p))
    (lam s : ℝ) (hs : s < 0) (x y : ℝ) :
    ∀ᵐ p ∂P.1.prod (BM.prod BM), ∀ B ∈ ({p.2.1, p.2.2} : Set C(ℝ, ℝ)),
      brownianStartValue s (V (s, lam) (p.1, B)) 0 hs.le y /
          brownianStartValue s (V (s, lam) (p.1, B)) 0 hs.le x =
        Real.exp (lam * (y - x)) *
          (brownianStartValue s (V (s, 0)
            (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
              PathLaws.reanchorPath (-lam * s) B)) 0 hs.le y /
           brownianStartValue s (V (s, 0)
            (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
              PathLaws.reanchorPath (-lam * s) B)) 0 hs.le x) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let θ := fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
    (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
      (PathLaws.reanchorPath (-lam * s) p.2.1, PathLaws.reanchorPath (-lam * s) p.2.2))
  have hm : MeasurePreserving θ (P.1.prod (BM.prod BM)) (P.1.prod (BM.prod BM)) :=
    brownian_real_tilt_pair_measurePreserving ι U R P BM hBM lam (-lam * s)
  have hzero := brownian_shared_noise_event P.1 BM (hV s 0)
  have htilt := brownian_shared_noise_event P.1 BM (hV s lam)
  have hg := (Measure.quasiMeasurePreserving_fst (μ := P.1) (ν := BM.prod BM)).ae
    (brownian_real_tilt_green_ae ι U R P W hW hrecall Z hZ lam)
  -- Pull both physical certificates back through the same product transformation.
  filter_upwards [htilt, hm.quasiMeasurePreserving.ae hzero, hg] with p hp hq hc
  have hone (B : C(ℝ, ℝ))
      (h₁ : is_brownian_start_solution (Z p.1) B lam s (V (s, lam) (p.1, B)))
      (h₂ : is_brownian_start_solution
        (Z (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1))
        (PathLaws.reanchorPath (-lam * s) B) 0 s
        (V (s, 0) (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
          PathLaws.reanchorPath (-lam * s) B))) :
      brownianStartValue s (V (s, lam) (p.1, B)) 0 hs.le y /
          brownianStartValue s (V (s, lam) (p.1, B)) 0 hs.le x =
        Real.exp (lam * (y - x)) *
          (brownianStartValue s (V (s, 0) (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
            PathLaws.reanchorPath (-lam * s) B)) 0 hs.le y /
           brownianStartValue s (V (s, 0) (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
            PathLaws.reanchorPath (-lam * s) B)) 0 hs.le x) := by
    -- The anchor and time-only factors cancel between the two physical values.
    have hv z := real_tilt_physical_value _ _ B lam s hs _ _ h₁ h₂ (fun a b => hc s a b hs) z
    rw [hv y, hv x]
    rw [mul_div_mul_comm]
    rw [← Real.exp_sub]
    congr 2
    ring
  intro B hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl
  · exact hone _ hp.1 hq.1
  · exact hone _ hp.2 hq.2

private theorem real_tilt_readout_scale (c a b : ℝ) (hc : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(c * a) / (1 + c * a) - (c * b) / (1 + c * b)| ≤
      max c (1 / c) * |a / (1 + a) - b / (1 + b)| := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hca : 0 < 1 + c * a := by positivity
  have hcb : 0 < 1 + c * b := by positivity
  -- Clear the positive denominators to expose the common numerator.
  have hf : a / (1 + a) - b / (1 + b) =
      (a - b) / ((1 + a) * (1 + b)) := by
    field_simp
    ring
  have hfc : c * a / (1 + c * a) - c * b / (1 + c * b) =
      c * (a - b) / ((1 + c * a) * (1 + c * b)) := by
    field_simp
    ring
  rw [hf, hfc, abs_div, abs_div, abs_mul, abs_of_pos hc,
    abs_of_pos (mul_pos ha1 hb1), abs_of_pos (mul_pos hca hcb)]
  -- Compare the denominators in the two cases without dividing by |a - b|.
  by_cases h : 1 ≤ c
  · have hden : (1 + a) * (1 + b) ≤ (1 + c * a) * (1 + c * b) := by
      apply mul_le_mul <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) ha,
        mul_nonneg (sub_nonneg.mpr h) hb]
    have hcoef : c / ((1 + c * a) * (1 + c * b)) ≤
        max c (1 / c) / ((1 + a) * (1 + b)) := by
      apply (div_le_div_iff₀ (mul_pos hca hcb) (mul_pos ha1 hb1)).2
      have hm := le_max_left c (1 / c)
      nlinarith [mul_nonneg (sub_nonneg.mpr hden) hc.le,
        mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hca.le hcb.le)]
    calc
      _ = (c / ((1 + c * a) * (1 + c * b))) * |a - b| := by ring
      _ ≤ (max c (1 / c) / ((1 + a) * (1 + b))) * |a - b| :=
        mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = _ := by ring
  · have hc1 : c ≤ 1 := le_of_not_ge h
    have hden : c ^ 2 * ((1 + a) * (1 + b)) ≤
        (1 + c * a) * (1 + c * b) := by
      have h₁ : c * (1 + a) ≤ 1 + c * a := by nlinarith
      have h₂ : c * (1 + b) ≤ 1 + c * b := by nlinarith
      have hm := mul_le_mul h₁ h₂ (mul_nonneg hc.le hb1.le) hca.le
      nlinarith
    have hcoef : c / ((1 + c * a) * (1 + c * b)) ≤
        max c (1 / c) / ((1 + a) * (1 + b)) := by
      apply (div_le_div_iff₀ (mul_pos hca hcb) (mul_pos ha1 hb1)).2
      have hm := le_max_right c (1 / c)
      have hcdiv : 0 < 1 / c := one_div_pos.mpr hc
      have hmul := mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hca.le hcb.le)
      have hden' := mul_le_mul_of_nonneg_left hden hcdiv.le
      have heq : (1 / c) * (c ^ 2 * ((1 + a) * (1 + b))) =
          c * ((1 + a) * (1 + b)) := by field_simp
      rw [heq] at hden'
      nlinarith
    calc
      _ = (c / ((1 + c * a) * (1 + c * b))) * |a - b| := by ring
      _ ≤ (max c (1 / c) / ((1 + a) * (1 + b))) * |a - b| :=
        mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = _ := by ring

/-- The same Brownian-start family and positive subsequence from
`exists_brownian_shared_noise_ratio_coupling` couple every real tilt. The
paired physical ratio is transferred by `brownian_real_tilt_paired_ratio_ae`. -/
theorem exists_brownian_shared_noise_real_tilt_ratio_coupling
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
      (hu : ∀ k, 0 < u k),
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample HermiteSobolev.HDual => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      StrictMono u ∧ ∀ (lam : ℝ) (x y : ℚ), x ≤ y →
        let hst : ∀ k, -(u k : ℝ) < 0 := fun k => neg_neg_of_pos (by exact_mod_cast hu k)
        let H := fun k (p : BrownianStartSample HermiteSobolev.HDual) z =>
          brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), lam) p) 0 (hst k).le z
        let r := fun k p => H k p (y : ℝ) / H k p (x : ℝ)
        let D := fun k (p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ))) =>
          |r k (p.1, p.2.1) / (1 + r k (p.1, p.2.1)) -
            r k (p.1, p.2.2) / (1 + r k (p.1, p.2.2))|
        (∀ k, Integrable (D k) (P.1.prod (BM.prod BM))) ∧
        Filter.Tendsto (fun k => ∫ p, D k p ∂P.1.prod (BM.prod BM)) Filter.atTop (nhds 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨V, u, hu, hVm, hV, hmono, hzero⟩ :=
    exists_brownian_shared_noise_ratio_coupling ι U R P W hW hrecall Z hZ BM hBM
  refine ⟨V, u, hu, hVm, hV, hmono, ?_⟩
  intro lam x y hxy
  dsimp only
  let μ := P.1.prod (BM.prod BM)
  have hst (k : ℕ) : -(u k : ℝ) < 0 := neg_neg_of_pos (by exact_mod_cast hu k)
  let H := fun l k (p : BrownianStartSample HermiteSobolev.HDual) z =>
    brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), l) p) 0 (hst k).le z
  let r := fun l k p => H l k p (y : ℝ) / H l k p (x : ℝ)
  let D := fun l k (p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ))) =>
    |r l k (p.1, p.2.1) / (1 + r l k (p.1, p.2.1)) -
      r l k (p.1, p.2.2) / (1 + r l k (p.1, p.2.2))|
  let θ := fun k (p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ))) =>
    (HermiteSobolev.dualSymmetry R (.shear 0 (-lam)) p.1,
      (PathLaws.reanchorPath (-lam * (-(u k : ℝ))) p.2.1,
       PathLaws.reanchorPath (-lam * (-(u k : ℝ))) p.2.2))
  let c := Real.exp (lam * ((y : ℝ) - x))
  let C := max c (1 / c)
  change (∀ k, Integrable (D lam k) μ) ∧
    Filter.Tendsto (fun k => ∫ p, D lam k p ∂μ) Filter.atTop (nhds 0)
  -- Measurable evaluations of the family give the literal paired readouts.
  have hHm (l : ℝ) (k : ℕ) (z : ℝ) : Measurable (fun p => H l k p z) :=
    (ContinuousMap.measurable_eval _).comp
      (measurable_subtype_coe.comp (hVm.comp (measurable_const.prodMk measurable_id)))
  have hrm (l : ℝ) (k : ℕ) : Measurable (r l k) := (hHm l k y).div (hHm l k x)
  have hDm (l : ℝ) (k : ℕ) : Measurable (D l k) := by
    have h₁ := (hrm l k).comp (show Measurable (fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (p.1, p.2.1)) from by fun_prop)
    have h₂ := (hrm l k).comp (show Measurable (fun p : HermiteSobolev.HDual × (C(ℝ, ℝ) × C(ℝ, ℝ)) => (p.1, p.2.2)) from by fun_prop)
    exact ((h₁.div (measurable_const.add h₁)).sub (h₂.div (measurable_const.add h₂))).abs
  have hrpos (l : ℝ) (k : ℕ) (p : BrownianStartSample HermiteSobolev.HDual) : 0 ≤ r l k p := by
    exact (div_pos ((V (-(u k : ℝ), l) p).2 _) ((V (-(u k : ℝ), l) p).2 _)).le
  have hi (l : ℝ) (k : ℕ) : Integrable (D l k) μ := by
    apply Integrable.of_bound (hDm l k).aestronglyMeasurable 1
    filter_upwards [] with p
    have hb (q : BrownianStartSample HermiteSobolev.HDual) :
        0 ≤ r l k q / (1 + r l k q) ∧ r l k q / (1 + r l k q) ≤ 1 := by
      have hr := hrpos l k q
      exact ⟨div_nonneg hr (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have h₁ := hb (p.1, p.2.1)
    have h₂ := hb (p.1, p.2.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩
  refine ⟨hi lam, ?_⟩
  have hlim : Filter.Tendsto (fun k => ∫ p, D 0 k p ∂μ) Filter.atTop (nhds 0) := by
    simpa only [D, r, H, Rat.cast_zero] using (hzero 0 x y hxy).2
  have hmp (k : ℕ) : MeasurePreserving (θ k) μ μ :=
    brownian_real_tilt_pair_measurePreserving ι U R P BM hBM lam (-lam * (-(u k : ℝ)))
  -- The common map preserves the zero-tilt expectation at every index.
  have hmap (k : ℕ) : (∫ p, D 0 k (θ k p) ∂μ) = ∫ p, D 0 k p ∂μ := by
    have hm : AEStronglyMeasurable (D 0 k) (Measure.map (θ k) μ) := by
      rw [(hmp k).map_eq]
      exact (hi 0 k).aestronglyMeasurable
    have he := integral_map (hmp k).measurable.aemeasurable hm
    rw [(hmp k).map_eq] at he
    exact he.symm
  have hbound (k : ℕ) : ∀ᵐ p ∂μ, D lam k p ≤ C * D 0 k (θ k p) := by
    filter_upwards [brownian_real_tilt_paired_ratio_ae ι U R P W hW hrecall Z hZ BM hBM
      V hV lam (-(u k : ℝ)) (hst k) x y] with p hp
    have h₁ := hp p.2.1 (by simp)
    have h₂ := hp p.2.2 (by simp)
    change r lam k (p.1, p.2.1) = c * r 0 k ((θ k p).1, (θ k p).2.1) at h₁
    change r lam k (p.1, p.2.2) = c * r 0 k ((θ k p).1, (θ k p).2.2) at h₂
    change |r lam k (p.1, p.2.1) / (1 + r lam k (p.1, p.2.1)) -
      r lam k (p.1, p.2.2) / (1 + r lam k (p.1, p.2.2))| ≤ _
    rw [h₁, h₂]
    exact real_tilt_readout_scale c _ _ (Real.exp_pos _) (hrpos 0 k _) (hrpos 0 k _)
  have hint (k : ℕ) : Integrable (fun p => D 0 k (θ k p)) μ :=
    (hmp k).integrable_comp_of_integrable (hi 0 k)
  have hupper (k : ℕ) : (∫ p, D lam k p ∂μ) ≤ C * ∫ p, D 0 k p ∂μ := by
    have h := integral_mono_ae (hi lam k) ((hint k).const_mul C) (hbound k)
    rw [integral_const_mul, hmap] at h
    exact h
  -- Squeeze the nonnegative expectations by the fixed multiple of the zero-tilt limit.
  apply squeeze_zero (fun k => integral_nonneg (fun p => abs_nonneg _)) hupper
  simpa only [mul_zero] using Filter.Tendsto.const_mul C hlim

end KPZErgodicity
