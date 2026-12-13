module

public import KPZErgodicity.Main.Shape.GreenBoundedGap
public import KPZErgodicity.Main.Green.StationaryMeanMoments
public import PathLaws.Brownian.MaximalTail
public import PathLaws.Brownian.DriftedLawsAux
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section

/-! # Brownian-start cell: reciprocal Green input

The compact reciprocal moment used in the negative-height estimate for KE39.
-/

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The reciprocal normalized Green supremum on the fixed space-time slab has
some positive finite moment, by `greenBoxPowerSup_slab_moments_le_width`
(`Z-cont1`). -/
theorem brownianStartCell_green_reciprocal_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ k : ℕ, 0 < k ∧
      (∫⁻ ω, greenBoxPowerSup (-(k : ℝ)) 2 4 (Z ω) ∂P) < ∞ := by
  -- Specialize the accepted slab moment and remove its time translation by law.
  obtain ⟨k, hk, A, hA, hbound⟩ :=
    greenBoxPowerSup_slab_moments_le_width P W hW Z hZ 2 (by norm_num)
  refine ⟨k, hk, ?_⟩
  have hb := (hbound 4 (by norm_num) 0).2
  rw [(greenBoxPowerSup_timeShift_identDistrib P W hW Z hZ
    (-(k : ℝ)) 2 4 0).lintegral_eq] at hb
  exact hb.trans_lt (ENNReal.mul_lt_top hA (by finiteness))


/-- The Gaussian heat law assigns mass at least three quarters to the fixed
source interval, by `meas_ge_le_variance_div_sq` and the Gaussian variance
formula. This is the compact heat-mass step for KE39. -/
theorem brownianStartCell_gaussian_mass (t x : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : |x| ≤ 1) :
    ENNReal.ofReal (3 / 4 : ℝ) ≤
      gaussianReal x (NNReal.mk t ht) (Set.Icc (-3) 3) := by
  let μ := gaussianReal x (NNReal.mk t ht)
  let : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal x (NNReal.mk t ht)
  -- Chebyshev controls the complement of the centered radius-two interval.
  have htail : μ {y : ℝ | 2 ≤ |y - x|} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have h := meas_ge_le_variance_div_sq (μ := μ)
      (X := fun y : ℝ => y) (memLp_id_gaussianReal 2) (show (0 : ℝ) < 2 by norm_num)
    dsimp only [μ] at h
    rw [integral_id_gaussianReal, variance_fun_id_gaussianReal] at h
    simp only [NNReal.coe_mk] at h
    calc
      _ ≤ ENNReal.ofReal (t / 2 ^ 2) := h
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_le_ofReal (by nlinarith)
  -- The centered interval is contained in the fixed source interval.
  have hsub : (Set.Icc (-3 : ℝ) 3)ᶜ ⊆ {y : ℝ | 2 ≤ |y - x|} := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_ofPred_eq] at hy ⊢
    have hx' := abs_le.mp hx
    rcases hy with hy | hy
    · have : y - x ≤ -2 := by linarith
      exact (neg_le_abs (y - x)).trans' (by linarith)
    · have : 2 ≤ y - x := by linarith
      exact this.trans (le_abs_self _)
  -- Subtract the complement bound from the total probability.
  have hc : μ ((Set.Icc (-3 : ℝ) 3)ᶜ) ≤ ENNReal.ofReal (1 / 4 : ℝ) := (measure_mono hsub).trans htail
  have hs := measure_add_measure_compl (μ := μ) (measurableSet_Icc : MeasurableSet (Set.Icc (-3 : ℝ) 3))
  have hs' : μ (Set.Icc (-3 : ℝ) 3) + μ ((Set.Icc (-3 : ℝ) 3)ᶜ) = 1 := by simpa using hs
  have hsum : (1 : ℝ≥0∞) ≤ μ (Set.Icc (-3 : ℝ) 3) + ENNReal.ofReal (1 / 4 : ℝ) := by
    calc
      1 = μ (Set.Icc (-3 : ℝ) 3) + μ ((Set.Icc (-3 : ℝ) 3)ᶜ) := hs'.symm
      _ ≤ _ := by simpa only [add_comm] using add_le_add_right hc (μ (Set.Icc (-3 : ℝ) 3))
  have hnum : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  apply ENNReal.le_of_add_le_add_right (ENNReal.ofReal_ne_top)
  rw [hnum]
  exact hsum


/-- The positive-time Brownian-start integral is bounded below by three
quarters of any nonnegative Green and initial-profile lower bounds on the
fixed source interval. This uses `brownianStartValue_solution` and
`brownianStartCell_gaussian_mass` (KE39, SHE). -/
theorem brownianStartCell_positive_value_lower_bound
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ)) (lam : ℝ)
    (u : BrownianStartSolution) (hu : is_brownian_start_solution z B lam 0 u)
    (t x g b : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hx : |x| ≤ 1)
    (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hz : ∀ y, 0 ≤ z (⟨(0, y, t, x), ht.le⟩, 1))
    (hgz : ∀ y ∈ Set.Icc (-3 : ℝ) 3, g ≤ z (⟨(0, y, t, x), ht.le⟩, 1))
    (hB : ∀ y ∈ Set.Icc (-3 : ℝ) 3, b ≤ Real.exp (B y + lam * y)) :
    (3 / 4 : ℝ) * (g * b) ≤ brownianStartValue 0 u t ht.le x := by
  -- Rewrite the actual solution as an expectation under the heat law.
  let μ := gaussianReal x (NNReal.mk t ht.le)
  let : IsProbabilityMeasure μ := ProbabilityTheory.instIsProbabilityMeasureGaussianReal x (NNReal.mk t ht.le)
  let f : ℝ → ℝ := fun y => z (⟨(0, y, t, x), ht.le⟩, 1) * Real.exp (B y + lam * y)
  have hv := brownianStartValue_solution z B lam 0 u hu t ht x
  have heq : (fun y => GreensCDRP.heat t (x-y) * f y) =
      (fun y => GreensCDRP.greenFunction z 1 0 y t x ht * (brownianTiltFamily B lam).1 y) := by
    funext y
    change GreensCDRP.heat t (x-y) * (z (⟨(0,y,t,x), ht.le⟩, 1) * Real.exp (B y + lam*y)) =
      (GreensCDRP.heat (t-0) (x-y) * z (⟨(0,y,t,x), ht.le⟩, 1)) * Real.exp (B y + lam*y)
    simp only [sub_zero]
    ring
  have hi : Integrable f μ := (StationaryMean.integrable_gaussian_iff_heat t ht x _).mpr
      (heq ▸ hv.2.2.2.1)
  have hval : brownianStartValue 0 u t ht.le x = ∫ y, f y ∂μ := by
    rw [StationaryMean.integral_gaussian_eq_heat t ht x _ hi, heq]
    exact hv.2.2.2.2.2.2
  -- Transfer the fixed-interval mass estimate to real measure.
  have hmass : (3 / 4 : ℝ) ≤ (μ (Set.Icc (-3 : ℝ) 3)).toReal := by
    have h := brownianStartCell_gaussian_mass t x ht.le ht1 hx
    have hh := ENNReal.toReal_mono (measure_ne_top μ _) h
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/4)] using hh
  -- Compare the integrand with the lower constant on the source interval.
  have hI : Integrable ((Set.Icc (-3 : ℝ) 3).indicator (fun _ => g*b)) μ :=
    (integrable_const (g*b)).indicator measurableSet_Icc
  have hpoint : ∀ y, (Set.Icc (-3 : ℝ) 3).indicator (fun _ => g*b) y ≤ f y := by
    intro y
    by_cases hy : y ∈ Set.Icc (-3 : ℝ) 3
    · simp only [Set.indicator_of_mem hy]
      exact mul_le_mul (hgz y hy) (hB y hy) hb (hz y)
    · simp only [Set.indicator_of_notMem hy]
      exact mul_nonneg (hz y) (Real.exp_pos _).le
  have hcomp := integral_mono hI hi hpoint
  rw [integral_indicator_const _ measurableSet_Icc] at hcomp
  rw [hval]
  calc
    (3/4 : ℝ) * (g*b) ≤ (μ (Set.Icc (-3 : ℝ) 3)).toReal * (g*b) :=
      mul_le_mul_of_nonneg_right hmass (mul_nonneg hg hb)
    _ ≤ ∫ y, f y ∂μ := by simpa only [measureReal_def, smul_eq_mul] using hcomp


/-- The two half-path maxima and deterministic drift give a common lower
bound for the tilted initial profile on the source interval. This uses
`PathLaws.pathAbsMax_le_iff_provider` (KE39, SHE). -/
theorem brownianStartCell_tilt_lower_bound
    (B : C(ℝ, ℝ)) (lam : ℝ) (y : ℝ) (hy : y ∈ Set.Icc (-3 : ℝ) 3) :
    Real.exp (-(PathLaws.pathAbsMax 3 ⟨fun u : ℝ≥0 => B u, B.continuous.comp NNReal.continuous_coe⟩ +
        PathLaws.pathAbsMax 3 ⟨fun u : ℝ≥0 => B (-u), B.continuous.comp NNReal.continuous_coe.neg⟩ + 3 * |lam|)) ≤
      Real.exp (B y + lam * y) := by
  let Bp : C(ℝ≥0, ℝ) := ⟨fun u => B u, B.continuous.comp NNReal.continuous_coe⟩
  let Bm : C(ℝ≥0, ℝ) := ⟨fun u => B (-u), B.continuous.comp NNReal.continuous_coe.neg⟩
  have hBp : 0 ≤ PathLaws.pathAbsMax 3 Bp := norm_nonneg _
  have hBm : 0 ≤ PathLaws.pathAbsMax 3 Bm := norm_nonneg _
  -- The point belongs to one of the two half-path intervals.
  have hB : |B y| ≤ PathLaws.pathAbsMax 3 Bp + PathLaws.pathAbsMax 3 Bm := by
    by_cases hy0 : 0 ≤ y
    · let r : ℝ≥0 := ⟨y, hy0⟩
      have hr : r ≤ 3 := by exact_mod_cast hy.2
      have hp := (PathLaws.pathAbsMax_le_iff_provider 3 Bp _).1 le_rfl r hr
      exact hp.trans (le_add_of_nonneg_right hBm)
    · let r : ℝ≥0 := ⟨-y, neg_nonneg.mpr (le_of_not_ge hy0)⟩
      have hr : r ≤ 3 := by exact_mod_cast (show -y ≤ 3 by linarith [hy.1])
      have hm := (PathLaws.pathAbsMax_le_iff_provider 3 Bm _).1 le_rfl r hr
      have hm' : |B y| ≤ PathLaws.pathAbsMax 3 Bm := by
        change |B (-(-y))| ≤ PathLaws.pathAbsMax 3 Bm at hm
        simpa only [neg_neg] using hm
      exact hm'.trans (le_add_of_nonneg_left hBp)
  -- Bound the deterministic drift on the fixed interval.
  have hyabs : |y| ≤ 3 := abs_le.mpr hy
  have hdrift : -(3 * |lam|) ≤ lam * y := by
    have hab : |lam * y| ≤ |lam| * 3 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hyabs (abs_nonneg lam)
    linarith [neg_le_abs (lam*y)]
  apply Real.exp_le_exp.mpr
  change -(PathLaws.pathAbsMax 3 Bp + PathLaws.pathAbsMax 3 Bm + 3 * |lam|) ≤ B y + lam * y
  linarith [neg_le_abs (B y)]

private theorem memLp_four_of_integrable_exp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω => Real.exp (f ω)) μ) : MemLp f 4 μ := by
  -- The fourth term of the exponential series bounds the fourth power.
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num) (by norm_num)).1
  have hb := hi.const_mul 24
  apply hb.mono' (hf.norm.pow_const _).aestronglyMeasurable
  filter_upwards with ω
  have hp := Real.pow_div_factorial_le_exp (f ω) (hn ω) 4
  norm_num [Nat.factorial] at hp
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hn ω)]
  rw [Real.rpow_ofNat]
  rw [abs_of_nonneg (pow_nonneg (hn ω) 4)]
  linarith only [hp]

/-- The literal Brownian-start solution has a common nonnegative fourth-moment
bound for its negative height on the unit cell (KE39). The Green input is
`brownianStartCell_green_reciprocal_moment` and the Brownian input is
`PathLaws.brownian_exp_abs_max_moment_provider` on each half-line. -/
theorem brownianStartCell_negative_height_memLp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam : ℝ) (U : Ω × C(ℝ, ℝ) → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (U p)) :
    ∃ G : Ω × C(ℝ, ℝ) → ℝ, Measurable G ∧ (∀ p, 0 ≤ G p) ∧
      MemLp G 4 (P.prod BM) ∧
      ∀ᵐ p ∂P.prod BM, ∀ (t x : ℝ) (ht : 0 ≤ t), t ≤ 1 → |x| ≤ 1 →
        max 0 (-Real.log (brownianStartValue 0 (U p) t ht x)) ≤ G p := by
  -- The reciprocal slab moment controls the positive part of its logarithm.
  obtain ⟨k, hk, hkint⟩ := brownianStartCell_green_reciprocal_moment P W hW Z hZ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let A : Ω → ℝ≥0∞ := fun ω => greenBoxPowerSup (-(k : ℝ)) 2 4 (Z ω)
  have hAm : Measurable A := (measurable_greenBoxPowerSup _ _ _).comp hZ.1
  have hAfin : ∀ᵐ ω ∂P, A ω < ∞ := ae_lt_top hAm hkint.ne
  let L : Ω → ℝ := fun ω => Real.log (max 1 (A ω).toReal)
  have hLm : Measurable L := (measurable_const.max hAm.ennreal_toReal).log
  have hLn (ω : Ω) : 0 ≤ L ω := Real.log_nonneg (le_max_left _ _)
  have hAi : Integrable (fun ω => (A ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hAm.aemeasurable hkint.ne
  have hLi : Integrable (fun ω => Real.exp (L ω)) P := by
    apply ((integrable_const (1 : ℝ)).add hAi).mono' hLm.exp.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change Real.exp (Real.log (max 1 (A ω).toReal)) ≤ 1 + (A ω).toReal
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    exact max_le (le_add_of_nonneg_right ENNReal.toReal_nonneg) (le_add_of_nonneg_left zero_le_one)
  have hLp : MemLp (fun ω => L ω / (k : ℝ)) 4 P := by
    simpa only [div_eq_mul_inv, mul_comm] using
      (memLp_four_of_integrable_exp hLm hLn hLi).const_mul (k : ℝ)⁻¹
  -- Read the two half-path maxima under their Brownian marginal laws.
  let Bp : C(ℝ, ℝ) → C(ℝ≥0, ℝ) :=
    fun B => ⟨fun u => B u, B.continuous.comp NNReal.continuous_coe⟩
  let Bm : C(ℝ, ℝ) → C(ℝ≥0, ℝ) :=
    fun B => ⟨fun u => B (-u), B.continuous.comp NNReal.continuous_coe.neg⟩
  let Mp : C(ℝ, ℝ) → ℝ := fun B => PathLaws.pathAbsMax 3 (Bp B)
  let Mm : C(ℝ, ℝ) → ℝ := fun B => PathLaws.pathAbsMax 3 (Bm B)
  have hmax (F : C(ℝ, ℝ) → C(ℝ≥0, ℝ)) (hm : Measurable F)
      (hb : IsBrownianReal (fun t B => F B t) BM) :
      Measurable (fun B => PathLaws.pathAbsMax 3 (F B)) ∧
        MemLp (fun B => PathLaws.pathAbsMax 3 (F B)) 4 BM := by
    -- Restriction followed by the supremum norm is continuous.
    have hM : Measurable (fun B => PathLaws.pathAbsMax 3 (F B)) :=
      (ContinuousMap.continuous_restrict (Set.Icc 0 (3 : ℝ≥0))).norm.measurable.comp hm
    have hi := (PathLaws.brownian_exp_abs_max_moment_provider BM F hb 3 1).1
    exact ⟨hM, memLp_four_of_integrable_exp hM (fun _ => norm_nonneg _)
      (by simpa only [one_mul] using hi)⟩
  have hstd := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM id).2 hBM
  have hp : Measurable Mp ∧ MemLp Mp 4 BM :=
    hmax Bp (ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (t : ℝ)) hstd.1
  have hm : Measurable Mm ∧ MemLp Mm 4 BM :=
    hmax Bm (ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (-(t : ℝ))) hstd.2.1
  -- Independence enters through the product law. The bound is a sum of marginal readouts.
  let D : C(ℝ, ℝ) → ℝ := fun B => Mp B + Mm B + 3 * |lam|
  have hDn (B : C(ℝ, ℝ)) : 0 ≤ D B :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  let c : ℝ := -Real.log (3 / 4)
  have hcn : 0 ≤ c := neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
  let G : Ω × C(ℝ, ℝ) → ℝ := fun p => L p.1 / (k : ℝ) + D p.2 + c
  have hGm : Measurable G :=
    (((hLm.comp measurable_fst).div_const _).add
      (((hp.1.add hm.1).add measurable_const).comp measurable_snd)).add measurable_const
  have hGn (p : Ω × C(ℝ, ℝ)) : 0 ≤ G p :=
    add_nonneg (add_nonneg (div_nonneg (hLn _) hkpos.le) (hDn _)) hcn
  have hGp : MemLp G 4 (P.prod BM) :=
    ((hLp.comp_fst BM).add ((hp.2.add hm.2 |>.add (memLp_const _)).comp_snd P)).add
      (memLp_const _)
  refine ⟨G, hGm, hGn, hGp, ?_⟩
  -- On one product-law event the field is positive everywhere and the slab supremum is finite.
  have hgreen := GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hAfin,
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)).ae hgreen, hU] with p hpfin hpos hu
  intro t x ht ht1 hx
  have hprofile (y : ℝ) (hy : y ∈ Set.Icc (-3 : ℝ) 3) :
      Real.exp (-D p.2) ≤ Real.exp (p.2 y + lam * y) :=
    brownianStartCell_tilt_lower_bound p.2 lam y hy
  apply max_le (hGn p)
  rcases eq_or_lt_of_le ht with rfl | htpos
  · -- The initial clause gives the same bound at the zero-time edge.
    have he : brownianStartValue 0 (U p) 0 ht x = Real.exp (p.2 x + lam * x) := by
      simpa only [brownianStartValue, sub_self, brownianTiltFamily,
        KPZInvariance.initialProfile, ContinuousMap.coe_mk] using hu.1 x
    have hx3 : x ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp (hx.trans (by norm_num))
    have hb := Real.exp_le_exp.mp (hprofile x hx3)
    rw [he, Real.log_exp]
    dsimp only [G]
    linarith only [hb, hcn, div_nonneg (hLn p.1) hkpos.le]
  · -- Each source point in the heat interval belongs to the reciprocal slab.
    have hgz (y : ℝ) (hy : y ∈ Set.Icc (-3 : ℝ) 3) :
        Real.exp (-(L p.1 / (k : ℝ))) ≤ Z p.1 (⟨(0, y, t, x), ht⟩, 1) := by
      let q : ↥(GreensCDRP.timeSpaceBox 2 4) :=
        ⟨(0, y, t, x), ht, by constructor <;> norm_num,
          ⟨by linarith only [ht], by linarith only [ht1]⟩,
          ⟨by linarith only [hy.1], by linarith only [hy.2]⟩,
          ⟨by linarith only [(abs_le.mp hx).1], by linarith only [(abs_le.mp hx).2]⟩⟩
      let z : ℝ := Z p.1 (⟨(0, y, t, x), ht⟩, 1)
      have hz : 0 < z := hpos 0 y t x 1 ht
      have hs : ENNReal.ofReal z ^ (-(k : ℝ)) ≤ A p.1 :=
        le_iSup (fun q : ↥(GreensCDRP.timeSpaceBox 2 4) =>
          ENNReal.ofReal (Z p.1 (⟨q.1, q.2.1⟩, 1)) ^ (-(k : ℝ))) q
      have hr := ENNReal.toReal_mono hpfin.ne hs
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hz.le] at hr
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hz _) (hr.trans (le_max_right 1 _))
      rw [Real.log_rpow hz] at hl
      apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hz)
      rw [← neg_div]
      apply (div_le_iff₀ hkpos).mpr
      linarith only [show -(k : ℝ) * Real.log z ≤ L p.1 from hl]
    -- Multiply the two lower factors and the fixed heat mass, then take logarithms.
    have hv := brownianStartCell_positive_value_lower_bound (Z p.1) p.2 lam (U p) hu
      t x (Real.exp (-(L p.1 / (k : ℝ)))) (Real.exp (-D p.2))
      htpos ht1 hx (Real.exp_pos _).le (Real.exp_pos _).le
      (fun y => (hpos 0 y t x 1 ht).le) hgz hprofile
    have hl := Real.log_le_log (by positivity : 0 < (3 / 4 : ℝ) *
        (Real.exp (-(L p.1 / (k : ℝ))) * Real.exp (-D p.2))) hv
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hl
    change -Real.log (brownianStartValue 0 (U p) t ht x) ≤ L p.1 / (k : ℝ) + D p.2 + c
    dsimp only [c]
    linarith only [hl]

end KPZErgodicity
