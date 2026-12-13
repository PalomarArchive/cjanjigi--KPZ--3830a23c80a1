module

public import KPZHorizon.Frozen.DifferenceLaw.DifferenceWeight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Probability.Distributions.Gamma
public import KPZHorizon.Horizon
public import KPZHorizon.Frozen.NoncontinuousDrift.HorizonDriftProcess
public import PathLaws.Monotone.IncrementCounts
public import KPZHorizon.DifferenceLaw
public import KPZHorizon.Frozen.NoncontinuousDrift.HorizonDriftContinuityEvent
public import KPZHorizon.HorizonExistence

@[expose] public section

open MeasureTheory Set PathLaws.Queues
open Filter Topology
open ProbabilityTheory
open scoped NNReal

namespace KPZHorizon.NoncontinuousDrift

private theorem measurableSet_continuous_of_rightContinuous
    {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (mX : ∀ t, Measurable (X t))
    (hX : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    MeasurableSet {ω | Continuous (fun t => X t ω)} := by
  -- Continuous scalar paths form a measurable image of their rational evaluations.
  let R : C(ℝ, ℝ) → (ℚ → ℝ) := fun f q => f (q : ℝ)
  have mr : Measurable R := Measurable.of_eval fun q => ContinuousMap.measurable_eval _
  have hir : Function.Injective R := by
    intro f g h
    apply ContinuousMap.ext
    exact congrFun (Rat.denseRange_cast.equalizer f.continuous g.continuous h)
  have hS := (mr.measurableEmbedding hir).measurableSet_range
  have he : {ω | Continuous (fun t => X t ω)} =
      (fun (ω : Ω) (q : ℚ) => X (q : ℝ) ω) ⁻¹' range R := by
    ext ω
    constructor
    · intro h
      exact ⟨⟨fun t => X t ω, h⟩, rfl⟩
    · rintro ⟨g, hg⟩
      have heq : (g : ℝ → ℝ) = fun t => X t ω := by
        funext t
        -- Approach every real drift from above through rational drifts.
        obtain ⟨u, _, hu, ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto
          (show Monotone ((↑) : ℚ → ℝ) from fun _ _ h => Rat.cast_le.mpr h) t
        have htgt : Tendsto (fun n => (u n : ℝ)) atTop (𝓝[>] t) :=
          tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩
        have hglim := (g.continuous.tendsto t).comp ht
        have hlim : Tendsto (fun n => X (u n : ℝ) ω) atTop (𝓝 (g t)) :=
          hglim.congr (fun n => congrFun hg (u n))
        exact tendsto_nhds_unique hlim ((hX ω t).tendsto.comp htgt)
      change Continuous (fun t => X t ω)
      rw [← heq]
      exact g.continuous
  rw [he]
  exact hS.preimage (Measurable.of_eval fun q => mX (q : ℝ))

/-- H `cor:SHEjumps`: continuity of the drift-indexed scalar horizon is
a measurable event, since its paths are right-continuous. -/
theorem measurableSet_continuityEvent (y : ℝ) :
    MeasurableSet (horizonDriftContinuityEvent y) := by
  apply measurableSet_continuous_of_rightContinuous (horizonDriftProcess y)
    (fun l => (ContinuousMap.measurable_eval y).comp
      (PathLaws.Cadlag.measurable_eval_provider l))
  intro F
  exact F.2.isRightContinuous.continuous_comp
    (show Continuous (fun f : C(ℝ, ℝ) => f y) from continuous_eval_const y)

/-- H `cor:SHEjumps`, KH-E26: a positive random variable exceeds a fixed
positive threshold with positive probability. -/
theorem exists_positive_threshold {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : ∀ᵐ ω ∂P, 0 < Y ω) :
    ∃ c : ℝ, 0 < c ∧ 0 < P {ω | c ≤ Y ω} := by
  -- The positive half-line is covered by countably many positive thresholds.
  have hcover : {ω | 0 < Y ω} ⊆
      ⋃ n : ℕ, {ω | 1 / (n + 1 : ℝ) ≤ Y ω} := by
    intro ω hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < Y ω from hω)
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hmass : P (⋃ n : ℕ, {ω | 1 / (n + 1 : ℝ) ≤ Y ω}) ≠ 0 := by
    intro hzero
    have hnull : ∀ᵐ ω ∂P,
        ω ∉ ⋃ n : ℕ, {ω | 1 / (n + 1 : ℝ) ≤ Y ω} := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hY, hnull] with ω hω hn
      exact hn (hcover hω)
    have : P Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse
    simp only [measure_univ, one_ne_zero] at this
  -- Some member of this countable cover has positive mass.
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hmass
  exact ⟨1 / (n + 1 : ℝ), one_div_pos.mpr (by positivity), hn⟩

/-- H `cor:SHEjumps`: restrict the standard complex Gamma residue limit
to positive real shapes. -/
theorem tendsto_shape_mul_gamma :
    Tendsto (fun a : ℝ => a * Real.Gamma a) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using
        (ne_of_gt ha)
  apply Filter.tendsto_ofReal_iff.mp
  simpa only [Function.comp_def, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_one] using Complex.tendsto_self_mul_Gamma_nhds_zero.comp hc

/-- H `cor:SHEjumps`: integrating the Gamma density over `[2,3]`, a subset
of the tail above one, gives a positive lower bound uniform in the shape
apart from its Gamma normalization. -/
theorem gamma_tail_lower (a : ℝ) (ha : 0 < a) :
    (Real.Gamma a)⁻¹ * ((3 : ℝ)⁻¹ * Real.exp (-3)) ≤
      (gammaMeasure a 1).real (Ioi 1) := by
  let : IsProbabilityMeasure (gammaMeasure a 1) :=
    isProbabilityMeasure_gammaMeasure ha zero_lt_one
  -- Above one, increasing the exponent from -1 to a-1 increases the power.
  have hdensity (x : ℝ) (hx : x ∈ Icc (2 : ℝ) 3) :
      (Real.Gamma a)⁻¹ * ((3 : ℝ)⁻¹ * Real.exp (-3)) ≤ gammaPDFReal a 1 x := by
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hpow : x⁻¹ ≤ x ^ (a - 1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx.1])
        (by linarith only [ha])
    have hinv : (3 : ℝ)⁻¹ ≤ x⁻¹ := inv_anti₀ hxpos hx.2
    have hexp : Real.exp (-3) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (neg_le_neg hx.2)
    rw [gammaPDFReal, ite_eq_left hxpos.le, Real.one_rpow, one_div, one_mul]
    calc
      _ ≤ (Real.Gamma a)⁻¹ * (x ^ (a - 1) * Real.exp (-x)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hinv.trans hpow) hexp (Real.exp_pos _).le
            (Real.rpow_nonneg hxpos.le _)) (inv_nonneg.mpr (Real.Gamma_pos_of_pos ha).le)
      _ = _ := (mul_assoc _ _ _).symm
  -- The interval has length one, so its constant lower bound integrates unchanged.
  have hmass : ENNReal.ofReal ((Real.Gamma a)⁻¹ * ((3 : ℝ)⁻¹ * Real.exp (-3))) ≤
      gammaMeasure a 1 (Icc (2 : ℝ) 3) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Icc]
    calc
      _ = ∫⁻ _x in Icc (2 : ℝ) 3,
          ENNReal.ofReal ((Real.Gamma a)⁻¹ * ((3 : ℝ)⁻¹ * Real.exp (-3))) := by
        simp only [lintegral_const]
        norm_num
      _ ≤ _ := lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc
        fun x hx => ENNReal.ofReal_le_ofReal (hdensity x hx))
  have htail := hmass.trans (measure_mono (show Icc (2 : ℝ) 3 ⊆ Ioi 1 from
    fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) htail
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

/-- H `cor:SHEjumps`: along reciprocal mesh sizes the inverse Gamma
normalization, multiplied by the mesh count, tends to one. -/
theorem tendsto_mesh_inv_gamma :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) *
      (Real.Gamma (((n : ℕ) : ℝ)⁻¹))⁻¹) atTop (𝓝 1) := by
  -- The reciprocal positive mesh approaches zero through positive shapes.
  have hi : Tendsto (fun n : ℕ+ => (((n : ℕ) : ℝ))⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      tendsto_PNat_val_atTop_atTop), Eventually.of_forall fun n => ?_⟩
    exact inv_pos.mpr (by exact_mod_cast n.pos)
  -- Inverting the shape-times-Gamma limit gives the scaled normalization.
  have h := (tendsto_shape_mul_gamma.comp hi).inv₀ one_ne_zero
  simpa only [Function.comp_def, mul_inv_rev, inv_inv, inv_one, mul_comm] using h

/-- H `cor:SHEjumps`, using `itm:inc_stat`: at a fixed spatial point,
the drift-indexed heights have stationary increments. -/
theorem stationary_drift_increments (β : PositiveTemperature) (y : ℝ)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    PathLaws.Monotone.has_stationary_increments (horizonDriftProcess y) P := by
  intro a
  -- Unit spatial scaling adds the same deterministic height to every drift.
  have hs := horizon_scaling_invariance_provider β unitTemperature a P P hP
    (by simpa only [temperatureProduct_unit] using hP)
  have mD : Measurable (fun G : ℝ → C(ℝ, ℝ) =>
      fun t : ℝ => G t y - G 0 y) :=
    Measurable.of_eval fun t =>
      ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply t)).sub
        ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply 0))
  have hd := (hs.comp mD).symm
  -- Subtracting the drift-zero height cancels that common deterministic term.
  convert hd using 1
  · funext F t
    change F.1 (t + a) y - F.1 a y =
      F.1 (1 * t + a) y - F.1 (1 * 0 + a) y
    simp only [one_mul, zero_add]
  · funext F t
    change F.1 t y - F.1 0 y =
      (1⁻¹ * F.1 t (1 ^ 2 * y) + a * y) -
        (1⁻¹ * F.1 0 (1 ^ 2 * y) + a * y)
    simp only [inv_one, one_pow, one_mul, add_sub_add_right_eq_sub]

/-- H `cor:SHEjumps`: the Brownian marginal makes each deterministic
drift height integrable. -/
theorem integrable_drift_height (β : PositiveTemperature) (y l : ℝ)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    Integrable (horizonDriftProcess y l) P := by
  let : IsProbabilityMeasure P := hP.1
  -- Remove the deterministic linear drift from the Brownian marginal.
  have hb := (kpz_horizon_law_characterization_provider β P hP).2.1 l
  have hc := (PathLaws.isTwoSidedBrownianReal_iff_gaussian_provider.mp hb.2).2.1 y
  have hi : Integrable (fun F : HorizonPath => F.1 l y - l * y) P := by
    simpa only [Real.sqrt_one, inv_one, one_smul, ContinuousMap.sub_apply,
      PathLaws.linearDriftPath, ContinuousMap.coe_mk, PathLaws.Cadlag.eval] using hc.1
  -- Restore the deterministic integrable constant.
  apply (hi.add (integrable_const (l * y))).congr
  exact Eventually.of_forall fun F => show F.1 l y - l * y + l * y = F.1 l y from
    sub_add_cancel _ _

/-- H `cor:SHEjumps`: at a positive spatial point, the common horizon
ordering event makes the heights nondecreasing in the drift. -/
theorem ae_monotone_drift_height (β : PositiveTemperature) (y : ℝ) (hy : 0 < y)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    ∀ᵐ F ∂P, Monotone (fun l => horizonDriftProcess y l F) := by
  let : IsProbabilityMeasure P := hP.1
  have hchar := kpz_horizon_law_characterization_provider β P hP
  have hf := (mem_ae_iff_prob_eq_one hchar.2.2.1).mpr hchar.2.2.2.1
  -- Strict ordering of spatial increments and pinning give the height order.
  filter_upwards [hf] with F hF
  intro l k hlk
  rcases lt_or_eq_of_le hlk with hlt | rfl
  · have h := hF.2 l k hlt 0 y hy
    change F.1 l y ≤ F.1 k y
    change F.1 l y - F.1 l 0 < F.1 k y - F.1 k 0 at h
    rw [hF.1 l, hF.1 k, sub_zero, sub_zero] at h
    exact h.le
  · exact le_rfl

/-- H `cor:SHEjumps` applying `lem:jumpscond`: assuming continuity at a
positive spatial point forces the scaled drift exceedance probabilities to zero. -/
theorem scaled_drift_probability_tendsto_zero_of_continuous
    (β : PositiveTemperature) (y : ℝ) (hy : 0 < y)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P)
    (hcont : ∀ᵐ F ∂P, Continuous (fun l => horizonDriftProcess y l F))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) * P.real
      (PathLaws.Monotone.incrementExceedanceEvent (horizonDriftProcess y)
        0 (((n : ℕ) : ℝ)⁻¹) ε)) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := hP.1
  -- All hypotheses of the general mesh-count lemma follow from the horizon law.
  exact PathLaws.Monotone.scaled_increment_probability_tendsto_zero_of_continuous
    P (horizonDriftProcess y)
    (fun l => (ContinuousMap.measurable_eval y).comp
      (PathLaws.Cadlag.measurable_eval_provider l))
    (stationary_drift_increments β y P hP)
    (ae_monotone_drift_height β y hy P hP) hcont
    ((integrable_drift_height β y 1 P hP).sub (integrable_drift_height β y 0 P hP)) ε hε

/-- H `cor:SHEjumps`, KH-E26: at unit temperature a positive compact
Brownian integral and the independent Gamma factor give a uniform positive
lower bound on drift exceedance probabilities after Gamma normalization. -/
theorem exceedance_lower_unit (y : ℝ) (hy : 0 < y)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law unitTemperature P) :
    ∃ ε k : ℝ, 0 < ε ∧ 0 < k ∧ ∀ a : ℝ, 0 < a →
      (Real.Gamma a)⁻¹ * k ≤ P.real
        (PathLaws.Monotone.incrementExceedanceEvent (horizonDriftProcess y) 0 a ε) := by
  let : IsProbabilityMeasure P := hP.1
  let B := fun F : HorizonPath => (Real.sqrt 1)⁻¹ •
    (F.1 0 - PathLaws.linearDriftPath 0)
  have hB : PathLaws.IsTwoSidedBrownianReal B P :=
    ((kpz_horizon_law_characterization_provider unitTemperature P hP).2.1 0).2
  let yy : ℝ≥0 := ⟨y, hy.le⟩
  have hyy : (yy : ℝ) = y := rfl
  let Z : HorizonPath → ℝ := fun F => ∫ x in 0..y,
    Real.exp (Real.sqrt 2 * B F x)
  have hZint (F : HorizonPath) : IntervalIntegrable
      (fun x => Real.exp (Real.sqrt 2 * B F x)) volume 0 y :=
    (by fun_prop : Continuous (fun x => Real.exp (Real.sqrt 2 * B F x))).intervalIntegrable _ _
  -- The compact integral is strictly positive, hence has a fixed positive threshold.
  have hZpos (F : HorizonPath) : 0 < Z F := by
    apply intervalIntegral.integral_pos hy (by fun_prop)
      (fun _ _ => (Real.exp_pos _).le)
    exact ⟨0, ⟨le_rfl, hy.le⟩, Real.exp_pos _⟩
  obtain ⟨c, hc, hpc⟩ := exists_positive_threshold P Z (.of_forall hZpos)
  let p := P.real {F | c ≤ Z F}
  have hp : 0 < p := ENNReal.toReal_pos hpc.ne' (measure_ne_top _ _)
  refine ⟨Real.log (1 + c), p * ((3 : ℝ)⁻¹ * Real.exp (-3)),
    Real.log_pos (by linarith only [hc]), by positivity, ?_⟩
  intro a ha
  let lam : OrderedDrifts 2 := ⟨![0, a], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    exact ha⟩
  have hd : differenceDrift lam = a := by simp only [differenceDrift, lam,
    Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
  obtain ⟨X, Y, hX, _, hind, hY, hlaw⟩ :=
    DifferenceLaw.half_line_law unitTemperature P hP lam P B hB
  have hxlaw : HasLaw (fun F => (X F).1) (gammaMeasure a 1) P := by
    simpa only [hd, unitTemperature, inv_one, one_pow, mul_one] using hX
  -- Positive drift only increases the compact Brownian integral.
  have hcompare : ∀ᵐ F ∂P, Z F ≤ (Y F).1 yy := by
    filter_upwards [hY] with F hF
    rw [(hF yy).2]
    apply intervalIntegral.integral_mono_on hy.le (hZint F) (hF yy).1
    intro x hx
    apply Real.exp_le_exp.mpr
    simp only [hd, unitTemperature, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg ha.le hx.1)
  have hprobY : p ≤ P.real {F | c ≤ (Y F).1 yy} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hcompare] with F hF
    exact fun hcF => hcF.trans hF
  -- Independence factors the event where both factors exceed their thresholds.
  have hprod : P.real {F | 1 < (X F).1 ∧ c ≤ (Y F).1 yy} =
      (gammaMeasure a 1).real (Ioi 1) * P.real {F | c ≤ (Y F).1 yy} := by
    have hi := (hind.comp measurable_id (ContinuousMap.measurable_eval yy)).measure_inter_preimage_eq_mul
      (s := Ioi 1) (t := Ici c)
        measurableSet_Ioi measurableSet_Ici
    have hr := congrArg ENNReal.toReal hi
    have hxprob : P {F | 1 < (X F).1} = gammaMeasure a 1 (Ioi 1) :=
      hxlaw.measure_eq measurableSet_Ioi
    simpa only [measureReal_def, ENNReal.toReal_mul, Function.comp_def, id_eq,
      Set.preimage, mem_Ioi, mem_Ici, Set.inter_def, mem_ofPred_eq, hxprob] using hr
  have hlogbound : P.real {F | 1 < (X F).1 ∧ c ≤ (Y F).1 yy} ≤
      P.real {F | Real.log (1 + c) < Real.log (1 + (X F).1 * (Y F).1 yy)} := by
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro F hF
    apply Real.log_lt_log (by linarith only [hc])
    have hfirst : c < (X F).1 * c := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hF.1 hc
    have hmul := hfirst.trans_le (mul_le_mul_of_nonneg_left hF.2 (X F).2.le)
    linarith only [hmul]
  -- Evaluate the half-line difference law at this spatial point.
  have hevent := (hlaw.comp (ContinuousMap.measurable_eval yy)).measure_mem_eq
    (measurableSet_Ioi : MeasurableSet (Ioi (Real.log (1 + c))))
  have heq : P.real (PathLaws.Monotone.incrementExceedanceEvent
      (horizonDriftProcess y) 0 a (Real.log (1 + c))) =
      P.real {F | Real.log (1 + c) < Real.log (1 + (X F).1 * (Y F).1 yy)} := by
    simpa only [horizonHalfDifference, horizonDifference, horizonDriftProcess,
      PathLaws.Monotone.incrementExceedanceEvent, differenceGammaProfile,
      ContinuousMap.coe_mk, ContinuousMap.sub_apply, Function.comp_def,
      unitTemperature, inv_one, one_mul, lam, Matrix.cons_val_one,
      Matrix.cons_val_zero, measureReal_def, hyy, Set.preimage, mem_Ioi]
        using congrArg ENNReal.toReal hevent
  rw [heq]
  calc
    _ = p * ((Real.Gamma a)⁻¹ * ((3 : ℝ)⁻¹ * Real.exp (-3))) := by ring
    _ ≤ p * (gammaMeasure a 1).real (Ioi 1) :=
      mul_le_mul_of_nonneg_left (gamma_tail_lower a ha) hp.le
    _ ≤ (gammaMeasure a 1).real (Ioi 1) * P.real {F | c ≤ (Y F).1 yy} := by
      rw [mul_comm p]
      exact mul_le_mul_of_nonneg_left hprobY measureReal_nonneg
    _ ≤ _ := hprod.symm ▸ hlogbound

/-- H `cor:SHEjumps`: the Gamma lower bound contradicts the mesh-count
limit if drift paths at a positive point were almost surely continuous. -/
theorem probability_lt_one_unit (y : ℝ) (hy : 0 < y)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law unitTemperature P) :
    P (horizonDriftContinuityEvent y) < 1 := by
  let : IsProbabilityMeasure P := hP.1
  apply lt_of_le_of_ne prob_le_one
  intro he
  have hcont := (mem_ae_iff_prob_eq_one (measurableSet_continuityEvent y)).mpr he
  obtain ⟨ε, k, hε, hk, hbound⟩ := exceedance_lower_unit y hy P hP
  have hzero := scaled_drift_probability_tendsto_zero_of_continuous
    unitTemperature y hy P hP hcont ε hε
  have hlim := tendsto_mesh_inv_gamma.mul_const k
  have hle := le_of_tendsto_of_tendsto hlim hzero (Eventually.of_forall fun n => by
    have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hbound _ (inv_pos.mpr hn)) hn.le)
  exact (not_le_of_gt hk) (by simpa only [one_mul] using hle)

/-- H `cor:SHEjumps`, using `itm:KHscale`: temperature normalization
transports noncontinuity at positive spatial points from unit temperature. -/
theorem probability_lt_one_positive (y : ℝ) (hy : 0 < y) (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    P (horizonDriftContinuityEvent y) < 1 := by
  obtain ⟨Q, hQ, _⟩ := kpz_horizon_law_exists_unique_provider unitTemperature
  have htemp : temperatureProduct unitTemperature β = β := by
    apply Subtype.ext
    exact one_mul β.1
  have hs := horizon_scaling_invariance_path_provider unitTemperature β 0 Q P hQ
    (by simpa only [htemp] using hP)
  have he := hs.measure_mem_eq (measurableSet_continuityEvent y)
  -- Nonzero height multiplication preserves continuity on the scaled side.
  have hl : (fun F : HorizonPath => (⟨horizonScaledFamily β 0 F,
        isCadlag_horizonScaledFamily β 0 F⟩ : HorizonPath)) ⁻¹'
      horizonDriftContinuityEvent y = horizonDriftContinuityEvent (β.1 ^ 2 * y) := by
    ext F
    change Continuous (fun l => β.1⁻¹ * F.1 l (β.1 ^ 2 * y) + 0 * y) ↔
      Continuous (fun l => F.1 l (β.1 ^ 2 * y))
    simp only [zero_mul, add_zero]
    exact (Homeomorph.mulLeft₀ β.1⁻¹ (inv_ne_zero β.2.ne')).comp_continuous_iff
  -- Positive drift reindexing is a homeomorphism of the whole real line.
  have hr : (fun F : HorizonPath => (⟨horizonReindexedFamily β 0 F,
        isCadlag_horizonReindexedFamily β 0 F⟩ : HorizonPath)) ⁻¹'
      horizonDriftContinuityEvent y = horizonDriftContinuityEvent y := by
    ext F
    change Continuous (fun l => F.1 (β.1 * l + 0) y) ↔ Continuous (fun l => F.1 l y)
    simp only [add_zero]
    exact (Homeomorph.mulLeft₀ β.1 β.2.ne').comp_continuous_iff'
      (f := fun l : ℝ => F.1 l y)
  rw [hl, hr] at he
  rw [← he]
  exact probability_lt_one_unit _ (mul_pos (pow_pos β.2 2) hy) Q hQ

/-- H `cor:SHEjumps`, KH-E24: translation and pinning identify the
negative spatial process with the negative of the positive spatial process. -/
theorem probability_lt_one (y : ℝ) (hy : y ≠ 0) (β : PositiveTemperature)
    (P : Measure HorizonPath) (hP : is_kpz_horizon_law β P) :
    P (horizonDriftContinuityEvent y) < 1 := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · let : IsProbabilityMeasure P := hP.1
    have hs := horizon_translation_invariance_path_provider β y P hP
    have he := hs.measure_mem_eq (measurableSet_continuityEvent (-y))
    have hchar := kpz_horizon_law_characterization_provider β P hP
    have hfull := (mem_ae_iff_prob_eq_one hchar.2.2.1).mpr hchar.2.2.2.1
    -- On the common pinned event, translation to y gives minus the height at y.
    have hevent : (fun F : HorizonPath => (⟨horizonReanchorFamily y F,
          isCadlag_horizonReanchorFamily y F⟩ : HorizonPath)) ⁻¹'
        horizonDriftContinuityEvent (-y) =ᵐ[P] horizonDriftContinuityEvent y := by
      filter_upwards [hfull] with F hF
      have hpin : ∀ l : ℝ, F.1 l 0 = 0 := hF.1
      apply propext
      change Continuous (fun l => F.1 l (-y + y) - F.1 l y) ↔
        Continuous (fun l => F.1 l y)
      simp only [neg_add_cancel, hpin, zero_sub]
      constructor
      · intro h
        apply h.neg.congr
        intro l
        change -(-F.1 l y) = F.1 l y
        exact neg_neg _
      · intro h
        apply h.neg.congr
        intro l
        rfl
    have hmeasure := measure_congr hevent
    change P ((fun F : HorizonPath => (⟨horizonReanchorFamily y F,
      isCadlag_horizonReanchorFamily y F⟩ : HorizonPath)) ⁻¹'
        horizonDriftContinuityEvent (-y)) = P (horizonDriftContinuityEvent (-y)) at he
    rw [← hmeasure, he]
    exact probability_lt_one_positive (-y) (neg_pos.mpr hneg) β P hP
  · exact probability_lt_one_positive y hpos β P hP

end KPZHorizon.NoncontinuousDrift

end
