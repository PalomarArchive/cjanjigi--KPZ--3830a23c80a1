module

public import KPZInvariance.Frozen.BI.K13NormalizedError.FourPathGibbsDensity
public import KPZInvariance.Frozen.BI.K13NormalizedError.PreMeetingOccupation
public import KPZInvariance.FourPath.Gibbs
public import KPZInvariance.FourPath.SecondMoment
public import KPZInvariance.FourPath.DriftHeat
public import KPZInvariance.Moments.SuperpositionInverse
public import PathLaws.Brownian.KilledOccupation
public import PathLaws.Brownian.MaximalTail
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws GaussianAnalysis
open scoped NNReal ENNReal Topology Convolution

local notation "W₄" => Fin 4 → C(ℝ≥0, ℝ)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "P₂(" T ")" => C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)

universe u v

namespace KPZInvariance.ErrorAux

/-- Each coordinate of the independent reference law is standard Brownian
motion, as used for the maximum estimate in [BI-4.8]. -/
theorem coordinate_brownian {ι : Type*} [Fintype ι] (ν : StandardWienerLaw) (i : ι) : IsBrownianReal (fun u (w : ι → C(ℝ≥0, ℝ)) => w i u)
      (Measure.pi (fun _ : ι => ν.1.toMeasure)) := by
  refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall fun w => (w i).continuous⟩
  exact (ν.2.hasLaw I).comp (measurePreserving_eval (fun _ : ι => ν.1.toMeasure) i).hasLaw

/-- The finite time measure on an ordered stopped interval pushes forward
to its literal real interval; the time convention in [BI-4.8]. -/
theorem stopped_time_map {T : ℝ≥0} (a b : Iic T) : MeasurePreserving (fun v : Iic T => (v.1 : ℝ)) ((occupationTimeMeasure T).restrict (Ioc a b))
      (volume.restrict (Ioc (a.1 : ℝ) (b.1 : ℝ))) := by
  have hm : Measurable (fun v : Iic T => (v.1 : ℝ)) := by fun_prop
  refine ⟨hm, ?_⟩
  have h := Measure.restrict_map (μ := occupationTimeMeasure T) (s := Ioc (a.1 : ℝ) (b.1 : ℝ)) hm measurableSet_Ioc
  rw [map_occupationTimeMeasure_provider, Measure.restrict_restrict measurableSet_Ioc] at h
  have hs : Ioc (a.1 : ℝ) (b.1 : ℝ) ∩ Icc 0 (T : ℝ) = Ioc (a.1 : ℝ) (b.1 : ℝ) := by
    apply inter_eq_left.mpr
    intro z hz
    exact ⟨a.1.2.trans hz.1.le, hz.2.trans b.2⟩
  rw [hs] at h
  exact h.symm

/-- A nonnegative real moment controls its finite Lᵖ norm. This is the
conversion from the reference exponential moments in [BI-4.8]. -/
theorem norm_bound_of_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (p : ℝ) (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω) (hi : Integrable (fun ω => f ω ^ p) μ) (B : ℝ) (hb : (∫ ω, f ω ^ p ∂μ) ≤ B) :
    MemLp f (ENNReal.ofReal p) μ ∧ eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B ^ p⁻¹) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnorm : (fun ω => ‖f ω‖ ^ (ENNReal.ofReal p).toReal) = fun ω => f ω ^ p := by
    funext ω
    rw [Real.norm_of_nonneg (hn ω), ENNReal.toReal_ofReal hp.le]
  have hLp := (integrable_norm_rpow_iff hf hp0 ENNReal.ofReal_ne_top).mp (hnorm ▸ hi)
  refine ⟨hLp, ?_⟩
  rw [hLp.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top, hnorm, ENNReal.toReal_ofReal hp.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (hn ω) p) hb (inv_nonneg.mpr hp.le))

/-- Cauchy–Schwarz separates the running potential and terminal reward in
the positive reference moment estimate of [BI-4.8]. -/
theorem weight_moment_bound (T : ℝ≥0) (φ : RealMollifier) (p : ℝ) (hp : 0 < p) : ∃ B : ℝ, 0 < B ∧ ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 →
      ∀ (D : SmoothFeynmanKacData (Fin 4)), (∀ y, D.potential y = fourPathPotential φ ε y) → (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) →
        ∀ (ν : StandardWienerLaw) (x : E₄),
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure); Integrable (fun w => feynmanKacWeight D T x w ^ p) μ ∧ (∫ w, feynmanKacWeight D T x w ^ p ∂μ) ≤
            B * Real.exp (2 * p * ∑ i, |x i|) := by
  obtain ⟨B, hB, hb⟩ := DriftHeatAux.weight_moment_bound T φ p hp
  refine ⟨B, hB, fun ε hε data hV hG ν x => ?_⟩
  exact hb ε hε data hV hG _ _
    (isBrownianVectorOn_pi_provider (fun _ : Fin 4 => ν.1) (fun _ => ν.2) T) T le_rfl x

/-- Dividing the difference of independent reference coordinates by √2
gives standard Brownian motion; the scaling used in [BI-4.7]. -/
theorem normalized_difference_brownian {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : StandardWienerLaw) (i j : ι) (hij : i ≠ j) :
    IsBrownianReal (fun t (w : ι → C(ℝ≥0, ℝ)) => (w j t - w i t) / Real.sqrt 2) (Measure.pi (fun _ : ι => ν.1.toMeasure)) := by
  let μ := Measure.pi (fun _ : ι => ν.1.toMeasure)
  let ℱ := brownianVectorNaturalFiltration (ι := ι)
  let X := fun t (w : ι → C(ℝ≥0, ℝ)) => (w j t - w i t) / Real.sqrt 2
  have hvector (T : ℝ≥0) : IsBrownianVectorOn ℱ (1 : Matrix (Fin 1) (Fin 1) ℝ) T (fun u w => WithLp.toLp 2 (fun _ : Fin 1 => X u.1 w)) μ := by
    have hd := (isBrownianVectorOn_pi_provider (fun _ : ι => ν.1) (fun _ => ν.2) T).difference_provider i j hij
    let L : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (Real.sqrt 2)⁻¹
    have hc : L * ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * L.transpose = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      ext a b
      fin_cases a
      fin_cases b
      rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one]
      change 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) = 1
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp
      nlinarith only [hs]
    have h := hd.linear_image_provider L
    rw [hc] at h
    convert h using 1
    funext u w
    ext k
    simp only [L, Matrix.mulVec, dotProduct, Fin.sum_univ_one, brownianCoordinateDifference, PiLp.toLp_apply, brownianVectorEval, X, div_eq_mul_inv, mul_comm]
  -- Restrict the full filtration to the natural filtration of the scalar difference.
  have hadapt (t) : Measurable[ℱ t] (X t) :=
    ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp _ _)).comp ((hvector t).adapted ⟨t, le_rfl⟩)
  have hm (t) : Measurable (X t) := (hadapt t).mono (ℱ.le t) le_rfl
  have hemb : Measurable (fun z : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => z)) :=
    (WithLp.measurable_toLp _ _).comp (Measurable.of_eval fun _ => measurable_id)
  apply (isBrownianReal_iff_forall_isBrownianVectorOn_provider X μ hm).mpr
  intro T
  have h := hvector T
  refine ⟨h.probability, h.posSemidef, h.zero, ?_, h.continuous, h.hasLaw_sub, ?_⟩
  · intro u
    have hs := (Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) u.1).measurable
    exact hemb.comp hs
  · intro s t hst
    apply indep_of_indep_of_le_right (h.indep_past s t hst)
    change (⨆ u ≤ s.1, MeasurableSpace.comap (X u) inferInstance) ≤ ℱ s.1
    exact iSup₂_le fun u hu => ((hadapt u).mono (ℱ.mono hu) le_rfl).comap_le

/-- P9 applies to a difference of independent reference coordinates. The
occupation is capped at its first zero, as in [BI-4.7] and [BI-4.8]. -/
theorem reference_occupation_bounds (p : ℝ) (hp : 1 ≤ p) (A K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (ν : StandardWienerLaw) (ε : ℝ≥0), 0 < ε → ∀ (V : ℝ → ℝ≥0), Measurable V →
      (∫⁻ z : ℝ, (V z : ℝ≥0∞)) ≤ 1 → (∀ z, (A : ℝ) * ε < |z| → V z = 0) → (∀ z, V z ≤ K / ε) → ∀ (T : ℝ≥0) (x : E₄) (i j : Fin 4), i ≠ j →
        let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure);
        let X := fun t (w : W₄) => (x j + w j t) - (x i + w i t);
        let τ := hittingBtwn X {0} 0 T;
        let O := fun n w => intervalPotentialOccupation (fun z => V z ^ n) X (fun _ => 0) τ w; (∀ w, O 1 w ≠ ∞ ∧ O 2 w ≠ ∞) ∧
        MemLp (fun w => (O 1 w).toReal) (ENNReal.ofReal p) μ ∧ MemLp (fun w => (O 2 w).toReal) (ENNReal.ofReal p) μ ∧
        eLpNorm (fun w => (O 1 w).toReal) (ENNReal.ofReal p) μ ≤ (C * ε : ℝ≥0) ∧ eLpNorm (fun w => (O 2 w).toReal) (ENNReal.ofReal p) μ ≤ (C : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := brownian_intervalPotentialOccupation_uniform_bounds_provider p hp A K
  refine ⟨C, ?_⟩
  intro ν ε hε V hV hmass hs hb T x i j hij
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let c : (W₄) → C(ℝ≥0, ℝ) := fun w => ⟨fun t => (w j t - w i t) / Real.sqrt 2, ((w j).continuous.sub (w i).continuous).div_const _⟩
  have hc : Measurable c := ContinuousMap.measurable_iff_eval.mpr fun t => by
    exact (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j)).sub ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))).div_const _
  let W : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨μ.map c, inferInstance⟩
  have hW := brownian_continuousPath_map μ c (normalized_difference_brownian ν i j hij)
  let d := x j - x i
  let Y := varianceTwoPathEvalReal d
  let τ := hittingBtwn Y {0} 0 T
  have hY (w : C(ℝ≥0, ℝ)) : Continuous (fun t => Y t w) := by
    unfold Y varianceTwoPathEvalReal varianceTwoPathEval
    fun_prop
  have hstop := isStoppingTime_hittingBtwn_of_continuous_provider (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)))
    Y {0} T isClosed_singleton hY (fun t => by
      change Measurable (Y t)
      unfold Y varianceTwoPathEvalReal varianceTwoPathEval
      exact measurable_const.add (measurable_const.add ((ContinuousMap.measurable_eval t).const_mul _)))
  have hτ : Measurable τ := by
    exact hstop.measurable'.untopD 0
  obtain ⟨hfinite, hLp1, hLp2, hn1, hn2⟩ := hC W hW ε hε V hV hmass hs hb d T (fun _ => 0) τ measurable_const hτ
    (Filter.Eventually.of_forall fun _ => ⟨zero_le, le_rfl⟩)
  have heval (t) (w) : Y t (c w) = (x j + w j t) - (x i + w i t) := by
    dsimp only [Y, varianceTwoPathEvalReal, varianceTwoPathEval, c, d, ContinuousMap.coe_mk, NNReal.coe_zero, zero_add]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    ring
  have hhit (w) : τ (c w) = hittingBtwn (fun t (w : W₄) => (x j + w j t) - (x i + w i t)) {0} 0 T w := by
    exact congrArg (fun f : ℝ≥0 → ℝ => hittingBtwn (fun t (_ : Unit) => f t) {0} 0 T ()) (funext fun t => heval t w)
  have heq (n : ℕ) (w) : intervalPotentialOccupation (fun z => V z ^ n) Y (fun _ => 0) τ (c w) = intervalPotentialOccupation (fun z => V z ^ n)
        (fun t (w : W₄) => (x j + w j t) - (x i + w i t))
        (fun _ => 0) (hittingBtwn (fun t (w : W₄) => (x j + w j t) - (x i + w i t)) {0} 0 T) w := by
    unfold intervalPotentialOccupation
    simp only [hhit, heval]
  have hmp : MeasurePreserving c μ W.toMeasure := ⟨hc, rfl⟩
  have hl1 := hLp1.comp_measurePreserving hmp
  have hl2 := hLp2.comp_measurePreserving hmp
  have hn1' := (eLpNorm_comp_measurePreserving hLp1.aestronglyMeasurable hmp).trans_le hn1
  have hn2' := (eLpNorm_comp_measurePreserving hLp2.aestronglyMeasurable hmp).trans_le hn2
  have heq1 := heq 1
  simp only [pow_one] at heq1
  dsimp only [Y] at heq heq1
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w
    constructor
    · simp only [pow_one]
      rw [← heq1 w]
      exact (hfinite (c w)).1
    · rw [← heq 2 w]
      exact (hfinite (c w)).2
  · simpa only [Function.comp_def, heq1, pow_one] using hl1
  · simpa only [Function.comp_def, heq] using hl2
  · simpa only [Function.comp_def, heq1, pow_one] using hn1'
  · simpa only [Function.comp_def, heq] using hn2'

/-- Hölder transfers a reference L²ᵖ estimate through an L² density. This
is the change of measure used for both occupations in [BI-4.8]. -/
theorem density_norm_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ f : Ω → ℝ} (p : ℝ) (hp : 0 < p) (hρ : MemLp ρ 2 μ) (hρn : ∀ w, 0 ≤ ρ w)
    (hf : MemLp f (ENNReal.ofReal (2 * p)) μ) :
    let Q := μ.withDensity (fun w => ENNReal.ofReal (ρ w)); MemLp f (ENNReal.ofReal p) Q ∧ eLpNorm f (ENNReal.ofReal p) Q ≤
        eLpNorm ρ 2 μ ^ (1 / p) * eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
  let Q := μ.withDensity (fun w => ENNReal.ofReal (ρ w))
  have hfm : AEStronglyMeasurable f Q := hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous μ _)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h2p0 : ENNReal.ofReal (2 * p) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hnormρ (w) : ENNReal.ofReal (ρ w) = ‖ρ w‖ₑ := (Real.enorm_eq_ofReal (hρn w)).symm
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal (hf.aestronglyMeasurable.enorm.pow_const p)
  have hn : eLpNorm f (ENNReal.ofReal p) Q ≤ eLpNorm ρ 2 μ ^ (1 / p) * eLpNorm f (ENNReal.ofReal (2 * p)) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hp.le]
    rw [lintegral_withDensity_eq_lintegral_mul₀' hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal (hfm.enorm.pow_const p)]
    calc
      _ ≤ ((∫⁻ w, ENNReal.ofReal (ρ w) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ w, (‖f w‖ₑ ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hCS (by positivity)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hρ.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_enorm_toReal h2p0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable]
        simp only [hnormρ, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * p), ← ENNReal.rpow_mul]
        have he : (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) := by ring
        rw [mul_comm p 2, he]
  exact ⟨hn.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hρ.eLpNorm_ne_top) hf.eLpNorm_lt_top), hn⟩

/-- A capped hit depends only on the path up to the cap; the reindexing
of the first-meeting stop used in [BI-4.8]. -/
theorem hittingBtwn_congr_on {Ω E : Type*} {X Y : ℝ≥0 → Ω → E} (S : Set E) (T : ℝ≥0) (w : Ω) (h : ∀ t ∈ Icc 0 T, X t w = Y t w) :
    hittingBtwn X S 0 T w = hittingBtwn Y S 0 T w := by
  have he : Icc 0 T ∩ {t | X t w ∈ S} = Icc 0 T ∩ {t | Y t w ∈ S} := by
    ext t
    exact and_congr_right fun ht => by
      change X t w ∈ S ↔ Y t w ∈ S
      rw [h t ht]
  have hex : (∃ t ∈ Icc 0 T, X t w ∈ S) ↔ ∃ t ∈ Icc 0 T, Y t w ∈ S := exists_congr fun t => and_congr_right fun ht => by rw [h t ht]
  unfold hittingBtwn
  rw [he]
  by_cases hx : ∃ t ∈ Icc 0 T, X t w ∈ S
  · rw [ite_eq_left hx, ite_eq_left (hex.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right ((not_congr hex).mp hx)]

/-- The covariance family has the mass, support and height constants
required by P9, chosen before the scale; [BI-4.7]. -/
theorem covariance_occupation_parameters (φ : RealMollifier) : ∃ A K : ℝ≥0, ∀ ε : {a : ℝ // 0 < a},
      let V : ℝ → ℝ≥0 := fun z => (⟨φ.covariance ε z, (φ.covariance_properties_provider ε).2.2.1 z⟩ : ℝ≥0); Measurable V ∧ (∫⁻ z : ℝ, (V z : ℝ≥0∞)) ≤ 1 ∧
      (∀ z, (A : ℝ) * ε.1 < |z| → V z = 0) ∧ (∀ z, V z ≤ K / ε.1.toNNReal) := by
  let δ : {a : ℝ // 0 < a} := ⟨1, zero_lt_one⟩
  let A : ℝ≥0 := ⟨2 * φ.radius, mul_nonneg (by norm_num) φ.radius_pos.le⟩
  let K : ℝ≥0 := ⟨φ.covariance δ 0, (φ.covariance_properties_provider δ).2.2.1 0⟩
  refine ⟨A, K, ?_⟩
  intro ε
  let V : ℝ → ℝ≥0 := fun z => (⟨φ.covariance ε z, (φ.covariance_properties_provider ε).2.2.1 z⟩ : ℝ≥0)
  have hm : Measurable V := (φ.covariance_properties_provider ε).1.continuous.measurable.subtype_mk
  have hmass := ofReal_integral_eq_lintegral_ofReal (φ.covariance_properties_provider ε).2.2.2.2.1
    (Filter.Eventually.of_forall (φ.covariance_properties_provider ε).2.2.1)
  rw [(φ.covariance_properties_provider ε).2.2.2.2.2.1, ENNReal.ofReal_one] at hmass
  have hcoe (z) : ENNReal.ofReal (φ.covariance ε z) = (V z : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := V z)
  refine ⟨hm, by simpa only [hcoe] using hmass.symm.le, ?_, ?_⟩
  · intro z hz
    apply Subtype.ext
    change φ.covariance ε z = 0
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hh := (φ.covariance_properties_provider ε).2.2.2.1 ht
    exact (not_le_of_gt hz) (abs_le.mpr hh)
  · intro z
    have hε := (φ.covariance_scaling_provider ε).2.2.1 0
    have hδ : φ.covariance δ 0 = (φ.toFun ⋆ φ.toFun) 0 := by
      simpa only [δ, zero_div, inv_one, one_mul] using (φ.covariance_scaling_provider δ).2.2.1 0
    have hzero : φ.covariance ε 0 = (ε.1)⁻¹ * φ.covariance δ 0 := by
      rw [hε, zero_div, hδ]
    change φ.covariance ε z ≤ (φ.covariance δ 0) / ↑ε.1.toNNReal
    rw [Real.coe_toNNReal _ ε.2.le]
    exact ((φ.covariance_estimates_provider ε).1 z).1.trans_eq (hzero.trans (mul_comm _ _ |>.trans (div_eq_mul_inv _ _).symm))

/-- The Feynman–Kac weight depends only on its potential and terminal
reward, so different smooth-data witnesses give the same weight; [BI-4.8]. -/
theorem weight_congr {ι : Type*} [Fintype ι] {D E : SmoothFeynmanKacData ι} (hV : ∀ y, D.potential y = E.potential y)
    (hG : ∀ y, D.terminalLog y = E.terminalLog y) (q : ℝ≥0) (x : EuclideanSpace ℝ ι) : feynmanKacWeight D q x = feynmanKacWeight E q x := by
  funext w
  exact PathLaws.feynmanKacWeight_congr hV hG q x w

/-- Positive partition values are unchanged by the choice of smooth-data
witness for the same coefficients; [BI-4.8]. -/
theorem partition_congr {ι : Type*} [Fintype ι] {D E : SmoothFeynmanKacData ι} (hV : ∀ y, D.potential y = E.potential y)
    (hG : ∀ y, D.terminalLog y = E.terminalLog y) (μ : Measure (ι → C(ℝ≥0, ℝ))) (q : ℝ≥0) : feynmanKac μ D q = feynmanKac μ E q := by
  funext x
  exact PathLaws.feynmanKac_congr hV hG μ q x

/-- Cauchy–Schwarz controls each surviving drift product by the square
moments of its two factors; [BI-4.8]. -/
theorem abs_integral_mul_le_of_sq_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {a b : ℝ} (ha : (∫ w, f w ^ 2 ∂μ) ≤ a) (hb : (∫ w, g w ^ 2 ∂μ) ≤ b) : Integrable (fun w => f w * g w) μ ∧
      |∫ w, f w * g w ∂μ| ≤ Real.sqrt a * Real.sqrt b := by
  have hc : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hi := hf.integrable_mul hg
  have hC := integral_mul_le_Lp_mul_Lq_of_nonneg hc (Filter.Eventually.of_forall fun w => abs_nonneg (f w))
    (Filter.Eventually.of_forall fun w => abs_nonneg (g w))
    (by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hf.norm)
    (by simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hg.norm)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hC
  refine ⟨hi, abs_integral_le_integral_abs.trans ?_⟩
  simp only [abs_mul]
  exact hC.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A real L² norm bound is the corresponding square-moment bound; the
norm-to-moment conversion in [BI-4.8]. -/
theorem square_integral_le_of_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) {a : ℝ} (ha : 0 ≤ a)
    (hb : eLpNorm f 2 μ ≤ ENNReal.ofReal a) : (∫ w, f w ^ 2 ∂μ) ≤ a ^ 2 := by
  have he := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, inv_eq_one_div, ← Real.sqrt_eq_rpow] at he
  rw [he] at hb
  have hs : Real.sqrt (∫ w, f w ^ 2 ∂μ) ≤ a := (ENNReal.ofReal_le_ofReal_iff ha).mp hb
  have hn : 0 ≤ ∫ w, f w ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  exact (Real.sq_sqrt hn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2)

/-- Two applications of Hölder give the drift norm from its pointwise
maximum-times-occupation bound; [BI-4.8]. -/
theorem dominated_drift_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ρ E O A : Ω → ℝ} (hρ : MemLp ρ 2 μ)
    (hρn : ∀ w, 0 ≤ ρ w) (hE : MemLp E 8 μ) (hO : MemLp O 8 μ) (hA : AEStronglyMeasurable A (μ.withDensity fun w => ENNReal.ofReal (ρ w)))
    {a : ℝ} (hdom : ∀ᵐ w ∂μ.withDensity (fun w => ENNReal.ofReal (ρ w)), ‖A w‖ ≤ a * ‖E w * O w‖) : eLpNorm A 2 (μ.withDensity fun w => ENNReal.ofReal (ρ w)) ≤
      ENNReal.ofReal a * eLpNorm ρ 2 μ ^ (1 / 2 : ℝ) * eLpNorm E 8 μ * eLpNorm O 8 μ := by
  have : ENNReal.HolderTriple 8 8 4 := ENNReal.HolderTriple.of_toReal (by
    constructor <;> norm_num)
  have hEO : MemLp (fun w => E w * O w) 4 μ := hE.mul hO
  have ht := density_norm_transfer 2 (by norm_num) hρ hρn (by norm_num only [show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat]; exact hEO)
  have hp : eLpNorm (fun w => E w * O w) 4 μ ≤ eLpNorm E 8 μ * eLpNorm O 8 μ := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 8) (q := 8) (r := 4) hE.aestronglyMeasurable hO.aestronglyMeasurable
    have heq : E • O = fun w => E w * O w := by funext w; rfl
    rw [heq] at h
    exact h
  norm_num only [show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat] at ht
  calc
    _ ≤ ENNReal.ofReal a * eLpNorm (fun w => E w * O w) 2 (μ.withDensity fun w => ENNReal.ofReal (ρ w)) := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA hdom 2
    _ ≤ ENNReal.ofReal a * (eLpNorm ρ 2 μ ^ (1 / 2 : ℝ) * (eLpNorm E 8 μ * eLpNorm O 8 μ)) := mul_le_mul' le_rfl (ht.2.trans (mul_le_mul' le_rfl hp))
    _ = _ := by ring

end KPZInvariance.ErrorAux

open KPZInvariance.ErrorAux

namespace KPZInvariance



/-- The occupation adapter is finite and agrees with the ordinary
integrable time integral on the exact stopped interval. Orders one and two
recover O_j and O'_j of [BI-4.8] without an off-domain real definition. -/
theorem preMeetingOccupation_real_formula_provider (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) {T : ℝ≥0} (n : ℕ) (p : P₂(T)) :
    Integrable (fun v : Iic T => (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n) ((occupationTimeMeasure T).restrict
        (Ioc (supportEntryStop φ ε p) (firstMeetingStop p))) ∧ preMeetingOccupation φ ε n p ≠ ∞ ∧ (preMeetingOccupation φ ε n p).toReal =
      ∫ v : Iic T in Ioc (supportEntryStop φ ε p) (firstMeetingStop p), (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n ∂occupationTimeMeasure T := by
  -- The literal time integrand is continuous on the compact horizon.
  have hc : Continuous (fun v : Iic T => (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n) := ((φ.covariance_properties_provider ε).1.continuous.comp
      (pathDifference p.1 p.2).continuous).pow n
  have hi : Integrable (fun v : Iic T => (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n) ((occupationTimeMeasure T).restrict
        (Ioc (supportEntryStop φ ε p) (firstMeetingStop p))) :=
    (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).restrict (s := Ioc (supportEntryStop φ ε p) (firstMeetingStop p))
  -- Push the stopped time measure onto the real interval in P9's definition.
  let a := supportEntryStop φ ε p
  let b := firstMeetingStop p
  let V : ℝ → ℝ≥0 := fun z => (⟨φ.covariance ε z, (φ.covariance_properties_provider ε).2.2.1 z⟩ : ℝ≥0) ^ n
  let F : ℝ → ℝ≥0∞ := fun z => (V (pathDifference p.1 p.2 ⟨min z.toNNReal T, min_le_right _ _⟩) : ℝ≥0∞)
  have hF : Measurable F := by
    have hclamp : Continuous (fun z : ℝ => (⟨min z.toNNReal T, min_le_right _ _⟩ : Iic T)) := by fun_prop
    have hF_eq : F = fun z => ENNReal.ofReal ((φ.covariance ε (pathDifference p.1 p.2 ⟨min z.toNNReal T, min_le_right _ _⟩)) ^ n) := by
      funext z
      exact (ENNReal.ofReal_coe_nnreal (p := V (pathDifference p.1 p.2 ⟨min z.toNNReal T, min_le_right _ _⟩))).symm
    rw [hF_eq]
    exact ENNReal.measurable_ofReal.comp (((φ.covariance_properties_provider ε).1.continuous.comp
        ((pathDifference p.1 p.2).continuous.comp hclamp)).pow n).measurable
  have he : preMeetingOccupation φ ε n p = ∫⁻ v : Iic T in Ioc a b, ENNReal.ofReal ((φ.covariance ε (pathDifference p.1 p.2 v)) ^ n)
          ∂occupationTimeMeasure T := by
    change (∫⁻ z in Ioc (a.1 : ℝ) (b.1 : ℝ), F z) = _
    rw [← (stopped_time_map a b).lintegral_comp hF]
    apply lintegral_congr
    intro v
    dsimp only [F, V]
    rw [Real.toNNReal_coe]
    have hv : (⟨min v.1 T, min_le_right _ _⟩ : Iic T) = v := Subtype.ext (min_eq_left v.2)
    rw [hv]
    exact (ENNReal.ofReal_coe_nnreal (p := (⟨φ.covariance ε (pathDifference p.1 p.2 v), (φ.covariance_properties_provider ε).2.2.1 _⟩ : ℝ≥0) ^ n)).symm
  have hn (v : Iic T) : 0 ≤ (φ.covariance ε (pathDifference p.1 p.2 v)) ^ n := pow_nonneg ((φ.covariance_properties_provider ε).2.2.1 _) n
  have hr := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)
  refine ⟨hi, ?_, ?_⟩
  · rw [he, ← hr]
    exact ENNReal.ofReal_ne_top
  · rw [he, ← hr, ENNReal.toReal_ofReal (integral_nonneg hn)]

/-- The reference Lᵖ bound for exp(bS), with S the existing maximum of
|X|₁. The constant precedes the Wiener law and starts; [BI-4.8]. -/
theorem fourPath_reference_maximum_moment_provider (T : ℝ≥0) (hT : 0 < T) (b p : ℝ) (hb : 0 < b) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : StandardWienerLaw) (x : E₄),
      let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure); MemLp (fun w => Real.exp (b * pathL1Max T (fun i => x i) w)) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun w => Real.exp (b * pathL1Max T (fun i => x i) w)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.exp (b * ∑ i, |x i|)) := by
  have _hT := hT
  let B := 4 * Real.exp ((4 * (p * b)) ^ 2 * (T : ℝ) / 2)
  refine ⟨B ^ p⁻¹, Real.rpow_pos_of_pos (by dsimp only [B]; positivity) _, ?_⟩
  intro ν x
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let f := fun w => Real.exp (b * pathL1Max T (fun i => x i) w)
  -- P6 gives the exponential moment at the parameter p b.
  have hm := brownian_exp_l1_max_moment_provider μ (fun i w => w i) (coordinate_brownian ν) T (p * b) (fun i => x i)
  have hf := brownian_exp_l1_max_moment_provider μ (fun i w => w i) (coordinate_brownian ν) T b (fun i => x i)
  have he (w : W₄) : f w ^ p = Real.exp (p * b * pathL1Max T (fun i => x i) w) := by
    dsimp only [f]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hi : Integrable (fun w => f w ^ p) μ := by
    simp_rw [he]
    exact hm.1
  have hbound : (∫ w, f w ^ p ∂μ) ≤ B * Real.exp (p * b * ∑ i, |x i|) := by
    simp_rw [he]
    simpa only [Fintype.card_fin, Nat.cast_ofNat, abs_of_pos (mul_pos hp hb), B] using hm.2
  -- Taking the p-th root leaves precisely exp(b |x|₁).
  obtain ⟨hlp, hn⟩ := norm_bound_of_moment p hp hf.1.aestronglyMeasurable (fun w => (Real.exp_pos _).le) hi _ hbound
  refine ⟨hlp, hn.trans_eq ?_⟩
  congr 1
  rw [Real.mul_rpow (by dsimp only [B]; positivity) (Real.exp_nonneg _), ← Real.exp_mul]
  congr 2
  field_simp

/-- The reference Lᵖ bound for the actual Gibbs density dQ/dP, uniformly
in scale and starts. Positivity, finiteness and integrability are conclusions;
no bound on the density is assumed. [BI-4.8]. -/
theorem fourPath_gibbs_density_moment_provider (T : ℝ≥0) (hT : 0 < T) (φ : RealMollifier) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 → ∃ D : SmoothFeynmanKacData (Fin 4), (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧ ∀ (ν : StandardWienerLaw) (x : E₄),
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure);
          let H := feynmanKac μ D T x; Integrable (feynmanKacWeight D T x) μ ∧ ∃ hH : 0 < H ∧ H ≠ ∞,
            let ρ := fourPathGibbsDensity μ D T ⟨x, hH⟩;
            let Q := feynmanKacTilt μ D T ⟨x, hH⟩; 1 ≤ H.toReal ∧ IsProbabilityMeasure Q ∧ Integrable ρ μ ∧ (∫ w, ρ w ∂μ) = 1 ∧ MemLp ρ (ENNReal.ofReal p) μ ∧
            eLpNorm ρ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.exp (2 * ∑ i, |x i|)) := by
  have _hT := hT
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨B, hB, hm⟩ := weight_moment_bound T φ p hp0
  refine ⟨B ^ p⁻¹, Real.rpow_pos_of_pos hB _, ?_⟩
  intro ε hε
  obtain ⟨data, hV, hG, _, _⟩ := exists_fourPath_smooth_data φ ε hε
  refine ⟨data, hV, hG, ?_⟩
  intro ν x
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let ℱ := brownianVectorNaturalFiltration (ι := Fin 4)
  have hBrown := isBrownianVectorOn_pi_provider (fun _ : Fin 4 => ν.1) (fun _ => ν.2) T
  have hweight := feynmanKac_integrable_pos_provider μ ℱ T data hBrown T le_rfl x
  -- Nonnegative potential and terminal reward give H ≥ 1.
  have hlower := (one_le_feynmanKac_provider μ ℱ T data hBrown (fun y => by rw [hV]; exact fourPathPotential_nonneg_provider φ ε hε y)
    (fun y => by rw [hG]; exact (fourPathTerminalLog_growth_provider φ ε hε y).1)
    T le_rfl x).2
  -- The literal normalized density is integrable, mean one, and defines a probability.
  obtain ⟨hH, hiρ, hposρ, hone, hQ, _, _⟩ := feynmanKacTilt_probability_and_equivalence μ ℱ T data hBrown x
  refine ⟨hweight.1, hH, hlower, hQ, hiρ, hone, ?_⟩
  let ρ := fourPathGibbsDensity μ data T ⟨x, hH⟩
  have hρpos (w) : 0 ≤ ρ w := (hposρ w).le
  have hρle (w) : ρ w ≤ feynmanKacWeight data T x w := div_le_self (Real.exp_nonneg _) hlower
  -- Dropping the denominator bounds the p-th density moment by the weight moment.
  obtain ⟨hiw, hbound⟩ := hm ε hε data hV hG ν x
  have hir : Integrable (fun w => ρ w ^ p) μ := hiw.mono' (hiρ.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρpos w) p)]
        exact Real.rpow_le_rpow (hρpos w) (hρle w) hp0.le)
  have hbr : (∫ w, ρ w ^ p ∂μ) ≤ B * Real.exp (2 * p * ∑ i, |x i|) := (integral_mono hir hiw (fun w =>
      Real.rpow_le_rpow (hρpos w) (hρle w) hp0.le)).trans hbound
  obtain ⟨hLp, hn⟩ := norm_bound_of_moment p hp0 hiρ.aestronglyMeasurable hρpos hir _ hbr
  refine ⟨hLp, hn.trans_eq ?_⟩
  congr 1
  rw [Real.mul_rpow hB.le (Real.exp_nonneg _), ← Real.exp_mul]
  congr 2
  field_simp

/-- The stopped occupation is measurable in the continuous pair; the
random occupation variables in [BI-4.8]. -/
theorem preMeetingOccupation_measurable (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (n : ℕ) : Measurable (preMeetingOccupation φ ε (T := T) n) := by
  let E := P₂(T)
  let X := fun z : ℝ × E => pathDifference z.2.1 z.2.2 ⟨min z.1.toNNReal T, min_le_right _ _⟩
  have hX : Measurable X := by
    have hd := pathDifference_continuous_provider T
    have hc : Continuous (fun z : ℝ × E => (⟨min z.1.toNNReal T, min_le_right _ _⟩ : Iic T)) := by fun_prop
    exact (continuous_eval.comp ((hd.comp continuous_snd).prodMk hc)).measurable
  have hσ : Measurable (fun p : E => ((supportEntryStop φ ε p).1 : ℝ)) := (measurable_pairHit T _ isClosed_closure).coe_nnreal_real
  have hτ : Measurable (fun p : E => ((firstMeetingStop p).1 : ℝ)) := (measurable_pairHit T {0} isClosed_singleton).coe_nnreal_real
  let s : Set (ℝ × E) := {z | ((supportEntryStop φ ε z.2).1 : ℝ) < z.1 ∧ z.1 ≤ ((firstMeetingStop z.2).1 : ℝ)}
  have hs : MeasurableSet s := (measurableSet_lt (hσ.comp measurable_snd) measurable_fst).inter (measurableSet_le measurable_fst (hτ.comp measurable_snd))
  have hm := (ENNReal.measurable_ofReal.comp (((φ.covariance_properties_provider ε).1.continuous.measurable.comp hX).pow_const n)).indicator hs
  have he (p : E) : preMeetingOccupation φ ε n p = ∫⁻ t : ℝ, s.indicator (fun z => ENNReal.ofReal ((φ.covariance ε (X z)) ^ n)) (t, p) := by
    unfold preMeetingOccupation intervalPotentialOccupation
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases ht : (t, p) ∈ s
    · have ht' : t ∈ Ioc ((supportEntryStop φ ε p).1 : ℝ) ((firstMeetingStop p).1 : ℝ) := ht
      rw [indicator_of_mem ht', indicator_of_mem ht]
      exact (ENNReal.ofReal_coe_nnreal (p := (⟨φ.covariance ε (X (t, p)), (φ.covariance_properties_provider ε).2.2.1 _⟩ : ℝ≥0) ^ n)).symm
    · have ht' : t ∉ Ioc ((supportEntryStop φ ε p).1 : ℝ) ((firstMeetingStop p).1 : ℝ) := ht
      rw [indicator_of_notMem ht', indicator_of_notMem ht]
  rw [funext he]
  exact Measurable.lintegral_prod_left (f := fun t p => s.indicator (fun z => ENNReal.ofReal ((φ.covariance ε (X z)) ^ n)) (t, p)) hm

/-- Removing the initial support-entry segment only enlarges a nonnegative
occupation before the same first meeting; [BI-4.7]. -/
theorem preMeetingOccupation_le_reference (φ : RealMollifier) (ε : {a : ℝ // 0 < a}) (T : ℝ≥0) (x : E₄) (i j : Fin 4) (n : ℕ) (w : W₄) :
    let pair := (fourReferencePaths T x w i, fourReferencePaths T x w j);
    let X := fun t (w : W₄) => (x j + w j t) - (x i + w i t); preMeetingOccupation φ ε n pair ≤ intervalPotentialOccupation (fun z => (⟨φ.covariance ε z,
        (φ.covariance_properties_provider ε).2.2.1 z⟩ : ℝ≥0) ^ n) X (fun _ => 0) (hittingBtwn X {0} 0 T) w := by
  let pair := (fourReferencePaths T x w i, fourReferencePaths T x w j)
  let X := fun t (w : W₄) => (x j + w j t) - (x i + w i t)
  have ht : (firstMeetingStop pair).1 = hittingBtwn X {0} 0 T w := by
    change hittingBtwn (fun t (w : W₄) => (x j + w j (min t T)) - (x i + w i (min t T))) {0} 0 T w = _
    apply hittingBtwn_congr_on
    intro t h
    rw [min_eq_left h.2]
  let V : ℝ → ℝ≥0 := fun z => (⟨φ.covariance ε z, (φ.covariance_properties_provider ε).2.2.1 z⟩ : ℝ≥0) ^ n
  change (∫⁻ z : ℝ in Ioc ((supportEntryStop φ ε pair).1 : ℝ) ((firstMeetingStop pair).1 : ℝ),
      (V (pathDifference pair.1 pair.2 ⟨min z.toNNReal T, min_le_right _ _⟩) : ℝ≥0∞)) ≤ _
  calc
    _ = ∫⁻ z : ℝ in Ioc ((supportEntryStop φ ε pair).1 : ℝ) ((firstMeetingStop pair).1 : ℝ), (V (X z.toNNReal w) : ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      have hzT : z.toNNReal ≤ T := by
        have h := Real.toNNReal_le_toNNReal (hz.2.trans (show ((firstMeetingStop pair).1 : ℝ) ≤ (T : ℝ) from (firstMeetingStop pair).2))
        simpa only [Real.toNNReal_coe] using h
      change (V ((x j + w j (min z.toNNReal T)) - (x i + w i (min z.toNNReal T))) : ℝ≥0∞) = _
      rw [min_eq_left hzT]
    _ ≤ ∫⁻ z : ℝ in Ioc (0 : ℝ) ((firstMeetingStop pair).1 : ℝ), (V (X z.toNNReal w) : ℝ≥0∞) :=
      lintegral_mono_set (Ioc_subset_Ioc_left (supportEntryStop φ ε pair).1.2)
    _ = _ := by rw [ht]; rfl

end KPZInvariance
