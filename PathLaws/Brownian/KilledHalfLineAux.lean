module

public import PathLaws.Markov.Provider.StrongMarkov
public import PathLaws.Markov.ClosedSetHit
public import GaussianAnalysis.HeatKernel.Derivatives
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Stopped reflection for the killed half-line law

These general helpers implement the reflection argument in [BI-4.7].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

attribute [local instance] Measure.Subtype.measureSpace

/-- Positive-time Lebesgue measure is sigma finite, for Tonelli in [BI-4.7]. -/
instance sigmaFinite_volume_positiveTime : SigmaFinite (volume : Measure (Ioi (0 : ℝ))) := by
  apply SigmaFinite.of_map (volume : Measure (Ioi (0 : ℝ))) measurable_subtype_coe.aemeasurable
  change SigmaFinite ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ) |>.map Subtype.val)
  rw [map_comap_subtype_coe measurableSet_Ioi]
  infer_instance

/-- The future at a finite stopping time is sign symmetric on every event
in the stopped past, also when evaluated at a random remaining time.
This is the Borel endpoint reflection step in [BI-4.7]. -/
theorem measure_stopped_future_mem_eq_neg_mem
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0)
    (hτ : IsStoppingTime brownianNaturalFiltration
      (fun w => (τ w : WithTop ℝ≥0)))
    (E : Set C(ℝ≥0, ℝ)) (hE : MeasurableSet[hτ.measurableSpace] E)
    (T : ℝ≥0) (c : ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    W.toMeasure (E ∩ {w | c * brownianIncrementPath (τ w) w (T - τ w) ∈ A}) =
      W.toMeasure (E ∩ {w | -(c * brownianIncrementPath (τ w) w (T - τ w)) ∈ A}) := by
  classical
  let D := fun w => brownianIncrementPath (τ w) w
  let X := fun w => (τ w, E.indicator (1 : C(ℝ≥0, ℝ) → ℝ) w)
  -- Keep the time and hit indicator in the stopped past.
  have hτmeas : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hXstop : Measurable[hτ.measurableSpace] X := by
    let : MeasurableSpace C(ℝ≥0, ℝ) := hτ.measurableSpace
    exact hτmeas.prodMk (measurable_one.indicator hE)
  have hX : Measurable X := hXstop.mono hτ.measurableSpace_le le_rfl
  obtain ⟨hD, hIndep⟩ := brownian_strong_markov_provider W hW τ hτ
  -- Strong Markov identifies the joint law as a product.
  have hXD : IndepFun X D W.toMeasure :=
    (IndepFun_iff_Indep X D W.toMeasure).2
      (indep_of_indep_of_le_left hIndep hXstop.comap_le)
  have hjoint : W.toMeasure.map (fun w => (X w, D w)) =
      (W.toMeasure.map X).prod W.toMeasure := by
    rw [hXD.map_prod_eq_prod_map_map hX.aemeasurable hD.aemeasurable, hD.map_eq]
  let Splus : Set ((ℝ≥0 × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | q.1.2 = 1 ∧ c * q.2 (T - q.1.1) ∈ A}
  let Sminus : Set ((ℝ≥0 × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | q.1.2 = 1 ∧ -(c * q.2 (T - q.1.1)) ∈ A}
  have heval : Continuous (fun q : (ℝ≥0 × ℝ) × C(ℝ≥0, ℝ) =>
      c * q.2 (T - q.1.1)) :=
    continuous_const.mul (continuous_eval.comp
      (continuous_snd.prodMk (continuous_const.sub continuous_fst.fst)))
  have hp : MeasurableSet Splus :=
    (measurable_fst.snd (measurableSet_singleton (1 : ℝ))).inter (hA.preimage heval.measurable)
  have hm : MeasurableSet Sminus :=
    (measurable_fst.snd (measurableSet_singleton (1 : ℝ))).inter
      (hA.preimage heval.neg.measurable)
  -- At fixed remaining time, the centered Gaussian equals its negative in law.
  have hprod : ((W.toMeasure.map X).prod W.toMeasure) Splus =
      ((W.toMeasure.map X).prod W.toMeasure) Sminus := by
    rw [Measure.prod_apply hp, Measure.prod_apply hm]
    apply lintegral_congr
    intro q
    change W.toMeasure {w | q.2 = 1 ∧ c * w (T - q.1) ∈ A} =
      W.toMeasure {w | q.2 = 1 ∧ -(c * w (T - q.1)) ∈ A}
    by_cases hq : q.2 = 1
    · simp only [hq, true_and]
      have hlaw := gaussianReal_const_mul (hW.hasLaw_eval (T - q.1)) c
      have hneg := gaussianReal_neg hlaw
      exact (hlaw.measure_eq (p := fun x => x ∈ A) hA).trans (by
        simpa only [mul_zero, neg_zero, Pi.neg_apply] using
          (hneg.measure_eq (p := fun x => x ∈ A) hA).symm)
    · simp only [hq, false_and, ofPred_false, measure_empty]
  -- Pull the Borel events back from the product law.
  have hpullplus : (fun w => (X w, D w)) ⁻¹' Splus =
      E ∩ {w | c * brownianIncrementPath (τ w) w (T - τ w) ∈ A} := by
    ext w
    simp only [mem_preimage, Splus, X, D, mem_ofPred_eq, mem_inter_iff,
      indicator_eq_one_iff_mem ℝ]
  have hpullminus : (fun w => (X w, D w)) ⁻¹' Sminus =
      E ∩ {w | -(c * brownianIncrementPath (τ w) w (T - τ w)) ∈ A} := by
    ext w
    simp only [mem_preimage, Sminus, X, D, mem_ofPred_eq, mem_inter_iff,
      indicator_eq_one_iff_mem ℝ]
  rw [← hpullplus, ← hpullminus,
    ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hD.aemeasurable) hp,
    ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hD.aemeasurable) hm,
    hjoint]
  exact hprod

/-- For continuous paths and a closed target, the uncapped first hit is
at most the observation time exactly when a hit has occurred by then.
This identifies the killing event in [BI-4.7]. -/
theorem hittingAfter_le_iff_hitBy
    {Ω E : Type*} [MetricSpace E] (X : ℝ≥0 → Ω → E)
    (S : Set E) (hS : IsClosed S) (T : ℝ≥0) (ω : Ω)
    (hX : Continuous (fun u => X u ω)) :
    hittingAfter X S 0 ω ≤ (T : WithTop ℝ≥0) ↔ ω ∈ hitBy X S T := by
  constructor
  · intro h
    -- Use a strictly larger cap so that attainment applies below that cap.
    have hcap : hittingBtwn X S 0 (T + 1) ω ≤ T := by
      apply WithTop.coe_le_coe.mp
      rw [hittingBtwn_coe_eq_min_hittingAfter_provider]
      exact (min_le_right _ _).trans h
    exact (hittingBtwn_le_iff_of_isClosed_provider X S (T + 1) T ω hS hX
      (lt_add_one T)).mp hcap
  · rintro ⟨u, hu, hm⟩
    exact (hittingAfter_le_of_mem (u := X) (n := 0) zero_le hm).trans
      (WithTop.coe_le_coe.mpr hu)

/-- Reflection at the first zero of a shifted and scaled Brownian path
identifies the hit endpoint law with its negative on positive Borel sets.
This is the pathwise reflection mechanism in [BI-4.7]. -/
theorem measure_hit_zero_endpoint_eq_neg_endpoint
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : ℝ≥0) (a c : ℝ) (ha : 0 ≤ a)
    (A : Set ℝ) (hA : MeasurableSet A) (hApos : A ⊆ Ioi 0) :
    W.toMeasure {w | hittingAfter (fun u w => a + c * w u) ({0} : Set ℝ) 0 w ≤
        (T : WithTop ℝ≥0) ∧ a + c * w T ∈ A} =
      W.toMeasure {w | -(a + c * w T) ∈ A} := by
  let X := fun u (w : C(ℝ≥0, ℝ)) => a + c * w u
  let E := hitBy X ({0} : Set ℝ) T
  let τ := hittingBtwn X ({0} : Set ℝ) 0 T
  have hX : HasContinuousPaths X := fun w =>
    continuous_const.add (continuous_const.mul w.continuous)
  have hAdapted : Adapted brownianNaturalFiltration X := by
    intro u
    have heval : Measurable[brownianNaturalFiltration u]
        (fun w : C(ℝ≥0, ℝ) => w u) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup₂_of_le u le_rfl le_rfl
    exact measurable_const.add (measurable_const.mul heval)
  have hτ := isStoppingTime_hittingBtwn_of_continuous_provider
    brownianNaturalFiltration X {0} T isClosed_singleton hX hAdapted
  have hE := measurableSet_hit_hittingBtwn_of_continuous_provider
    brownianNaturalFiltration X {0} T isClosed_singleton hX hAdapted
  -- On the hit event the shifted process is zero at the capped stop.
  have hrem (w : C(ℝ≥0, ℝ)) (hw : w ∈ E) :
      c * brownianIncrementPath (τ w) w (T - τ w) = X T w := by
    have hzero : X (τ w) w = 0 :=
      hittingBtwn_mem_of_isClosed_provider X {0} T w isClosed_singleton (hX w) hw
    change c * (w (τ w + (T - τ w)) - w (τ w)) = a + c * w T
    rw [add_tsub_cancel_of_le (hittingBtwn_le w)]
    change a + c * w (τ w) = 0 at hzero
    linarith only [hzero]
  have hsym := measure_stopped_future_mem_eq_neg_mem W hW τ hτ E hE T c A hA
  -- Identify both stopped future events with endpoints on the hit event.
  have hplus : E ∩ {w | c * brownianIncrementPath (τ w) w (T - τ w) ∈ A} =
      {w | hittingAfter X ({0} : Set ℝ) 0 w ≤ (T : WithTop ℝ≥0) ∧ X T w ∈ A} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq]
    rw [hittingAfter_le_iff_hitBy X {0} isClosed_singleton T w (hX w)]
    exact and_congr_right (fun hw => by rw [hrem w hw])
  have hminus : E ∩ {w | -(c * brownianIncrementPath (τ w) w (T - τ w)) ∈ A} =ᵐ[W.toMeasure]
      {w | -(X T w) ∈ A} := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with w hwzero
    apply propext
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, hm⟩
      rwa [hrem w hw] at hm
    · intro hm
      -- A negative endpoint from a nonnegative start must pass through zero.
      have hend : X T w ≤ 0 := (neg_pos.mp (hApos hm)).le
      have hstart : 0 ≤ X 0 w := by
        change 0 ≤ a + c * w 0
        rwa [hwzero, mul_zero, add_zero]
      obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc' (show 0 ≤ T from zero_le)
        (hX w).continuousOn ⟨hend, hstart⟩
      have hw : w ∈ E := ⟨u, hu.2, hzero⟩
      exact ⟨hw, by rwa [hrem w hw]⟩
  rw [hplus, measure_congr hminus] at hsym
  exact hsym

/-- The reciprocal-square-root substitution evaluates the absolute Gaussian
spatial derivative integrated over positive times in [BI-4.6]. -/
theorem integral_inverse_time_gaussian (d : ℝ) (hd : d ≠ 0) :
    IntegrableOn (fun v : ℝ => |d| / (2 * v) *
      (Real.sqrt (4 * Real.pi * v))⁻¹ * Real.exp (-d ^ 2 / (4 * v))) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, |d| / (2 * v) *
        (Real.sqrt (4 * Real.pi * v))⁻¹ * Real.exp (-d ^ 2 / (4 * v))) = 1 / 2 := by
  let g : ℝ → ℝ := fun u => Real.exp (-(d ^ 2 / 4) * u ^ 2)
  have hb : 0 < d ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hd) (by norm_num)
  have hg : IntegrableOn g (Ioi 0) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hp : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have hsubst := (integrableOn_Ioi_comp_rpow_iff g hp).mpr hg
  have hsubstInt := integral_comp_rpow_Ioi g hp
  -- The Jacobian is one half times v to the power minus three halves.
  have hpoint (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      |d| / (2 * v) * (Real.sqrt (4 * Real.pi * v))⁻¹ *
        Real.exp (-d ^ 2 / (4 * v)) =
      (|d| / (2 * Real.sqrt Real.pi)) *
        ((|(-1 / 2 : ℝ)| * v ^ ((-1 / 2 : ℝ) - 1)) • g (v ^ (-1 / 2 : ℝ))) := by
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hs : Real.sqrt v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv)
    have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hpow : v ^ (-1 / 2 : ℝ) = (Real.sqrt v)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hv.le,
        ← Real.sqrt_eq_rpow]
    have hpow' : v ^ ((-1 / 2 : ℝ) - 1) = (Real.sqrt v)⁻¹ / v := by
      rw [Real.rpow_sub hv, hpow, Real.rpow_one]
    have hnorm : Real.sqrt (4 * Real.pi * v) = 2 * Real.sqrt Real.pi * Real.sqrt v := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hexponent : -(d ^ 2 / 4) * (Real.sqrt v)⁻¹ ^ 2 = -d ^ 2 / (4 * v) := by
      rw [inv_pow, Real.sq_sqrt hv.le]
      ring
    dsimp only [g]
    rw [hpow', hpow, hexponent, hnorm]
    norm_num only [abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div,
      smul_eq_mul]
    field_simp
  have hint := (hsubst.const_mul (|d| / (2 * Real.sqrt Real.pi))).congr
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _
      (fun v hv => (hpoint v hv).symm)))
  refine ⟨hint, ?_⟩
  -- The remaining integral is the ordinary Gaussian half-line integral.
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul, hsubstInt]
  change |d| / (2 * Real.sqrt Real.pi) * (∫ u in Ioi 0,
    Real.exp (-(d ^ 2 / 4) * u ^ 2)) = 1 / 2
  rw [integral_gaussian_Ioi]
  have hsqrt : Real.sqrt (Real.pi / (d ^ 2 / 4)) =
      2 * Real.sqrt Real.pi / |d| := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (sq_nonneg d),
      Real.sqrt_sq_eq_abs]
    norm_num
    ring
  rw [hsqrt]
  have hdabs : |d| ≠ 0 := abs_ne_zero.mpr hd
  have hpine : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp

/-- The spatial derivative of the variance-two heat density is
`-d / (2v)` times that density. Only positive times are admitted.
This elementary Gaussian formula is used in [BI-4.6] and [BI-4.7]. -/
theorem hasDerivAt_gaussianPDFReal_varianceTwo_provider
    (v : Ioi (0 : ℝ)) (d : ℝ) :
    HasDerivAt (gaussianPDFReal 0 (2 * v.1.toNNReal))
      (-d / (2 * v.1) * gaussianPDFReal 0 (2 * v.1.toNNReal) d) d := by
  -- Specialize the positive-variance Gaussian derivative at zero spatial shift.
  have hvar : 0 < 2 * v.1 := mul_pos (by norm_num) v.2
  have hvariance : NNReal.mk (2 * v.1) hvar.le = 2 * v.1.toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_mk, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ v.2.le]
  simpa only [sub_zero, hvariance] using
    (GaussianAnalysis.hasDerivAt_gaussianPDFReal_space hvar d 0)

/-- The absolute spatial derivative of `p₂ᵥ(d)` has time integral `1/2`
for nonzero `d`, and zero at `d = 0`. Integrability is asserted also at
zero. This is the exact derivative time integral used in [BI-4.6] and
in the Green-kernel computation of [BI-4.7]. -/
theorem integral_abs_deriv_gaussianPDFReal_varianceTwo_provider (d : ℝ) :
    IntegrableOn
        (fun v : ℝ => |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d|)
        (Ioi 0) volume ∧
      (∫ v : ℝ in Ioi 0,
        |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d|) =
        if d = 0 then 0 else (1 / 2 : ℝ) := by
  have hderiv (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d =
        -d / (2 * v) * gaussianPDFReal 0 (2 * v.toNNReal) d :=
    (hasDerivAt_gaussianPDFReal_varianceTwo_provider ⟨v, hv⟩ d).deriv
  by_cases hd : d = 0
  · -- At the spatial origin every positive-time derivative is zero.
    have heq : EqOn (fun v : ℝ => |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d|)
        (fun _ => 0) (Ioi 0) := by
      intro v hv
      dsimp only
      rw [hderiv v hv, hd]
      norm_num
    refine ⟨IntegrableOn.congr_fun (integrableOn_zero) (fun v hv => (heq hv).symm)
      measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero, ite_eq_left hd]
  · -- Substitute the explicit Gaussian derivative into the inverse-time integral.
    have heq : EqOn (fun v : ℝ => |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) d|)
        (fun v => |d| / (2 * v) * (Real.sqrt (4 * Real.pi * v))⁻¹ *
          Real.exp (-d ^ 2 / (4 * v))) (Ioi 0) := by
      intro v hv
      dsimp only
      rw [hderiv v hv, abs_mul, abs_div, abs_neg,
        abs_of_pos (mul_pos (by norm_num) hv),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ hv.le, sub_zero]
      have hnorm : 2 * Real.pi * (2 * v) = 4 * Real.pi * v := by ring
      have hdenom : 2 * (2 * v) = 4 * v := by ring
      rw [hnorm, hdenom]
      ring
    obtain ⟨hint, hvalue⟩ := integral_inverse_time_gaussian d hd
    refine ⟨hint.congr_fun (fun v hv => (heq hv).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, hvalue, ite_eq_right hd]


/-- The Gaussian derivative is jointly measurable in positive time and space,
as needed for Tonelli in [BI-4.6] and [BI-4.7]. -/
theorem measurable_deriv_gaussianPDFReal_varianceTwo :
    Measurable (fun q : Ioi (0 : ℝ) × ℝ =>
      deriv (gaussianPDFReal 0 (2 * q.1.1.toNNReal)) q.2) := by
  have heq : (fun q : Ioi (0 : ℝ) × ℝ =>
      deriv (gaussianPDFReal 0 (2 * q.1.1.toNNReal)) q.2) =
      (fun q => -q.2 / (2 * q.1.1) * gaussianPDFReal 0 (2 * q.1.1.toNNReal) q.2) := by
    funext q
    exact (hasDerivAt_gaussianPDFReal_varianceTwo_provider q.1 q.2).deriv
  rw [heq]
  fun_prop

/-- For each positive time, the Gaussian spatial derivative is bounded on
the whole line. This supplies all inner convolution integrals in [BI-4.6]. -/
theorem exists_bound_deriv_gaussianPDFReal_varianceTwo (v : Ioi (0 : ℝ)) :
    ∃ C : ℝ, ∀ d : ℝ, |deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) d| ≤ C := by
  have hv : 0 < v.1 := v.2
  use (2 * v.1 + 1) / (2 * v.1) * (Real.sqrt (4 * Real.pi * v.1))⁻¹
  intro d
  rw [(hasDerivAt_gaussianPDFReal_varianceTwo_provider v d).deriv,
    abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos (by norm_num) v.2),
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ v.2.le, sub_zero]
  have hnorm : 2 * Real.pi * (2 * v.1) = 4 * Real.pi * v.1 := by ring
  have hdenom : 2 * (2 * v.1) = 4 * v.1 := by ring
  rw [hnorm, hdenom]
  have hb : |d| * Real.exp (-d ^ 2 / (4 * v.1)) ≤ 2 * v.1 + 1 := by
    -- Bound the polynomial factor by a quadratic, then use x exp(-x) ≤ 1.
    have hquad : |d| ≤ d ^ 2 / 2 + 1 := by
      nlinarith only [sq_nonneg (|d| - 1), sq_abs d]
    have hx := Real.mul_exp_neg_le_exp_neg_one (d ^ 2 / (4 * v.1))
    have he : Real.exp (-d ^ 2 / (4 * v.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d)) (by positivity))
    have he' : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hx' : d ^ 2 / 2 * Real.exp (-d ^ 2 / (4 * v.1)) ≤ 2 * v.1 := by
      have h := mul_le_mul_of_nonneg_left (hx.trans he') (show 0 ≤ 2 * v.1 by positivity)
      have hcoeff : 2 * v.1 * (d ^ 2 / (4 * v.1)) = d ^ 2 / 2 := by
        field_simp [ne_of_gt hv]
        ring
      rw [← neg_div] at h
      rw [← mul_assoc, hcoeff, mul_one] at h
      exact h
    calc
      |d| * Real.exp (-d ^ 2 / (4 * v.1)) ≤
          (d ^ 2 / 2 + 1) * Real.exp (-d ^ 2 / (4 * v.1)) :=
        mul_le_mul_of_nonneg_right hquad (Real.exp_pos _).le
      _ ≤ 2 * v.1 + 1 := by linarith only [hx', he]
  have h := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hb (show 0 ≤ 2 * v.1 by positivity))
    (show 0 ≤ (Real.sqrt (4 * Real.pi * v.1))⁻¹ by positivity)
  convert h using 1
  ring


/-- Integrating the reflected Gaussian difference over positive time gives
one half of the reflected spatial interval length. The proof integrates
the negative spatial derivative and applies Tonelli, as in [BI-4.7]. -/
theorem integral_gaussian_reflection_positiveTime (a b : ℝ≥0) :
    Integrable (fun v : Ioi (0 : ℝ) =>
      gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) - a) -
        gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) + a)) volume ∧
      (∫ v : Ioi (0 : ℝ),
        gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) - a) -
          gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) + a)) =
        ((b : ℝ) + a - |(b : ℝ) - a|) / 2 := by
  let L := |(b : ℝ) - a|
  let U := (b : ℝ) + a
  have hL : 0 ≤ L := abs_nonneg _
  have hLU : L ≤ U := by
    apply abs_le.mpr
    constructor <;> dsimp [U] <;> linarith only [a.coe_nonneg, b.coe_nonneg]
  let f : ℝ × Ioi (0 : ℝ) → ℝ := fun q =>
    |deriv (gaussianPDFReal 0 (2 * q.2.1.toNNReal)) q.1|
  have hf : Measurable f := by
    simpa only [f, Real.norm_eq_abs, Function.comp_apply, Prod.fst_swap, Prod.snd_swap] using
      (measurable_deriv_gaussianPDFReal_varianceTwo.comp measurable_swap).norm
  have htime (u : ℝ) : Integrable (fun v : Ioi (0 : ℝ) => f (u, v)) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp
      (integral_abs_deriv_gaussianPDFReal_varianceTwo_provider u).1
  have htimeValue (u : ℝ) (hu : u ∈ Ioc L U) :
      (∫ v : Ioi (0 : ℝ), f (u, v)) = 1 / 2 := by
    rw [integral_subtype measurableSet_Ioi
      (fun v : ℝ => |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) u|),
      (integral_abs_deriv_gaussianPDFReal_varianceTwo_provider u).2,
      ite_eq_right (ne_of_gt (hL.trans_lt hu.1))]
  -- The time integrals are uniformly one half, so the product integral is finite.
  have hprod : Integrable f ((volume.restrict (Ioc L U)).prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ htime, ?_⟩
    apply (integrable_const (1 / 2 : ℝ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hn : (fun v : Ioi (0 : ℝ) => ‖f (u, v)‖) = (fun v => f (u, v)) := by
      funext v
      exact Real.norm_of_nonneg (abs_nonneg _)
    rw [hn, htimeValue u hu]
  -- The spatial integral is the reflected difference by the fundamental theorem.
  have hspace (v : Ioi (0 : ℝ)) :
      (∫ u in Ioc L U, f (u, v)) =
        gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) - a) -
          gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) + a) := by
    have hpcont : Continuous (gaussianPDFReal 0 (2 * v.1.toNNReal)) :=
      continuous_iff_continuousAt.mpr fun u =>
        (hasDerivAt_gaussianPDFReal_varianceTwo_provider v u).continuousAt
    have hdcont : Continuous (fun u => deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) u) := by
      have heq : (fun u => deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) u) =
          (fun u => -u / (2 * v.1) * gaussianPDFReal 0 (2 * v.1.toNNReal) u) :=
        funext fun u => (hasDerivAt_gaussianPDFReal_varianceTwo_provider v u).deriv
      rw [heq]
      exact (continuous_neg.div_const _).mul hpcont
    have hd (u : ℝ) (hu : u ∈ Set.uIcc L U) :
        HasDerivAt (fun x => -gaussianPDFReal 0 (2 * v.1.toNNReal) x) (f (u, v)) u := by
      have hupos : 0 ≤ u := hL.trans ((Set.uIcc_of_le hLU) ▸ hu).1
      have hnonpos : -u / (2 * v.1) * gaussianPDFReal 0 (2 * v.1.toNNReal) u ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hupos) (by linarith only [v.2.le])) (gaussianPDFReal_nonneg _ _ _)
      convert (hasDerivAt_gaussianPDFReal_varianceTwo_provider v u).neg using 1
      dsimp only [f]
      rw [(hasDerivAt_gaussianPDFReal_varianceTwo_provider v u).deriv, abs_of_nonpos hnonpos]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hdcont.abs.intervalIntegrable L U)
    rw [intervalIntegral.integral_of_le hLU] at hftc
    have heven : gaussianPDFReal 0 (2 * v.1.toNNReal) L =
        gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) - a) := by
      simp only [gaussianPDFReal, sub_zero, L, sq_abs]
    change (∫ u in Ioc L U, f (u, v)) = _ at hftc
    rw [neg_sub_neg, heven] at hftc
    exact hftc
  have hintegrable := hprod.integral_prod_right
  have heq : (fun v : Ioi (0 : ℝ) => ∫ u in Ioc L U, f (u, v)) =
      (fun v => gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) - a) -
        gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) + a)) := funext hspace
  refine ⟨heq ▸ hintegrable, ?_⟩
  rw [← heq, ← integral_integral_swap hprod]
  have hvalue : (∫ u in Ioc L U, ∫ v : Ioi (0 : ℝ), f (u, v)) =
      ∫ u in Ioc L U, (1 / 2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc htimeValue
  rw [hvalue, setIntegral_const, Real.volume_real_Ioc_of_le hLU]
  change (U - L) * (1 / 2) = (U - L) / 2
  ring


end PathLaws
