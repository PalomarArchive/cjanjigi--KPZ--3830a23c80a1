module

public import PathLaws.Frozen.BI.P8KilledHalfLine.VarianceTwoPathEval
public import PathLaws.Frozen.BI.P8KilledHalfLine.FirstZeroTime
public import PathLaws.Frozen.BI.P8KilledHalfLine.HitZeroEndpointEvent
public import PathLaws.Frozen.BI.P8KilledHalfLine.SurvivalEndpointEvent
public import PathLaws.Frozen.BI.P8KilledHalfLine.HalfLineGreenKernel
public import PathLaws.Brownian.KilledHalfLineAux
public import PathLaws.Brownian.KilledHalfLineSetIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.HittingTime

/-!
# Brownian motion killed at zero on the positive half-line

The Brownian variance rate is two, so the
generator is the second derivative and the Green kernel is `min(a,b)`.
These general statements supply the killed density and Green kernel in
[BI-4.7], and the Gaussian derivative time integral in [BI-4.6].

We reuse Mathlib's Gaussian density, scalar Brownian predicate and literal
first hitting time. Positive times have carrier `Set.Ioi (0 : ℝ)`; the local
subtype measure instance below is Lebesgue measure restricted to that set.
No transition density at time zero is defined. The spatial density is extended
by zero outside the positive half-line, as required for the killed law.

-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution

noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

/-! ### Definitions -/

example (a u : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    varianceTwoPathEval a u w = (a : ℝ) + Real.sqrt 2 * w u := rfl

example (a : ℝ≥0) :
    firstZeroTime a =
      hittingAfter (varianceTwoPathEval a) ({0} : Set ℝ) 0 := rfl

example (v : Ioi (0 : ℝ)) (a : ℝ≥0) (A : Set ℝ) :
    hitZeroEndpointEvent v a A =
      {w | hittingAfter (varianceTwoPathEval a) ({0} : Set ℝ) 0 w ≤
          (v.1.toNNReal : WithTop ℝ≥0) ∧
        varianceTwoPathEval a v.1.toNNReal w ∈ A} := rfl

example (v : Ioi (0 : ℝ)) (a : ℝ≥0) (A : Set ℝ) :
    survivalEndpointEvent v a A =
      {w | (v.1.toNNReal : WithTop ℝ≥0) <
          hittingAfter (varianceTwoPathEval a) ({0} : Set ℝ) 0 w ∧
        varianceTwoPathEval a v.1.toNNReal w ∈ A} := rfl

example (a b : ℝ≥0) :
    halfLineGreenKernel a b = min (a : ℝ) (b : ℝ) := rfl


/-- Convolving the Gaussian spatial derivative with a nonnegative
mass-one integrable potential preserves the uniform time `L¹` bound
`1/2`. All inner integrals and the absolute time integral are integrable.
In [BI-4.6] the potential is the autocorrelation mollifier `Rε`. -/
theorem integral_abs_convolution_deriv_gaussianPDFReal_varianceTwo_le_provider
    (R : ℝ → ℝ) (hR : Integrable R volume)
    (hRnonneg : ∀ᵐ z ∂(volume : Measure ℝ), 0 ≤ R z)
    (hRmass : (∫ z : ℝ, R z) = 1) (d : ℝ) :
    (∀ v : ℝ, 0 < v →
      Integrable (fun z : ℝ =>
        R z * deriv (gaussianPDFReal 0 (2 * v.toNNReal)) (d - z)) volume) ∧
      IntegrableOn
        (fun v : ℝ =>
          |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.toNNReal))) d|)
        (Ioi 0) volume ∧
      (∫ v : ℝ in Ioi 0,
        |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.toNNReal))) d|) ≤
        (1 / 2 : ℝ) := by
  let f : Ioi (0 : ℝ) × ℝ → ℝ := fun q =>
    R q.2 * deriv (gaussianPDFReal 0 (2 * q.1.1.toNNReal)) (d - q.2)
  have hderiv : Measurable (fun q : Ioi (0 : ℝ) × ℝ =>
      deriv (gaussianPDFReal 0 (2 * q.1.1.toNNReal)) (d - q.2)) :=
    measurable_deriv_gaussianPDFReal_varianceTwo.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hf : AEStronglyMeasurable f (volume.prod volume) :=
    hR.aestronglyMeasurable.comp_snd.mul hderiv.aestronglyMeasurable
  -- At every fixed positive time, boundedness of the derivative gives the inner integral.
  have hinner (v : Ioi (0 : ℝ)) : Integrable (fun z => f (v, z)) volume := by
    obtain ⟨C, hC⟩ := exists_bound_deriv_gaussianPDFReal_varianceTwo v
    exact hR.mul_bdd ((hderiv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using hC (d - z)))
  -- In the opposite order the absolute time integral is bounded by |R(z)| / 2.
  have htime (z : ℝ) : Integrable (fun v : Ioi (0 : ℝ) => |f (v, z)|) volume ∧
      (∫ v : Ioi (0 : ℝ), |f (v, z)|) ≤ |R z| * (1 / 2 : ℝ) := by
    obtain ⟨hint, hvalue⟩ := integral_abs_deriv_gaussianPDFReal_varianceTwo_provider (d - z)
    have hint' : Integrable (fun v : Ioi (0 : ℝ) =>
        |deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) (d - z)|) volume :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hint
    have heq : (fun v : Ioi (0 : ℝ) => |f (v, z)|) =
        (fun v => |R z| * |deriv (gaussianPDFReal 0 (2 * v.1.toNNReal)) (d - z)|) := by
      funext v
      exact abs_mul _ _
    rw [heq]
    refine ⟨hint'.const_mul _, ?_⟩
    rw [integral_const_mul, integral_subtype measurableSet_Ioi
      (fun v : ℝ => |deriv (gaussianPDFReal 0 (2 * v.toNNReal)) (d - z)|), hvalue]
    split_ifs
    · simp only [mul_zero]
      positivity
    · exact le_rfl
  have htimeInt : Integrable (fun z => ∫ v : Ioi (0 : ℝ), ‖f (v, z)‖) volume := by
    apply (hR.norm.mul_const (1 / 2 : ℝ)).mono'
      hf.norm.prod_swap.integral_prod_right'
    filter_upwards with z
    change ‖∫ v : Ioi (0 : ℝ), ‖f (v, z)‖‖ ≤ ‖R z‖ * (1 / 2 : ℝ)
    simp only [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun v => abs_nonneg (f (v, z))))]
    exact (htime z).2
  have hprod : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff' hf).mpr
    refine ⟨?_, htimeInt⟩
    filter_upwards [hf.prodMk_right] with z hz
    exact (integrable_norm_iff hz).mp
      (by simpa only [Real.norm_eq_abs] using (htime z).1)
  have hconv : Integrable (fun v : Ioi (0 : ℝ) =>
      |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.1.toNNReal))) d|) volume := by
    change Integrable (fun v : Ioi (0 : ℝ) => |∫ z, f (v, z)|) volume
    simpa only [Real.norm_eq_abs] using hprod.integral_prod_left.norm
  refine ⟨fun v hv => hinner ⟨v, hv⟩,
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hconv, ?_⟩
  -- Triangle inequality, Fubini, and the time bound leave half the mass of R.
  rw [← integral_subtype measurableSet_Ioi
    (fun v : ℝ => |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.toNNReal))) d|)]
  calc
    (∫ v : Ioi (0 : ℝ), |(R ⋆ deriv (gaussianPDFReal 0 (2 * v.1.toNNReal))) d|) ≤
        ∫ v : Ioi (0 : ℝ), ∫ z : ℝ, |f (v, z)| := by
      apply integral_mono hconv hprod.integral_norm_prod_left
      intro v
      change |∫ z : ℝ, f (v, z)| ≤ ∫ z : ℝ, ‖f (v, z)‖
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => f (v, z))
    _ = ∫ z : ℝ, ∫ v : Ioi (0 : ℝ), |f (v, z)| :=
      integral_integral_swap hprod.norm
    _ ≤ ∫ z : ℝ, R z * (1 / 2 : ℝ) := by
      apply integral_mono_ae hprod.norm.integral_prod_right (hR.mul_const _)
      filter_upwards [hRnonneg] with z hz
      simpa only [Real.norm_eq_abs, abs_of_nonneg hz] using (htime z).2
    _ = 1 / 2 := by rw [integral_mul_const, hRmass, one_mul]

private theorem killedHalfLineDensity_bounds
    (v : Ioi (0 : ℝ)) (a : ℝ≥0) (b : ℝ) :
    0 ≤ killedHalfLineDensity v a b ∧
      killedHalfLineDensity v a b ≤ gaussianPDFReal a (2 * v.1.toNNReal) b := by
  by_cases hb : b ∈ Ioi (0 : ℝ)
  · rw [killedHalfLineDensity, indicator_of_mem hb]
    have hreflect : gaussianPDFReal 0 (2 * v.1.toNNReal) (b + a) ≤
        gaussianPDFReal 0 (2 * v.1.toNNReal) (b - a) := by
      simp only [gaussianPDFReal, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [mul_nonneg a.coe_nonneg (le_of_lt hb)]
    refine ⟨sub_nonneg.mpr hreflect, ?_⟩
    have hnonneg := gaussianPDFReal_nonneg 0 (2 * v.1.toNNReal) (b + a)
    have hshift : gaussianPDFReal 0 (2 * v.1.toNNReal) (b - a) =
        gaussianPDFReal a (2 * v.1.toNNReal) b := by
      simp only [gaussianPDFReal, sub_zero]
    rw [← hshift]
    exact sub_le_self _ hnonneg
  · rw [killedHalfLineDensity, indicator_of_notMem hb]
    exact ⟨le_rfl, gaussianPDFReal_nonneg _ _ _⟩

/-- The killed density is nonnegative, integrable, and has total mass at
most one. This supplies the subprobability density used in [BI-4.7]. -/
theorem killedHalfLineDensity_subprobability_provider
    (v : Ioi (0 : ℝ)) (a : ℝ≥0) :
    (∀ b : ℝ, 0 ≤ killedHalfLineDensity v a b) ∧
      Integrable (killedHalfLineDensity v a) volume ∧
      (∫ b : ℝ, killedHalfLineDensity v a b) ≤ 1 := by
  -- The reflected term is smaller than the unreflected density on the half-line.
  have hnonneg := fun b => (killedHalfLineDensity_bounds v a b).1
  have hupper := fun b => (killedHalfLineDensity_bounds v a b).2
  have hvariance : 2 * v.1.toNNReal ≠ 0 := by
    exact ne_of_gt (mul_pos (by norm_num) (Real.toNNReal_pos.mpr v.2))
  -- Both translated Gaussian densities are integrable; restriction preserves this.
  have hleft : Integrable (fun b : ℝ =>
      gaussianPDFReal 0 (2 * v.1.toNNReal) (b - a)) volume :=
    (integrable_gaussianPDFReal 0 _).comp_sub_right a
  have hright : Integrable (fun b : ℝ =>
      gaussianPDFReal 0 (2 * v.1.toNNReal) (b + a)) volume :=
    (integrable_gaussianPDFReal 0 _).comp_add_right a
  have hint : Integrable (killedHalfLineDensity v a) volume :=
    (hleft.sub hright).indicator measurableSet_Ioi
  refine ⟨hnonneg, hint, ?_⟩
  -- Compare its mass with the full Gaussian probability density.
  calc
    (∫ b : ℝ, killedHalfLineDensity v a b) ≤
        ∫ b : ℝ, gaussianPDFReal a (2 * v.1.toNNReal) b :=
      integral_mono hint (integrable_gaussianPDFReal _ _) hupper
    _ = 1 := integral_gaussianPDFReal_eq_one _ hvariance

/-- Reflection after the first zero identifies the paths that have hit
zero and end in a positive Borel set with a Gaussian started at `-a`.
This is the reflection step in the killed-density argument of [BI-4.7]. -/
theorem brownian_hit_zero_positive_endpoint_provider
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (A : Set ℝ) (hA : MeasurableSet A) (hApos : A ⊆ Ioi 0) :
    W.toMeasure (hitZeroEndpointEvent v a A) =
      gaussianReal (-(a : ℝ)) (2 * v.1.toNNReal) A := by
  -- Reflect the post-hit increment, retaining the full Borel endpoint event.
  have hreflect := measure_hit_zero_endpoint_eq_neg_endpoint W hW
    v.1.toNNReal a (Real.sqrt 2) a.coe_nonneg A hA hApos
  change W.toMeasure (hitZeroEndpointEvent v a A) = _ at hreflect
  rw [hreflect]
  -- The reflected endpoint is a Gaussian of mean -a and variance 2v.
  have hlaw := gaussianReal_neg
    (gaussianReal_const_add (gaussianReal_const_mul
      (hW.hasLaw_eval v.1.toNNReal) (Real.sqrt 2)) (a : ℝ))
  have hvariance : (⟨Real.sqrt 2 ^ 2, sq_nonneg _⟩ : ℝ≥0) = 2 := by
    apply NNReal.eq
    exact Real.sq_sqrt (by norm_num)
  have hvariance' : NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) = 2 := hvariance
  simpa only [zero_add, mul_zero, hvariance', Pi.neg_apply, varianceTwoPathEval, ofPred_mem_eq] using
    hlaw.measure_eq (p := fun x => x ∈ A) hA




/-- A continuous variance-two path started nonnegative has a positive endpoint
while it survives. This is the surviving-path observation in [BI-4.7]. -/
theorem varianceTwoPathEval_pos_of_survival (a t : ℝ≥0) (w : C(ℝ≥0, ℝ))
    (hzero : w 0 = 0) (hs : (t : WithTop ℝ≥0) < firstZeroTime a w) :
    0 < varianceTwoPathEval a t w := by
  -- A nonpositive endpoint would force a zero between the nonnegative start and t.
  have hc : Continuous (fun u => varianceTwoPathEval a u w) :=
    continuous_const.add (continuous_const.mul w.continuous)
  have hstart : 0 ≤ varianceTwoPathEval a 0 w := by
    simpa only [varianceTwoPathEval, hzero, mul_zero, add_zero] using a.coe_nonneg
  by_contra hpos
  obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc' (show 0 ≤ t from zero_le)
    hc.continuousOn ⟨le_of_not_gt hpos, hstart⟩
  have hhit : firstZeroTime a w ≤ (t : WithTop ℝ≥0) :=
    (hittingAfter_le_iff_hitBy _ _ isClosed_singleton t w hc).mpr ⟨u, hu.2, hroot⟩
  exact hs.not_ge hhit

/-- Before the first zero, the endpoint has the reflected killed density.
The uncapped first hit is Mathlib's `hittingAfter`, with value infinity
when no hit occurs. This is the transition-density formula of [BI-4.7]. -/
theorem brownian_killedHalfLine_transition_provider
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (A : Set ℝ) (hA : MeasurableSet A) :
    IntegrableOn (killedHalfLineDensity v a) A volume ∧
      W.toMeasure (survivalEndpointEvent v a A) =
        ENNReal.ofReal (∫ b in A, killedHalfLineDensity v a b) := by
  refine ⟨(killedHalfLineDensity_subprobability_provider v a).2.1.integrableOn, ?_⟩
  let T := v.1.toNNReal
  let B := A ∩ Ioi (0 : ℝ)
  let S : Set C(ℝ≥0, ℝ) := {w | varianceTwoPathEval a T w ∈ B}
  let H := hitZeroEndpointEvent v a B
  have hB : MeasurableSet B := hA.inter measurableSet_Ioi
  have hcont : HasContinuousPaths (varianceTwoPathEval a) := fun w =>
    continuous_const.add (continuous_const.mul w.continuous)
  have hhit (w : C(ℝ≥0, ℝ)) : firstZeroTime a w ≤ (T : WithTop ℝ≥0) ↔
      w ∈ hitBy (varianceTwoPathEval a) {0} T :=
    hittingAfter_le_iff_hitBy _ _ isClosed_singleton T w (hcont w)
  have hAdapted : Adapted brownianNaturalFiltration (varianceTwoPathEval a) := by
    intro u
    have heval : Measurable[brownianNaturalFiltration u]
        (fun w : C(ℝ≥0, ℝ) => w u) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup₂_of_le u le_rfl le_rfl
    exact measurable_const.add (measurable_const.mul heval)
  have hE : MeasurableSet (hitBy (varianceTwoPathEval a) {0} T) :=
    (brownianNaturalFiltration.le T) _
      (measurableSet_hit_of_continuous_provider brownianNaturalFiltration
        (varianceTwoPathEval a) {0} T isClosed_singleton hcont hAdapted)
  have hE' : {w | firstZeroTime a w ≤ (T : WithTop ℝ≥0)} =
      hitBy (varianceTwoPathEval a) {0} T := by
    ext w
    exact hhit w
  have hH : MeasurableSet H := by
    change MeasurableSet ({w | firstZeroTime a w ≤ (T : WithTop ℝ≥0)} ∩ S)
    rw [hE']
    exact hE.inter (hB.preimage
      (measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval T))))
  have hHS : H ⊆ S := fun _ hw => hw.2
  -- A surviving path started nonnegative has a strictly positive endpoint.
  have hsurv : survivalEndpointEvent v a A =ᵐ[W.toMeasure] S \ H := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with w hwzero
    apply propext
    change (T : WithTop ℝ≥0) < firstZeroTime a w ∧ varianceTwoPathEval a T w ∈ A ↔
      varianceTwoPathEval a T w ∈ B ∧
        ¬(firstZeroTime a w ≤ (T : WithTop ℝ≥0) ∧ varianceTwoPathEval a T w ∈ B)
    constructor
    · rintro ⟨ht, hwA⟩
      have hpos := varianceTwoPathEval_pos_of_survival a T w hwzero ht
      exact ⟨⟨hwA, hpos⟩, fun h => (not_le_of_gt ht) h.1⟩
    · rintro ⟨hwB, hnot⟩
      exact ⟨lt_of_not_ge (fun ht => hnot ⟨ht, hwB⟩), hwB.1⟩
  have hvariance : 2 * T ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (Real.toNNReal_pos.mpr v.2))
  have hlaw : HasLaw (varianceTwoPathEval a T) (gaussianReal a (2 * T)) W.toMeasure := by
    have h := gaussianReal_const_add
      (gaussianReal_const_mul (hW.hasLaw_eval T) (Real.sqrt 2)) (a : ℝ)
    have hv : NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) = 2 := by
      apply NNReal.eq
      exact Real.sq_sqrt (by norm_num)
    change HasLaw (fun w => (a : ℝ) + Real.sqrt 2 * w T) _ W.toMeasure
    simpa only [hv, mul_zero, zero_add] using h
  -- Subtract the reflected hit mass from the unrestricted endpoint mass.
  have hmass : W.toMeasure (survivalEndpointEvent v a A) =
      gaussianReal a (2 * T) B - gaussianReal (-(a : ℝ)) (2 * T) B := by
    rw [measure_congr hsurv, measure_sdiff hHS hH.nullMeasurableSet (measure_ne_top _ _)]
    have hS : W.toMeasure S = gaussianReal a (2 * T) B := by
      simpa only [ofPred_mem_eq] using hlaw.measure_eq (p := fun x => x ∈ B) hB
    rw [hS]
    exact congrArg (fun x => gaussianReal a (2 * T) B - x)
      (brownian_hit_zero_positive_endpoint_provider W hW v a B hB inter_subset_right)
  -- The indicator restricts the density integral to positive endpoints.
  have hintegral : (∫ b in A, killedHalfLineDensity v a b) =
      (∫ b in B, gaussianPDFReal a (2 * T) b) -
        ∫ b in B, gaussianPDFReal (-(a : ℝ)) (2 * T) b := by
    simp only [killedHalfLineDensity, setIntegral_indicator measurableSet_Ioi]
    have hformula : (fun b : ℝ =>
        gaussianPDFReal 0 (2 * T) (b - a) - gaussianPDFReal 0 (2 * T) (b + a)) =
        (fun b => gaussianPDFReal a (2 * T) b - gaussianPDFReal (-(a : ℝ)) (2 * T) b) := by
      funext b
      simp only [gaussianPDFReal, sub_zero, sub_neg_eq_add]
    change (∫ b in B, gaussianPDFReal 0 (2 * T) (b - a) -
      gaussianPDFReal 0 (2 * T) (b + a)) = _
    rw [hformula, integral_sub (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_gaussianPDFReal _ _).integrableOn]
  rw [hmass, hintegral, gaussianReal_apply_eq_integral _ hvariance,
    gaussianReal_apply_eq_integral _ hvariance, ENNReal.ofReal_sub _
      (integral_nonneg (fun b => gaussianPDFReal_nonneg _ _ b))]

/-- Integrating the reflected Gaussian difference in time gives
`(b + a - |b - a|)/2 = min(a,b)`. The formula includes zero starts and
zero endpoints. This is the Gaussian computation in [BI-4.7]. -/
theorem integral_gaussianPDFReal_sub_reflection_provider
    (a b : ℝ≥0) :
    IntegrableOn
        (fun v : ℝ =>
          gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) - a) -
            gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) + a))
        (Ioi 0) volume ∧
      (∫ v : ℝ in Ioi 0,
        gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) - a) -
          gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) + a)) =
        halfLineGreenKernel a b := by
  -- Integrate the negative spatial derivative, then swap the space and time integrals.
  obtain ⟨hint, hvalue⟩ := integral_gaussian_reflection_positiveTime a b
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hint, ?_⟩
  rw [← integral_subtype measurableSet_Ioi
    (fun v : ℝ => gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) - a) -
      gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) + a)), hvalue]
  -- The reflected interval length is twice the smaller endpoint distance.
  unfold halfLineGreenKernel
  rw [min_def]
  split_ifs with hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab))]
    ring

/-- The time integral of the killed transition density is the half-line
Green kernel `min(a,b)`. The time measure is restricted Lebesgue measure
on positive times. This is the Green-kernel identity in [BI-4.7]. -/
theorem integral_killedHalfLineDensity_positiveTime (a b : ℝ≥0) :
    Integrable
        (fun v : Ioi (0 : ℝ) => killedHalfLineDensity v a b) volume ∧
      (∫ v : Ioi (0 : ℝ), killedHalfLineDensity v a b) =
        halfLineGreenKernel a b := by
  by_cases hb : (b : ℝ) = 0
  · -- At the zero endpoint the killed density and Green kernel both vanish.
    have heq : (fun v : Ioi (0 : ℝ) => killedHalfLineDensity v a b) = 0 := by
      funext v
      rw [killedHalfLineDensity, indicator_of_notMem (by simp only [hb, mem_Ioi, lt_self_iff_false, not_false_eq_true])]
      rfl
    rw [heq]
    refine ⟨integrable_zero _ _ _, ?_⟩
    change (∫ _ : Ioi (0 : ℝ), (0 : ℝ)) = halfLineGreenKernel a b
    rw [integral_zero]
    simp only [halfLineGreenKernel, hb, min_eq_right a.coe_nonneg]
  · -- At positive endpoints the indicator is one, so the reflected identity applies.
    have hbpos : (b : ℝ) ∈ Ioi 0 := lt_of_le_of_ne b.coe_nonneg (Ne.symm hb)
    have heq : (fun v : Ioi (0 : ℝ) => killedHalfLineDensity v a b) =
        (fun v => gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) - a) -
          gaussianPDFReal 0 (2 * v.1.toNNReal) ((b : ℝ) + a)) := by
      funext v
      exact indicator_of_mem hbpos _
    rw [heq]
    obtain ⟨hint, hvalue⟩ := integral_gaussianPDFReal_sub_reflection_provider a b
    refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hint, ?_⟩
    rw [integral_subtype measurableSet_Ioi
      (fun v : ℝ => gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) - a) -
        gaussianPDFReal 0 (2 * v.toNNReal) ((b : ℝ) + a)), hvalue]

/-- The time integral of the killed transition density is the half-line
Green kernel `min(a,b)`. The time measure is Lebesgue measure on ℝ
restricted to `Set.Ioi (0 : ℝ)`. This is the Green-kernel identity in [BI-4.7]. -/
theorem integral_killedHalfLineDensity_provider (a b : ℝ≥0) :
    IntegrableOn
        (fun v : ℝ =>
          if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0)
        (Set.Ioi 0) volume ∧
      (∫ v in Set.Ioi (0 : ℝ),
        if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0) =
        halfLineGreenKernel a b := by
  -- Use the reflected-Gaussian computation on positive-time subtypes.
  obtain ⟨hint, hvalue⟩ := integral_killedHalfLineDensity_positiveTime a b
  -- Identify the guarded set integral with the same positive-time integral.
  refine ⟨(integrable_killedHalfLineDensity_subtype_iff a b).mp hint, ?_⟩
  exact (integral_killedHalfLineDensity_subtype_eq a b).symm.trans hvalue

/-- The nonnegative time integral of the killed density is the Green kernel;
this is the form used by Tonelli in the occupation argument of [BI-4.7]. -/
theorem lintegral_killedHalfLineDensity_positiveTime (a b : ℝ≥0) :
    (∫⁻ v : Ioi (0 : ℝ), ENNReal.ofReal (killedHalfLineDensity v a b)) =
      ENNReal.ofReal (halfLineGreenKernel a b) := by
  -- Nonnegativity converts the integrable real time integral to a nonnegative one.
  obtain ⟨hint, hvalue⟩ := integral_killedHalfLineDensity_positiveTime a b
  exact ((ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun v =>
    (killedHalfLineDensity_subprobability_provider v a).1 _)).symm).trans
      (congrArg ENNReal.ofReal hvalue)

/-- The killed Green kernel is nonnegative and bounded by the endpoint
distance to zero, uniformly over the start. This is the bound used for
the first occupation moment in [BI-4.7]. -/
theorem halfLineGreenKernel_nonneg_le_provider (a b : ℝ≥0) :
    0 ≤ halfLineGreenKernel a b ∧ halfLineGreenKernel a b ≤ b := by
  -- The minimum of the nonnegative distances is nonnegative and at most b.
  exact ⟨le_min a.coe_nonneg b.coe_nonneg, min_le_right _ _⟩

end

end PathLaws

end
