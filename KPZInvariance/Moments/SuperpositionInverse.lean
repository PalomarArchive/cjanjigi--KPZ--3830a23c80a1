module

public import KPZInvariance.Moments.SuperpositionInverseAux
public import KPZInvariance.Setting
public import KPZInvariance.Mollified.PathKernels
public import KPZInvariance.Moments.BridgeProjection
public import KPZInvariance.Moments.BridgeInverse
public import PathLaws.Brownian.BridgeDisintegration
import Mathlib.Probability.Moments.IntegrableExpMul

@[expose] public section

/-! Jensen transfer to the Brownian-data partition, [BI-4.3]. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

open SuperpositionInverseAux

/-- The heat average of `exp(p²|y|/2)` is bounded by its centered Gaussian
average times `exp(p²|x|/2)`. The centered average is finite and strictly
positive, so it can be absorbed into the source's constant `C(T,p,φ)`.
This is the last inequality in [BI-4.3]. -/
theorem heat_initial_inverse_envelope_provider
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (p : ℝ) (hp : 0 < p) :
    Integrable (fun z : ℝ => Real.exp (p ^ 2 * |z| / 2)) (gaussianReal 0 T) ∧
    0 < ∫ z : ℝ, Real.exp (p ^ 2 * |z| / 2) ∂gaussianReal 0 T ∧
    ∀ x : ℝ,
      Integrable (fun y => GreensCDRP.heat T (y - x) *
        Real.exp (p ^ 2 * |y| / 2)) (volume : Measure ℝ) ∧
      (∫ y, GreensCDRP.heat T (y - x) * Real.exp (p ^ 2 * |y| / 2)) ≤
        Real.exp (p ^ 2 * |x| / 2) *
          (∫ z : ℝ, Real.exp (p ^ 2 * |z| / 2) ∂gaussianReal 0 T) := by
  let c := p ^ 2 / 2
  have hc : 0 ≤ c := div_nonneg (pow_nonneg hp.le 2) (by norm_num)
  have hT0 : T ≠ 0 := (NNReal.coe_pos.mp hT).ne'
  -- Gaussian exponential moments at both signs control the absolute value.
  have hi : Integrable (fun z : ℝ => Real.exp (p ^ 2 * |z| / 2))
      (gaussianReal 0 T) := by
    simpa only [c, div_mul_eq_mul_div] using
      (integrable_exp_mul_abs
        (integrable_exp_mul_gaussianReal (μ := 0) (v := T) c)
        (integrable_exp_mul_gaussianReal (μ := 0) (v := T) (-c)))
  refine ⟨hi, integral_exp_pos hi, ?_⟩
  intro x
  -- The triangle inequality separates the deterministic start from the endpoint.
  have hbound (z : ℝ) : Real.exp (p ^ 2 * |z + x| / 2) ≤
      Real.exp (p ^ 2 * |x| / 2) * Real.exp (p ^ 2 * |z| / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha := mul_le_mul_of_nonneg_left (abs_add_le z x) hc
    dsimp only [c] at ha
    nlinarith only [ha]
  have hshift : Integrable (fun z : ℝ => Real.exp (p ^ 2 * |z + x| / 2))
      (gaussianReal 0 T) :=
    (hi.const_mul _).mono' (by fun_prop)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hbound z)
  have hmap : (gaussianReal 0 T).map (fun z => z + x) = gaussianReal x T := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := T) x)
  have hix : Integrable (fun y : ℝ => Real.exp (p ^ 2 * |y| / 2))
      (gaussianReal x T) := by
    rw [← hmap]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 hshift
  -- Convert the translated Gaussian expectation to the heat-weighted Lebesgue integral.
  have hheat (y : ℝ) : GreensCDRP.heat T (y - x) = gaussianPDFReal x T y := by
    rw [heat_eq_variance_one_provider T (y - x) hT]
    simp only [gaussianPDFReal]
  have hweighted : Integrable (fun y => gaussianPDFReal x T y *
      Real.exp (p ^ 2 * |y| / 2)) (volume : Measure ℝ) := by
    rw [gaussianReal_of_var_ne_zero x hT0] at hix
    have hh := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF x T)
      (ae_of_all _ (fun y => gaussianPDF_lt_top))).mp hix
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hh
  have heq : (∫ y, GreensCDRP.heat T (y - x) * Real.exp (p ^ 2 * |y| / 2)) =
      ∫ z : ℝ, Real.exp (p ^ 2 * |z + x| / 2) ∂gaussianReal 0 T := by
    simp_rw [hheat]
    change (∫ y, gaussianPDFReal x T y • Real.exp (p ^ 2 * |y| / 2)) = _
    rw [← integral_gaussianReal_eq_integral_smul hT0, ← hmap]
    exact integral_map (by fun_prop) (by fun_prop)
  refine ⟨by simpa only [hheat] using hweighted, ?_⟩
  rw [heq, ← integral_const_mul]
  exact integral_mono hshift (hi.const_mul _) hbound

/-- Independence of `B` and the full forcing factors the endpoint inverse
moment. The Gaussian height moment is bounded by `exp(p²|y|/2)`, using the
mollified interval-test contraction from K2. Integrability of both factors
and their product, and the bridge's positive finite domain, are conclusions.
This is the independence step in the last display of [BI-4.3]. -/
theorem bridge_inverse_initial_moment_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (p : ℝ) (hp : 0 < p) (x y : ℝ) :
    (∀ᵐ ω ∂P, 0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
      bridgePartition b S.W φ ε s T hT ν x y ω < ⊤) ∧
    Integrable (fun ω =>
      (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p)) P ∧
    Integrable (fun ω => Real.exp (-p * mollifiedHeight φ ε (S.B ω) y)) P ∧
    Integrable (fun ω =>
      (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) *
        Real.exp (-p * mollifiedHeight φ ε (S.B ω) y)) P ∧
    (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) *
      Real.exp (-p * mollifiedHeight φ ε (S.B ω) y) ∂P) =
      (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) *
        (∫ ω, Real.exp (-p * mollifiedHeight φ ε (S.B ω) y) ∂P) ∧
    (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) *
      Real.exp (-p * mollifiedHeight φ ε (S.B ω) y) ∂P) ≤
      (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) *
        Real.exp (p ^ 2 * |y| / 2) := by
  classical
  -- K12B supplies inverse integrability and the positive finite sections.
  obtain ⟨C, _, hC⟩ := bridge_uniform_inverse_moments_provider φ T hT p hp
  have hb := (hC Ω ι P S.W S.white_noise b ε hε s ν).2 x y
  have hg := mollifiedHeight_exponential_moment_provider P S φ ε (-p) y
  -- Both factors are measurable functions of the independent whole fields.
  let H := Lp ℝ 2 (volume : Measure (ℝ × ℝ))
  let V : GreensCDRP.SpaceTimeNoise (H → ℝ) := fun h w => w h
  have hm := bridgePartition_joint_measurable V (fun h => measurable_pi_apply h)
    b φ ε s T hT ν
  have hf : Measurable (fun w : H → ℝ =>
      (bridgePartition b V φ ε s T hT ν x y w).toReal ^ (-p)) := by
    have hsec : Measurable (fun w : H → ℝ => bridgePartition b V φ ε s T hT ν x y w) :=
      hm.comp ((measurable_const : Measurable (fun _ : H → ℝ => (x, y))).prodMk measurable_id)
    exact hsec.ennreal_toReal.pow_const (-p)
  have hh := initial_exp_measurable φ ε p y
  have hind : IndepFun
      (fun ω => (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p))
      (fun ω => Real.exp (-p * mollifiedHeight φ ε (S.B ω) y)) P := by
    exact S.independent.symm.comp hf hh
  have hprod := hind.integrable_mul hb.2.1 hg.1
  have heq := hind.integral_fun_mul_eq_mul_integral
    hb.2.1.aestronglyMeasurable hg.1.aestronglyMeasurable
  refine ⟨hb.1, hb.2.1, hg.1, hprod, heq, ?_⟩
  -- The initial Gaussian variance is bounded by the endpoint displacement.
  rw [heq]
  apply mul_le_mul_of_nonneg_left
  · simpa only [neg_sq] using hg.2.2
  · exact integral_nonneg (fun ω => Real.rpow_nonneg (ENNReal.toReal_nonneg) _)


/-- The weighted endpoint inverse moment used in both the Jensen and final
expectation steps of [BI-4.3], with the already chosen bridge budget. -/
private theorem bridge_inverse_initial_weighted_moment
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (p : ℝ) (hp : 0 < p) (x y C : ℝ)
    (hC : Integrable
      (fun ω => (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p)) P ∧
      (∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) ≤ C) :
    Integrable (fun ω => GreensCDRP.heat T (y - x) *
      ((bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
        Real.exp (mollifiedHeight φ ε (S.B ω) y)) ^ (-p)) P ∧
    (∫ ω, GreensCDRP.heat T (y - x) *
      ((bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
        Real.exp (mollifiedHeight φ ε (S.B ω) y)) ^ (-p) ∂P) ≤
      C * (GreensCDRP.heat T (y - x) * Real.exp (p ^ 2 * |y| / 2)) := by
  -- Separate the initial exponential, then use independence and its Gaussian bound.
  have hi := bridge_inverse_initial_moment_provider P S b φ ε hε s T hT ν p hp x y
  have he (ω : Ω) := inverse_mul_exp
    (bridgePartition b S.W φ ε s T hT ν x y ω).toReal
    (mollifiedHeight φ ε (S.B ω) y) p ENNReal.toReal_nonneg
  simp_rw [he]
  refine ⟨hi.2.2.2.1.const_mul _, ?_⟩
  have hn : 0 ≤ GreensCDRP.heat T (y - x) := by
    have hheat : GreensCDRP.heat T (y - x) = gaussianPDFReal x T y := by
      rw [heat_eq_variance_one_provider T (y - x) hT]
      rfl
    rw [hheat]
    exact gaussianPDFReal_nonneg x T y
  rw [integral_const_mul]
  -- Apply the same fixed bridge budget before integrating over the endpoint.
  calc
    _ ≤ GreensCDRP.heat T (y - x) *
        ((∫ ω, (bridgePartition b S.W φ ε s T hT ν x y ω).toReal ^ (-p) ∂P) *
          Real.exp (p ^ 2 * |y| / 2)) := mul_le_mul_of_nonneg_left hi.2.2.2.2.2 hn
    _ ≤ GreensCDRP.heat T (y - x) * (C * Real.exp (p ^ 2 * |y| / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC.2 (Real.exp_pos _).le) hn
    _ = _ := by ring

/-- Brownian endpoint disintegration expresses `Zε(x)` as the heat-weighted
superposition of `zε(x,y) exp(hε(y))`. Integrability and the positive finite
domain are conclusions on one event for the fixed start. Bridge section
integrability and positivity hold for Lebesgue-almost every endpoint on that
same event. This is the final disintegration step of [BI-4.3]. -/
theorem mollifiedPartition_bridge_disintegration_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (x : ℝ) :
    ∀ᵐ ω ∂P,
      ω ∈ polymerDomain S b φ ε s T ν x ∧
      Integrable (fun X => pathWeight S b φ ε s T X ω)
        (referencePathLaw ν T x) ∧
      (∀ᵐ y ∂(volume : Measure ℝ),
        0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
        bridgePartition b S.W φ ε s T hT ν x y ω < ⊤ ∧
        Integrable (fun X => pathWickWeight b S.W φ ε s T X ω)
          (PathLaws.brownianBridgeLaw hT x y ν.1 :
            Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) ∧
      Integrable (fun y => GreensCDRP.heat T (y - x) *
        (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
          Real.exp (mollifiedHeight φ ε (S.B ω) y)) (volume : Measure ℝ) ∧
      mollifiedPartition S b φ ε s T ν x ω =
        ∫⁻ y, ENNReal.ofReal (GreensCDRP.heat T (y - x)) *
          bridgePartition b S.W φ ε s T hT ν x y ω *
            ENNReal.ofReal (Real.exp (mollifiedHeight φ ε (S.B ω) y)) ∧
      (mollifiedPartition S b φ ε s T ν x ω).toReal =
        ∫ y, GreensCDRP.heat T (y - x) *
          (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
            Real.exp (mollifiedHeight φ ε (S.B ω) y) := by
  classical
  -- The approved scale restriction is retained; disintegration also holds beyond it.
  have _ := hε
  let μ := referencePathLaw ν T x
  have : IsProbabilityMeasure μ := by dsimp only [μ, referencePathLaw]; infer_instance
  have hm := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  have hp := (pathWeight_joint_provider P S b φ ε s T).2.2.2.2
  have hs : PathLaws.scaledPathLaw 1 ν.1 = ν.1 :=
    PathLaws.BridgeOccupationAux.scaledPathLaw_one ν.1
  have hheat (y : ℝ) : gaussianPDFReal x T y = GreensCDRP.heat T (y - x) := by
    rw [heat_eq_variance_one_provider T (y - x) hT]
    rfl
  -- Fubini supplies the integrable full-path sections on one environment event.
  filter_upwards [pathWeight_integrable_ae P S b φ ε s T ν x] with ω hi
  have hmap : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => (X, ω)) :=
    measurable_id.prodMk measurable_const
  have hF := hm.comp hmap
  change Measurable (fun X => pathWeight S b φ ε s T X ω) at hF
  have hFi : Integrable (fun w => pathWeight S b φ ε s T
      (PathLaws.brownianSegment T x w) ω) (ν.1 : Measure _) :=
    (integrable_map_measure hF.aestronglyMeasurable
      (PathLaws.measurable_segment T x).aemeasurable).1 hi
  have hd := PathLaws.integral_brownian_endpoint_disintegration_provider
    ν.1 ν.2 1 T (by norm_num) hT x _ hF (by simpa only [hs] using hFi)
  simp only [hs, one_mul] at hd
  have hsections := (gaussianReal_absolutelyContinuous' x (NNReal.coe_pos.mp hT).ne').ae_le hd.1
  -- On a bridge, the terminal initial-data factor is constant.
  have he (y : ℝ) : (fun X => pathWeight S b φ ε s T X ω) =ᵐ[
      (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))]
      (fun X => pathWickWeight b S.W φ ε s T X ω *
        Real.exp (mollifiedHeight φ ε (S.B ω) y)) := by
    have hend : ∀ᵐ X ∂(PathLaws.brownianBridgeLaw hT x y ν.1 :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)),
        X ⟨T, T.2, le_rfl⟩ = y := by
      change ∀ᵐ X ∂(ν.1 : Measure _).map (PathLaws.brownianBridgePath hT x y), _
      apply (ae_map_iff (PathLaws.measurable_brownianBridgePath hT x y).aemeasurable
        (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)).2
      exact ae_of_all _ fun w => PathLaws.brownianBridgePath_end hT x y w
    filter_upwards [hend] with X hX
    simp only [pathWeight, hX]
  have hbr : ∀ᵐ y ∂(volume : Measure ℝ),
      (0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
        bridgePartition b S.W φ ε s T hT ν x y ω < ⊤ ∧
        Integrable (fun X => pathWickWeight b S.W φ ε s T X ω)
          (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _)) ∧
      (∫ X, pathWeight S b φ ε s T X ω
        ∂(PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _)) =
        (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
          Real.exp (mollifiedHeight φ ε (S.B ω) y) := by
    filter_upwards [hsections] with y hy
    let A := Real.exp (mollifiedHeight φ ε (S.B ω) y)
    have hA : A ≠ 0 := (Real.exp_pos _).ne'
    have hw : Integrable (fun X => pathWickWeight b S.W φ ε s T X ω)
        (PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _) := by
      have hh := (hy.congr (he y)).div_const A
      change Integrable (fun X => pathWickWeight b S.W φ ε s T X ω * A / A) _ at hh
      simpa only [mul_div_cancel_right₀ _ hA] using hh
    have hwpos (X) : 0 < pathWickWeight b S.W φ ε s T X ω := (hp X ω).1
    have hwp : 0 < ∫ X, pathWickWeight b S.W φ ε s T X ω
        ∂(PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _) := by
      rw [integral_pos_iff_support_of_nonneg (fun X => (hwpos X).le) hw]
      have hsupp : Function.support (fun X => pathWickWeight b S.W φ ε s T X ω) = univ :=
        Set.eq_univ_of_forall (fun X => (hwpos X).ne')
      rw [hsupp, measure_univ]
      norm_num
    have hz := ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ fun X => (hwpos X).le)
    change ENNReal.ofReal _ = bridgePartition b S.W φ ε s T hT ν x y ω at hz
    have hr : (bridgePartition b S.W φ ε s T hT ν x y ω).toReal =
        ∫ X, pathWickWeight b S.W φ ε s T X ω
          ∂(PathLaws.brownianBridgeLaw hT x y ν.1 : Measure _) := by
      rw [← hz, ENNReal.toReal_ofReal hwp.le]
    refine ⟨⟨by rw [← hz]; exact ENNReal.ofReal_pos.mpr hwp,
      by rw [← hz]; exact ENNReal.ofReal_lt_top, hw⟩, ?_⟩
    rw [integral_congr_ae (he y), integral_mul_const, hr]
  have hout : Integrable (fun y => GreensCDRP.heat T (y - x) *
      (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
        Real.exp (mollifiedHeight φ ε (S.B ω) y)) volume := by
    apply hd.2.1.congr
    filter_upwards [hbr] with y hy
    rw [hy.2, hheat, mul_assoc]
  have hz := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun X => (hp X ω).2.1.le)
  change ENNReal.ofReal _ = mollifiedPartition S b φ ε s T ν x ω at hz
  have hpositive : 0 < ∫ X, pathWeight S b φ ε s T X ω ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun X => (hp X ω).2.1.le) hi]
    have hsupp : Function.support (fun X => pathWeight S b φ ε s T X ω) = univ :=
      Set.eq_univ_of_forall (fun X => (hp X ω).2.1.ne')
    rw [hsupp, measure_univ]
    norm_num
  have hreal : (mollifiedPartition S b φ ε s T ν x ω).toReal =
      ∫ y, GreensCDRP.heat T (y - x) *
        (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
          Real.exp (mollifiedHeight φ ε (S.B ω) y) := by
    rw [← hz, ENNReal.toReal_ofReal hpositive.le]
    rw [← integral_map (PathLaws.measurable_segment T x).aemeasurable hF.aestronglyMeasurable] at hd
    apply hd.2.2.trans
    apply integral_congr_ae
    filter_upwards [hbr] with y hy
    rw [hy.2, hheat, mul_assoc]
  refine ⟨⟨by rw [← hz]; exact ENNReal.ofReal_pos.mpr hpositive,
    by rw [← hz]; exact ENNReal.ofReal_lt_top⟩, hi, hbr.mono (fun _ h => h.1), hout, ?_, hreal⟩
  -- The extended identity follows from the same nonnegative integrable formula.
  rw [← ENNReal.ofReal_toReal (show mollifiedPartition S b φ ε s T ν x ω ≠ ⊤ by
    rw [← hz]; exact ENNReal.ofReal_ne_top), hreal,
    ofReal_integral_eq_lintegral_ofReal hout]
  · apply lintegral_congr_ae
    filter_upwards [hbr] with y hy
    have hn : 0 ≤ GreensCDRP.heat T (y - x) := by
      rw [← hheat]
      exact gaussianPDFReal_nonneg x T y
    rw [ENNReal.ofReal_mul (mul_nonneg hn ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hn, ENNReal.ofReal_toReal hy.1.2.1.ne]
  · exact ae_of_all _ fun y => mul_nonneg
      (mul_nonneg (by rw [← hheat]; exact gaussianPDFReal_nonneg _ _ _) ENNReal.toReal_nonneg)
      (Real.exp_pos _).le

/-- Jensen for the convex function `a ↦ a^(-p)` transfers the inverse power
of `Zε(x)` to the endpoint integral. Finiteness of that integral, including
joint absolute integrability in endpoint and environment, is proved from
K12b and the independent Gaussian initial height, rather than assumed.
All real powers are guarded by the positive finite sections. [BI-4.3]. -/
theorem mollifiedPartition_inverse_jensen_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (hε : ε.1 ≤ 1) (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ν : StandardWienerLaw) (p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun a : ℝ × Ω => GreensCDRP.heat T (a.1 - x) *
      ((bridgePartition b S.W φ ε s T hT ν x a.1 a.2).toReal *
        Real.exp (mollifiedHeight φ ε (S.B a.2) a.1)) ^ (-p))
      ((volume : Measure ℝ).prod P) ∧
    ∀ᵐ ω ∂P,
      ω ∈ polymerDomain S b φ ε s T ν x ∧
      (∀ᵐ y ∂(volume : Measure ℝ),
        0 < bridgePartition b S.W φ ε s T hT ν x y ω ∧
        bridgePartition b S.W φ ε s T hT ν x y ω < ⊤) ∧
      Integrable (fun y => GreensCDRP.heat T (y - x) *
        ((bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
          Real.exp (mollifiedHeight φ ε (S.B ω) y)) ^ (-p))
        (volume : Measure ℝ) ∧
      (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p) ≤
        ∫ y, GreensCDRP.heat T (y - x) *
          ((bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
            Real.exp (mollifiedHeight φ ε (S.B ω) y)) ^ (-p) := by
  classical
  let F := fun a : ℝ × Ω => GreensCDRP.heat T (a.1 - x) *
    ((bridgePartition b S.W φ ε s T hT ν x a.1 a.2).toReal *
      Real.exp (mollifiedHeight φ ε (S.B a.2) a.1)) ^ (-p)
  have hheat (y : ℝ) : GreensCDRP.heat T (y - x) = gaussianPDFReal x T y := by
    rw [heat_eq_variance_one_provider T (y - x) hT]; rfl
  have hn (y : ℝ) : 0 ≤ GreensCDRP.heat T (y - x) := by
    rw [hheat]; exact gaussianPDFReal_nonneg _ _ _
  have hmz := bridgePartition_joint_measurable S.W S.white_noise.1 b φ ε s T hT ν
  have hmap : Measurable (fun a : ℝ × Ω => ((x, a.1), a.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hmz' := hmz.comp hmap
  have hBm : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  have hmh := (mollifiedHeight_joint_measurable φ ε).comp
    ((hBm.comp measurable_snd).prodMk measurable_fst)
  have hmk : Measurable (fun y => GreensCDRP.heat T (y - x)) := by
    simp_rw [hheat]; exact measurable_gaussianPDFReal x T
  have hmF : Measurable F := (hmk.comp measurable_fst).mul
    ((hmz'.ennreal_toReal.mul hmh.exp).pow_const (-p))
  have hFnonneg (a) : 0 ≤ F a := mul_nonneg (hn a.1)
    (Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) _)
  -- K12B, independence and the initial Gaussian moment give joint absolute integrability.
  obtain ⟨C, _, hbudget⟩ := bridge_uniform_inverse_moments_provider φ T hT p hp
  have hbound := (hbudget Ω ι P S.W S.white_noise b ε hε s ν).2
  have hweighted (y : ℝ) := bridge_inverse_initial_weighted_moment
    P S b φ ε hε s T hT ν p hp x y C (hbound x y).2
  have hj : Integrable F ((volume : Measure ℝ).prod P) := by
    apply (integrable_prod_iff hmF.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun y => (hweighted y).1, ?_⟩
    apply (((heat_initial_inverse_envelope_provider T hT p hp).2.2 x).1.const_mul C).mono'
      hmF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => norm_nonneg (F (y, ω))))]
    simp_rw [Real.norm_of_nonneg (hFnonneg (y, _))]
    exact (hweighted y).2
  refine ⟨hj, ?_⟩
  filter_upwards [mollifiedPartition_bridge_disintegration_provider P S b φ ε hε s T hT ν x,
    hj.prod_left_ae] with ω hd hi
  refine ⟨hd.1, hd.2.2.1.mono (fun _ h => ⟨h.1, h.2.1⟩), hi, ?_⟩
  let g := fun y => (bridgePartition b S.W φ ε s T hT ν x y ω).toReal *
    Real.exp (mollifiedHeight φ ε (S.B ω) y)
  have hT0 : T ≠ 0 := (NNReal.coe_pos.mp hT).ne'
  have hg : Integrable g (gaussianReal x T) := by
    rw [gaussianReal_of_var_ne_zero x hT0]
    apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF x T)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).2
    simpa only [toReal_gaussianPDF, smul_eq_mul, ← hheat, mul_assoc] using hd.2.2.2.1
  have hgi : Integrable (fun y => g y ^ (-p)) (gaussianReal x T) := by
    rw [gaussianReal_of_var_ne_zero x hT0]
    apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF x T)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).2
    simpa only [toReal_gaussianPDF, smul_eq_mul, ← hheat] using hi
  have hmean : (∫ y, g y ∂gaussianReal x T) =
      (mollifiedPartition S b φ ε s T ν x ω).toReal := by
    rw [integral_gaussianReal_eq_integral_smul hT0]
    simpa only [g, smul_eq_mul, ← hheat, mul_assoc] using hd.2.2.2.2.2.symm
  have hpos : ∀ᵐ y ∂gaussianReal x T, 0 < g y := by
    apply (gaussianReal_absolutelyContinuous x hT0).ae_le
    filter_upwards [hd.2.2.1] with y hy
    exact mul_pos (ENNReal.toReal_pos hy.1.ne' hy.2.1.ne) (Real.exp_pos _)
  have hJ := SuperpositionInverseAux.inverse_jensen (gaussianReal x T) g p hp hg hpos
    (by rw [hmean]; exact ENNReal.toReal_pos hd.1.1.ne' hd.1.2.ne) hgi
  rw [hmean, integral_gaussianReal_eq_integral_smul hT0] at hJ
  simpa only [g, smul_eq_mul, ← hheat] using hJ

/-- The Brownian-data partition has inverse moments uniformly in the matched
regularization: `E Zε(x)^(-p) ≤ C exp(p²|x|/2)`. The constant depends only on
`T,p,φ`. Endpoint disintegration, Jensen, independence, K12b's bridge bound
and the Gaussian endpoint envelope prove it. K13 takes `p = 4`; K15b uses
the arbitrary positive order and the resulting bounds on compact sets of
starts. Measurability and the positive finite domain are supplied here,
without an extra moment or positivity premise. [BI-4.3]. -/
theorem mollifiedPartition_uniform_inverse_moments_provider
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ (s : ℝ) (ν : StandardWienerLaw),
      Measurable (fun a : ℝ × Ω => mollifiedPartition S b φ ε s T ν a.1 a.2) ∧
      ∀ x : ℝ,
        (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
        Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p)) P ∧
        (∫ ω, (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p) ∂P) ≤
          C * Real.exp (p ^ 2 * |x| / 2) := by
  obtain ⟨C, hC, hbudget⟩ := bridge_uniform_inverse_moments_provider φ T hT p hp
  let A := ∫ z : ℝ, Real.exp (p ^ 2 * |z| / 2) ∂gaussianReal 0 T
  have hA : 0 < A := (heat_initial_inverse_envelope_provider T hT p hp).2.1
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro Ω ι _ _ P _ _ S b ε hε s ν
  have hm := mollifiedPartition_joint_measurable P S b φ ε s T ν
  refine ⟨hm, ?_⟩
  intro x
  have hJ := mollifiedPartition_inverse_jensen_provider P S b φ ε hε s T hT ν p hp x
  let F := fun a : ℝ × Ω => GreensCDRP.heat T (a.1 - x) *
    ((bridgePartition b S.W φ ε s T hT ν x a.1 a.2).toReal *
      Real.exp (mollifiedHeight φ ε (S.B a.2) a.1)) ^ (-p)
  have hi : Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ (-p)) P := by
    have hsec : Measurable (fun ω => mollifiedPartition S b φ ε s T ν x ω) :=
      hm.comp (measurable_const.prodMk measurable_id)
    apply hJ.1.integral_prod_right.mono' (hsec.ennreal_toReal.pow_const (-p)).aestronglyMeasurable
    filter_upwards [hJ.2] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact hω.2.2.2
  refine ⟨hJ.2.mono (fun _ h => h.1), hi, ?_⟩
  have hbound := (hbudget Ω ι P S.W S.white_noise b ε hε s ν).2
  have hweighted (y : ℝ) := bridge_inverse_initial_weighted_moment
    P S b φ ε hε s T hT ν p hp x y C (hbound x y).2
  -- Integrate Jensen, swap the jointly integrable endpoint/environment integrals,
  -- and absorb the centered Gaussian envelope in the one uniform constant.
  calc
    _ ≤ ∫ ω, ∫ y, F (y, ω) ∂(volume : Measure ℝ) ∂P :=
      integral_mono_ae hi hJ.1.integral_prod_right (hJ.2.mono (fun _ h => h.2.2.2))
    _ = ∫ y, ∫ ω, F (y, ω) ∂P ∂(volume : Measure ℝ) :=
      (integral_integral_swap hJ.1).symm
    _ ≤ ∫ y, C * (GreensCDRP.heat T (y - x) * Real.exp (p ^ 2 * |y| / 2)) :=
      integral_mono hJ.1.integral_prod_left
        (((heat_initial_inverse_envelope_provider T hT p hp).2.2 x).1.const_mul C) (fun y => (hweighted y).2)
    _ = C * ∫ y, GreensCDRP.heat T (y - x) * Real.exp (p ^ 2 * |y| / 2) := integral_const_mul _ _
    _ ≤ C * (Real.exp (p ^ 2 * |x| / 2) * A) :=
      mul_le_mul_of_nonneg_left ((heat_initial_inverse_envelope_provider T hT p hp).2.2 x).2 hC.le
    _ = C * A * Real.exp (p ^ 2 * |x| / 2) := by ring

end KPZInvariance
