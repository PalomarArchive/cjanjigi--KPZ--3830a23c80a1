module

public import PathLaws.Brownian.FeynmanKacRegularity.Duhamel
public import PathLaws.Brownian.HeatConvolution
public import PathLaws.Brownian.FeynmanKacRegularity.GaussianIntegration
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The spatial derivative of the Feynman–Kac Duhamel identity

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable local instance duhamelDerivativeSecondDerivativeNormedAddCommGroup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance duhamelDerivativeSecondDerivativeNormedSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

private theorem feynmanKac_terminal_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) :
    ∃ C a : ℝ, 0 < C ∧ 0 ≤ a ∧ ∀ z : EuclideanSpace ℝ ι,
      ‖Real.exp (D.terminalLog z)‖ +
        ‖fderiv ℝ (fun y => Real.exp (D.terminalLog y)) z‖ ≤ C * Real.exp (a * ‖z‖) := by
  obtain ⟨C, a, hC, ha, hg⟩ := feynmanKac_norm_growth D hB
  refine ⟨(1 + D.derivativeBound) * C, a, by positivity, ha, ?_⟩
  intro z
  have hd : fderiv ℝ (fun y => Real.exp (D.terminalLog y)) z =
      Real.exp (D.terminalLog z) • fderiv ℝ D.terminalLog z :=
    ((D.terminalLog_smooth.differentiable (by norm_num) z).hasFDerivAt.exp).fderiv
  have hv : Real.exp (D.terminalLog z) ≤ C * Real.exp (a * ‖z‖) := by
    rw [← feynmanKac_initial_value D hB z]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hg 0 T.2 z)))
  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (D.terminalLog z) + Real.exp (D.terminalLog z) * D.derivativeBound :=
      add_le_add_right (mul_le_mul_of_nonneg_left (D.terminalLog_fderiv_bound z) (Real.exp_nonneg _)) _
    _ = Real.exp (D.terminalLog z) * (1 + D.derivativeBound) := by ring
    _ ≤ (C * Real.exp (a * ‖z‖)) * (1 + D.derivativeBound) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

private theorem terminal_heat_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) (i : ι) :
    Integrable (fun z => Real.exp (D.terminalLog (x + z)) *
      fderiv ℝ D.terminalLog (x + z) (EuclideanSpace.single i 1))
      (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    HasDerivAt (fun t : ℝ => ∫ z, Real.exp (D.terminalLog
      (x + t • EuclideanSpace.single i 1 + z))
      ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ)))
      (∫ z, Real.exp (D.terminalLog (x + z)) *
        fderiv ℝ D.terminalLog (x + z) (EuclideanSpace.single i 1)
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) 0 := by
  let := hB.probability
  let E := fun z : EuclideanSpace ℝ ι => Real.exp (D.terminalLog z)
  let e := EuclideanSpace.single i (1 : ℝ)
  have hEcd : ContDiff ℝ 2 E := D.terminalLog_smooth.exp
  have hEc : Continuous (fun p : Iic q × EuclideanSpace ℝ ι => E p.2) :=
    hEcd.continuous.comp continuous_snd
  have hEdc : Continuous (fun p : Iic q × EuclideanSpace ℝ ι => fderiv ℝ E p.2) :=
    (hEcd.continuous_fderiv (by norm_num)).comp continuous_snd
  obtain ⟨C, a, hC, ha, hbE⟩ := feynmanKac_terminal_test_bound D hB
  have hparam (y) := FeynmanKacRegularityAux.brownian_family_hasFDerivAt
    (hB.restrict_provider hq) (Measure.dirac (⟨q, le_rfl⟩ : Iic q)) (fun _ => E)
    hEc (fun _ => hEcd.of_le (by norm_num)) hEdc C a hC.le ha (fun _ z => hbE z) y
  have hdir (z) : ‖fderiv ℝ E z e‖ ≤ C * Real.exp (a * ‖z‖) := by
    have he : ‖e‖ = 1 := by simp only [e, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    exact ((fderiv ℝ E z).le_opNorm e).trans (by
      rw [he, mul_one]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hbE z))
  have hdi := (FeynmanKacRegularityAux.integrable_brownian_family (hB.restrict_provider hq)
    (fun p : Iic q × EuclideanSpace ℝ ι => fderiv ℝ E p.2 e)
    (hEdc.clm_apply continuous_const) C a hC.le ha (fun _ z => hdir z) x).1 ⟨q, le_rfl⟩
  have hDE (z) : fderiv ℝ E z e = E z * fderiv ℝ D.terminalLog z e := by
    exact congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ => L e)
      ((D.terminalLog_smooth.differentiable (by norm_num) z).hasFDerivAt.exp).fderiv
  have hG := brownian_gaussian_integral hB q hq (fun z => fderiv ℝ E (x + z) e)
    (((hEcd.continuous_fderiv (by norm_num)).comp
      (continuous_const.add continuous_id)).clm_apply continuous_const) hdi
  have hval (y) : (∫ p : Iic q × (ι → C(ℝ≥0, ℝ)), E (y + brownianVectorEval p.1.1 p.2)
      ∂(Measure.dirac (⟨q, le_rfl⟩ : Iic q)).prod μ) =
      ∫ z, E (y + z) ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ)) := by
    rw [integral_prod _ (hparam y).1, integral_dirac]
    exact (brownian_gaussian_integral hB q hq (fun z => E (y + z))
      (hEcd.continuous.comp (continuous_const.add continuous_id))
      (by simpa only [ae_dirac_eq, Filter.eventually_pure] using (hparam y).1.prod_right_ae)).2
  have hprod : Integrable (fun p : Iic q × (ι → C(ℝ≥0, ℝ)) =>
      fderiv ℝ E (x + brownianVectorEval p.1.1 p.2) e)
      ((Measure.dirac (⟨q, le_rfl⟩ : Iic q)).prod μ) := by
    convert! (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp (hparam x).2.1 using 1
  have happly : (∫ p : Iic q × (ι → C(ℝ≥0, ℝ)),
      fderiv ℝ E (x + brownianVectorEval p.1.1 p.2)
      ∂(Measure.dirac (⟨q, le_rfl⟩ : Iic q)).prod μ) e =
      ∫ z, E (x + z) * fderiv ℝ D.terminalLog (x + z) e
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ)) := by
    rw [ContinuousLinearMap.integral_apply (hparam x).2.1,
      integral_prod _ hprod, integral_dirac, hG.2]
    exact integral_congr_ae (ae_of_all _ fun z => hDE _)
  have hd := (hparam x).2.2.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x) (by simp only [id_eq, zero_smul, add_zero])
  simp only [one_smul, happly] at hd
  refine ⟨hG.1.congr (ae_of_all _ fun z => hDE _), ?_⟩
  convert! hd using 1
  funext t
  exact (hval _).symm

private theorem integrable_inv_sqrt_time (q : ℝ≥0) :
    Integrable (fun v : Iic q => 1 / Real.sqrt (v.1 : ℝ)) (occupationTimeMeasure q) := by
  have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (q : ℝ))
    (by norm_num : -1 < -(1 / 2 : ℝ))
  have hi : IntervalIntegrable (fun v : ℝ => 1 / Real.sqrt v) volume 0 q :=
    hr.congr fun v hv => by
      rw [uIoc_of_le (show (0 : ℝ) ≤ (q : ℝ) from q.2)] at hv
      rw [Real.rpow_neg hv.1.le, ← Real.sqrt_eq_rpow, one_div]
  have hp : MeasurePreserving (fun v : Iic q => (v.1 : ℝ)) (occupationTimeMeasure q)
      (volume.restrict (Icc 0 (q : ℝ))) :=
    ⟨by fun_prop, OccupationExponential.map_occupationTimeMeasure q⟩
  exact hp.integrable_comp_of_integrable ((integrableOn_Icc_iff_integrableOn_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ (q : ℝ) from q.2)).mp hi))

/-- Differentiated Duhamel identity, moving the free derivative to the terminal
reward and the potential derivative to the Gaussian kernel. The kernel term
only uses strictly positive heat times. This is the starting formula for both
the logarithmic and sharpened estimates in [BI-4.6]. -/
theorem feynmanKac_duhamel_fderiv_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) (i : ι) :
    (∀ r : ℝ≥0, r ≤ q → ∀ y, feynmanKac μ D r y ≠ ∞) ∧
    Integrable (fun z => Real.exp (D.terminalLog (x + z)) *
      fderiv ℝ D.terminalLog (x + z) (EuclideanSpace.basisFun ι ℝ i))
      (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    (∀ v : Iic q, 0 < v.1 → Integrable (fun z : EuclideanSpace ℝ ι =>
      (z i / (v.1 : ℝ)) * D.potential (x + z) *
        (feynmanKac μ D (q - v.1) (x + z)).toReal)
      (multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))) ∧
    Integrable (fun v : Iic q => ∫ z : EuclideanSpace ℝ ι,
      (z i / (v.1 : ℝ)) * D.potential (x + z) *
        (feynmanKac μ D (q - v.1) (x + z)).toReal
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
      ((occupationTimeMeasure q).restrict {v : Iic q | 0 < v.1}) ∧
    fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x (EuclideanSpace.basisFun ι ℝ i) =
      (∫ z, Real.exp (D.terminalLog (x + z)) *
        fderiv ℝ D.terminalLog (x + z) (EuclideanSpace.basisFun ι ℝ i)
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) +
      ∫ v : Iic q in {v | 0 < v.1}, (∫ z : EuclideanSpace ℝ ι,
        (z i / (v.1 : ℝ)) * D.potential (x + z) *
          (feynmanKac μ D (q - v.1) (x + z)).toReal
          ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
        ∂occupationTimeMeasure q := by
  let := hB.probability
  simp only [EuclideanSpace.basisFun_apply]
  let Φ := fun (v : Iic q) (z : EuclideanSpace ℝ ι) =>
    D.potential z * (feynmanKac μ D (q - v.1) z).toReal
  let e := EuclideanSpace.single i (1 : ℝ)
  let ν := (occupationTimeMeasure q).restrict {v : Iic q | 0 < v.1}
  have hpositive : ∀ᵐ v ∂occupationTimeMeasure q, 0 < v.1 := by
    filter_upwards [(occupationTimeMeasure q).ae_ne (⟨0, q.2⟩ : Iic q)] with v hv
    exact pos_iff_ne_zero.mpr (fun hz => hv (Subtype.ext hz))
  have hrestrict : ν = occupationTimeMeasure q := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact hpositive
  have hpos : ∀ᵐ v ∂ν, 0 < v.1 := by rw [hrestrict]; exact hpositive
  -- The potential times the remaining-time expectation has a common value envelope.
  have hm : Continuous (fun p : Iic q × EuclideanSpace ℝ ι =>
      ((⟨q - p.1.1, tsub_le_self.trans hq⟩ : Iic T), p.2)) :=
    ((continuous_const.sub continuous_fst.subtype_val).subtype_mk _).prodMk continuous_snd
  have hcV : Continuous (fun p : Iic q × EuclideanSpace ℝ ι => D.potential p.2) :=
    D.potential.continuous.comp continuous_snd
  have hcH := (feynmanKac_jet_continuity D hB).1.comp hm
  have hcΦ : Continuous (fun p : Iic q × EuclideanSpace ℝ ι => Φ p.1 p.2) :=
    hcV.mul hcH
  obtain ⟨C, a, hC, ha, hg⟩ := feynmanKac_norm_growth D hB
  let B := (D.derivativeBound : ℝ) * C
  have hBnonneg : 0 ≤ B := mul_nonneg D.derivativeBound.2 hC.le
  have hbΦ (v : Iic q) (z) : ‖Φ v z‖ ≤ B * Real.exp (a * ‖z‖) := by
    have hval : ‖(feynmanKac μ D (q - v.1) z).toReal‖ ≤ C * Real.exp (a * ‖z‖) := by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans
        ((le_add_of_nonneg_right (norm_nonneg _)).trans
          (hg (q - v.1) (tsub_le_self.trans hq) z))
    dsimp only [Φ]
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul (D.potential_bound z) hval (norm_nonneg _) D.derivativeBound.2).trans_eq
      (mul_assoc _ _ _).symm
  have hcsection (v : Iic q) : Continuous (Φ v) := hcΦ.comp (continuous_const.prodMk continuous_id)
  have hsection (y) (v : Iic q) : Integrable (fun z => Φ v (y + z))
      (multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ))) :=
    (feynmanKac_duhamel_provider μ ℱ T D hB q hq y).2.2.1 v
  -- First differentiate each positive-time convolution on its kernel.
  have hkernel (y) (v : Iic q) (hv : 0 < v.1) :=
    HeatConvolution.hasDerivAt_integral v.1 hv (Φ v) (hcsection v)
      B a hBnonneg ha (hbΦ v) y i
  obtain ⟨K, hK, hbound⟩ := HeatConvolution.integral_coordinate_bound (ι := ι)
    a ((T : ℝ) + 1) ha (by positivity)
  let F := fun (t : ℝ) (v : Iic q) => ∫ z, Φ v (x + t • e + z)
    ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ))
  let F' := fun (t : ℝ) (v : Iic q) => ∫ z : EuclideanSpace ℝ ι,
    (z i / (v.1 : ℝ)) * Φ v (x + t • e + z)
    ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ))
  have hmeas (g : Iic q × EuclideanSpace ℝ ι → ℝ) (hgm : Measurable g)
      (hgi : ∀ v : Iic q, 0 < v.1 → Integrable (fun z => g (v, z))
        (multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))) :
      AEStronglyMeasurable (fun v => ∫ z, g (v, z)
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ))) ν := by
    have hmden : StronglyMeasurable (fun p : Iic q × (ι → ℝ) =>
        (∏ j, gaussianPDFReal 0 p.1.1 (p.2 j)) * g (p.1, WithLp.toLp 2 p.2)) := by
      apply Measurable.stronglyMeasurable
      apply Measurable.mul
      · exact Finset.measurable_prod _ fun j _ => measurable_uncurry_gaussianPDFReal.comp
          (measurable_const.prodMk (measurable_fst.subtype_val.prodMk ((measurable_pi_apply j).comp measurable_snd)))
      · exact hgm.comp (measurable_fst.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd))
    apply (hmden.integral_prod_right' (ν := (volume : Measure (ι → ℝ)))).aestronglyMeasurable.congr
    filter_upwards [hpos] with v hv
    exact (HeatConvolution.integral_eq_density v.1 hv (fun z => g (v, z)) (hgi v hv)).2.symm
  have hFmeas (t : ℝ) : AEStronglyMeasurable (F t) ν :=
    hmeas (fun p => Φ p.1 (x + t • e + p.2))
      (hcΦ.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).measurable
      (fun v _ => hsection _ v)
  have hF'meas : AEStronglyMeasurable (F' 0) ν := by
    apply hmeas (fun p => (p.2 i / (p.1.1 : ℝ)) * Φ p.1 (x + (0 : ℝ) • e + p.2))
    · exact ((((PiLp.continuous_apply (p := 2) (β := fun _ : ι => ℝ) i).measurable.comp measurable_snd).div measurable_fst.subtype_val.coe_nnreal_real)).mul
        (hcΦ.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).measurable
    · intro v hv
      simpa only [zero_smul, add_zero] using (hkernel x v hv).2.1
  have hFint : Integrable (F 0) ν := by
    rw [hrestrict]
    simpa only [F, Φ, zero_smul, add_zero] using
      (feynmanKac_duhamel_provider μ ℱ T D hB q hq x).2.2.2.1
  let M := B * Real.exp (a * (‖x‖ + 1)) * K
  have hmajor : Integrable (fun v : Iic q => M / Real.sqrt (v.1 : ℝ)) ν := by
    convert! ((integrable_inv_sqrt_time q).const_mul M).restrict using 1
    funext v
    ring
  have hlocalbound : ∀ᵐ v ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F' t v‖ ≤ M / Real.sqrt (v.1 : ℝ) := by
    filter_upwards [hpos] with v hv t ht
    have ht' : |t| ≤ 1 := by
      simpa only [Real.dist_eq, sub_zero] using (Metric.mem_ball.mp ht).le
    have he : ‖e‖ = 1 := by simp only [e, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    have hy : ‖x + t • e‖ ≤ ‖x‖ + 1 := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact add_le_add_right ht' _
    apply (hbound v.1 hv (show (v.1 : ℝ) ≤ (T : ℝ) + 1 from (show (v.1 : ℝ) ≤ (T : ℝ) from v.2.trans hq).trans
      (le_add_of_nonneg_right zero_le_one))
      (Φ v) (hcsection v) B hBnonneg (hbΦ v) (x + t • e) i).2.trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy ha)) hBnonneg) hK.le
  have hdiff : ∀ᵐ v ∂ν, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s => F s v) (F' t v) t := by
    filter_upwards [hpos] with v hv t _
    have hd := (hkernel (x + t • e) v hv).2.2.comp_of_eq t ((hasDerivAt_id t).sub_const t)
      (by simp only [id_eq, sub_self])
    simp only [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro s
    change (∫ z, Φ v (x + s • e + z) ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ))) =
      ∫ z, Φ v (x + t • e + (s - t) • e + z)
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ))
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    apply congrArg (Φ v)
    module
  -- The locally uniform v⁻¹ᐟ² envelope now permits the outer time derivative.
  obtain ⟨houterK, houterD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall hFmeas) hFint hF'meas hlocalbound hmajor hdiff
  -- The free term retains the derivative on the terminal reward, including q = 0.
  obtain ⟨hterminal, hterminalD⟩ := terminal_heat_hasDerivAt D hB q hq x i
  have hsum := hterminalD.add houterD
  have hfun (t : ℝ) : (feynmanKac μ D q (x + t • e)).toReal =
      (∫ z, Real.exp (D.terminalLog (x + t • e + z))
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) + ∫ v, F t v ∂ν := by
    rw [hrestrict]
    exact (feynmanKac_duhamel_provider μ ℱ T D hB q hq _).2.2.2.2
  have hsum' := hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)
  have hH := ((feynmanKac_spatial_derivatives_provider μ ℱ T D hB q hq x e e).2.1.differentiable
    (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x) (by simp only [id_eq, zero_smul, add_zero])
  simp only [one_smul] at hH
  constructor
  · exact fun r hr y => (feynmanKac_integrable_pos_provider μ ℱ T D hB r (hr.trans hq) y).2.2.2.1
  constructor
  · exact hterminal
  constructor
  · intro v hv
    exact (hkernel x v hv).2.1.congr (ae_of_all _ fun z => by dsimp only [Φ]; ring)
  constructor
  · exact houterK.congr (ae_of_all _ fun v => by
      dsimp only [F', Φ]
      simp only [zero_smul, add_zero]
      apply integral_congr_ae (ae_of_all _ fun z => by ring))
  · exact hH.unique hsum' |>.trans (congrArg₂ (· + ·) rfl (integral_congr_ae (ae_of_all _ fun v => by
      dsimp only [F', Φ]
      simp only [zero_smul, add_zero]
      apply integral_congr_ae (ae_of_all _ fun z => by ring))))

end PathLaws
