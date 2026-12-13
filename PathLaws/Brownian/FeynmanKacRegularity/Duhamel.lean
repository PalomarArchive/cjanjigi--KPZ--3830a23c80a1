module

public import PathLaws.Brownian.FeynmanKacRegularity.Continuity
public import PathLaws.Brownian.FeynmanKacRegularity.SpatialGrowth
public import PathLaws.Brownian.FeynmanKacRegularity.Markov
public import PathLaws.Brownian.FeynmanKacRegularity.SuffixExponential
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# The Feynman–Kac Duhamel identity

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable local instance duhamelSecondDerivativeNormedAddCommGroup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance duhamelSecondDerivativeNormedSpace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

namespace FeynmanKacRegularityInternal

/-- The suffix-exponential identity and conditioning on the Brownian past give
the Duhamel identity in literal Brownian form; [BI-4.6]. -/
theorem feynmanKac_brownian_duhamel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (fun w => Real.exp (D.terminalLog (x + brownianVectorEval q w))) μ ∧
    (∀ v : Iic q, Integrable (fun w => D.potential (x + brownianVectorEval v.1 w) *
      (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal) μ) ∧
    Integrable (fun v : Iic q => ∫ w, D.potential (x + brownianVectorEval v.1 w) *
      (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal ∂μ) (occupationTimeMeasure q) ∧
    (feynmanKac μ D q x).toReal =
      (∫ w, Real.exp (D.terminalLog (x + brownianVectorEval q w)) ∂μ) +
      ∫ v : Iic q, (∫ w, D.potential (x + brownianVectorEval v.1 w) *
        (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal ∂μ) ∂occupationTimeMeasure q := by
  let := hB.probability
  have hBq := hB.restrict_provider hq
  -- The spatial growth envelope verifies all expectation integrability claims.
  obtain ⟨C, a, hC, ha, hg⟩ := feynmanKac_norm_growth D hB
  have hval (r : ℝ≥0) (hr : r ≤ T) (z) : ‖(feynmanKac μ D r z).toReal‖ ≤ C * Real.exp (a * ‖z‖) := by
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hg r hr z))
  let Φ := fun p : Iic q × EuclideanSpace ℝ ι => D.potential p.2 * (feynmanKac μ D (q - p.1.1) p.2).toReal
  have hm : Continuous (fun p : Iic q × EuclideanSpace ℝ ι =>
      ((⟨q - p.1.1, tsub_le_self.trans hq⟩ : Iic T), p.2)) :=
    ((continuous_const.sub continuous_fst.subtype_val).subtype_mk _).prodMk continuous_snd
  have hcV : Continuous (fun p : Iic q × EuclideanSpace ℝ ι => D.potential p.2) :=
    D.potential.continuous.comp continuous_snd
  have hcTilt := (feynmanKac_jet_continuity D hB).1.comp hm
  have hcΦ := hcV.mul hcTilt
  have hbΦ (v : Iic q) (z) : ‖Φ (v, z)‖ ≤ (D.derivativeBound * C) * Real.exp (a * ‖z‖) := by
    dsimp only [Φ]
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul (D.potential_bound z) (hval (q - v.1) (tsub_le_self.trans hq) z)
      (norm_nonneg _) D.derivativeBound.2).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨hsections, _, houter⟩ := FeynmanKacRegularityAux.integrable_brownian_family hBq Φ hcΦ
    (D.derivativeBound * C) a (mul_nonneg D.derivativeBound.2 hC.le) ha hbΦ x
  have hcE : Continuous (fun p : Iic q × EuclideanSpace ℝ ι => Real.exp (D.terminalLog p.2)) :=
    Real.continuous_exp.comp (D.terminalLog.continuous.comp continuous_snd)
  have hbE (_v : Iic q) (z) : ‖Real.exp (D.terminalLog z)‖ ≤ C * Real.exp (a * ‖z‖) := by
    rw [← feynmanKac_initial_value D hB z]
    exact hval 0 T.2 z
  have hterminal := (FeynmanKacRegularityAux.integrable_brownian_family hBq
    (fun p : Iic q × EuclideanSpace ℝ ι => Real.exp (D.terminalLog p.2)) hcE C a hC.le ha hbE x).1 ⟨q, le_rfl⟩
  refine ⟨hterminal, hsections, houter, ?_⟩
  -- Differentiate the pathwise suffix exponential, written using its prefix.
  let φ (w : ι → C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
    ⟨fun u => D.potential (x + brownianVectorEval u w),
      D.potential.continuous.comp (continuous_const.add
        (continuous_vector_eval.comp (continuous_id.prodMk continuous_const)))⟩
  let A (s : ℝ≥0) (w : ι → C(ℝ≥0, ℝ)) :=
    ∫ u : Iic s, φ w u.1 ∂occupationTimeMeasure s
  let W := feynmanKacWeight D q x
  let F := fun p : Iic q × (ι → C(ℝ≥0, ℝ)) =>
    φ p.2 p.1.1 * Real.exp (-A p.1.1 p.2) * W p.2
  have hWi : Integrable W μ := (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).1
  have hφc : Continuous (fun p : (ι → C(ℝ≥0, ℝ)) × ℝ≥0 => φ p.1 p.2) :=
    D.potential.continuous.comp (continuous_const.add
      (continuous_vector_eval.comp (continuous_snd.prodMk continuous_fst)))
  have hAc : Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => A p.1 p.2) := by
    convert! FeynmanKacRegularityAux.continuous_time_integral id continuous_id φ hφc using 1
  have hWc : Continuous W := by
    exact Real.continuous_exp.comp
      ((hAc.comp (continuous_const.prodMk continuous_id)).add
        (D.terminalLog.continuous.comp (continuous_const.add
          (continuous_vector_eval.comp (continuous_const.prodMk continuous_id)))))
  have hFc : Continuous F :=
    ((hφc.comp (continuous_snd.prodMk continuous_fst.subtype_val)).mul
      (Real.continuous_exp.comp (hAc.comp
        (continuous_fst.subtype_val.prodMk continuous_snd)).neg)).mul
      (hWc.comp continuous_snd)
  have hprefix (s : ℝ≥0) (hs : s ≤ q) (w) : ‖A s w‖ ≤ (q : ℝ) * D.derivativeBound := by
    calc
      _ ≤ ∫ _u : Iic s, (D.derivativeBound : ℝ) ∂occupationTimeMeasure s :=
        norm_integral_le_of_norm_le (integrable_const (D.derivativeBound : ℝ))
          (Filter.Eventually.of_forall fun u => D.potential_bound _)
      _ = (s : ℝ) * D.derivativeBound := by
        rw [integral_const, FeynmanKacRegularityAux.occupationTimeMeasure_real_univ, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ q from hs) D.derivativeBound.2
  let K : ℝ := D.derivativeBound * Real.exp ((q : ℝ) * D.derivativeBound)
  have hkbound (v : Iic q) (w) : ‖φ w v.1 * Real.exp (-A v.1 w)‖ ≤ K := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul (D.potential_bound _) _ (Real.exp_nonneg _) D.derivativeBound.2
    apply Real.exp_le_exp.mpr
    exact (neg_le_abs (A v.1 w)).trans (by simpa only [Real.norm_eq_abs] using hprefix v.1 v.2 w)
  have hbound (v : Iic q) (w) : ‖F (v, w)‖ ≤ K * W w := by
    change ‖(φ w v.1 * Real.exp (-A v.1 w)) * W w‖ ≤ _
    have hWnorm : ‖W w‖ = W w := by
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < W w from Real.exp_pos _)]
    rw [norm_mul, hWnorm]
    exact mul_le_mul_of_nonneg_right (hkbound v w) (Real.exp_nonneg _)
  -- The bounded potential and integrable full weight justify Fubini.
  have hi : Integrable F ((occupationTimeMeasure q).prod μ) :=
    ((hWi.const_mul K).comp_snd (occupationTimeMeasure q)).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound p.1 p.2)
  have hpath (w) : W w = Real.exp (D.terminalLog (x + brownianVectorEval q w)) +
      ∫ v : Iic q, F (v, w) ∂occupationTimeMeasure q :=
    (FeynmanKacRegularityAux.exp_integral_suffix_identity (φ w) q
      (D.terminalLog (x + brownianVectorEval q w))).2.2
  -- Conditioning removes the inverse prefix factor and leaves the future expectation.
  have hsection (v : Iic q) : (∫ w, F (v, w) ∂μ) =
      ∫ w, D.potential (x + brownianVectorEval v.1 w) *
        (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal ∂μ := by
    let k := fun w => φ w v.1 * Real.exp (-A v.1 w)
    have hpast : Measurable[ℱ v.1] (FeynmanKacRegularityAux.vectorPathOn (ι := ι) v.1) := by
      let : MeasurableSpace (ι → C(ℝ≥0, ℝ)) := ℱ v.1
      exact ContinuousMap.measurable_iff_eval.2 fun u =>
        (hB.adapted ⟨u.1, u.2.trans (v.2.trans hq)⟩).mono (ℱ.mono u.2) le_rfl
    have hAm : Measurable[ℱ v.1] (A v.1) :=
      (FeynmanKacRegularityAux.measurable_continuousPathIntegral D.potential v.1 x).comp hpast
    have hkm : Measurable[ℱ v.1] k :=
      (D.potential.continuous.measurable.comp
        (measurable_const.add (hB.adapted ⟨v.1, v.2.trans hq⟩))).mul hAm.neg.exp
    have his : Integrable (k * W) μ :=
      (hWi.const_mul K).mono'
        (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w => hbound v w)
    have hce := condExp_mul_of_stronglyMeasurable_left hkm.stronglyMeasurable his hWi
    have hcond := (feynmanKac_condExp_provider μ ℱ q D hBq v.1 v.2 x).2.2.2.2
    have he : μ[(fun w => F (v, w)) | ℱ v.1] =ᵐ[μ] fun w =>
        D.potential (x + brownianVectorEval v.1 w) *
          (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal := by
      filter_upwards [hce, hcond] with w hw hc
      change μ[k * W | ℱ v.1] w = _
      change μ[W | ℱ v.1] w = Real.exp (A v.1 w) *
        (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal at hc
      rw [hw]
      change k w * μ[W | ℱ v.1] w = _
      rw [hc]
      change (φ w v.1 * Real.exp (-A v.1 w)) * (Real.exp (A v.1 w) * _) = _
      have hcancel : Real.exp (-A v.1 w) * Real.exp (A v.1 w) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        _ = φ w v.1 * (Real.exp (-A v.1 w) * Real.exp (A v.1 w)) *
            (feynmanKac μ D (q - v.1) (x + brownianVectorEval v.1 w)).toReal := by ring
        _ = _ := by rw [hcancel, mul_one]; rfl
    calc
      _ = ∫ w, μ[(fun w => F (v, w)) | ℱ v.1] w ∂μ := (integral_condExp (ℱ.le v.1)).symm
      _ = _ := integral_congr_ae he
  calc
    _ = ∫ w, W w ∂μ := (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).2.2.2.2
    _ = ∫ w, Real.exp (D.terminalLog (x + brownianVectorEval q w)) +
        (∫ v : Iic q, F (v, w) ∂occupationTimeMeasure q) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hpath)
    _ = (∫ w, Real.exp (D.terminalLog (x + brownianVectorEval q w)) ∂μ) +
        ∫ w, (∫ v : Iic q, F (v, w) ∂occupationTimeMeasure q) ∂μ :=
      integral_add hterminal hi.integral_prod_right
    _ = (∫ w, Real.exp (D.terminalLog (x + brownianVectorEval q w)) ∂μ) +
        ∫ v : Iic q, (∫ w, F (v, w) ∂μ) ∂occupationTimeMeasure q :=
      congrArg ((∫ w, Real.exp (D.terminalLog (x + brownianVectorEval q w)) ∂μ) + ·)
        (integral_integral_swap hi).symm
    _ = _ := congrArg ((∫ w, Real.exp (D.terminalLog (x + brownianVectorEval q w)) ∂μ) + ·)
      (integral_congr_ae (Filter.Eventually.of_forall hsection))

end FeynmanKacRegularityInternal

namespace FeynmanKacRegularityInternal

/-- Brownian endpoint expectations equal their integrable Gaussian representations; [BI-4.6]. -/
theorem brownian_gaussian_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (u : ℝ≥0) (hu : u ≤ T) (f : EuclideanSpace ℝ ι → ℝ) (hf : Continuous f)
    (hi : Integrable (fun w => f (brownianVectorEval u w)) μ) :
    Integrable f (multivariateGaussian 0 ((u : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    (∫ w, f (brownianVectorEval u w) ∂μ) =
      ∫ z, f z ∂multivariateGaussian 0 ((u : ℝ) • (1 : Matrix ι ι ℝ)) := by
  have hl := FeynmanKacRegularityAux.brownian_eval_hasLaw hB ⟨u, hu⟩
  have hm : Measurable (brownianVectorEval (ι := ι) u) :=
    (continuous_vector_eval.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨(hl.measurePreserving hm).integrable_comp hf.aestronglyMeasurable |>.mp hi, ?_⟩
  exact hl.integral_comp hf.aestronglyMeasurable

end FeynmanKacRegularityInternal

/-- Duhamel's identity for the literal expectation, using the variance-one
Gaussian heat law, including zero remaining time. All Gaussian sections and
the outer time integral are integrable. This is the heat representation in
[BI-4.6]; no heat operator with unguarded real values is introduced. -/
theorem feynmanKac_duhamel_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) :
    (∀ r : ℝ≥0, r ≤ q → ∀ y, feynmanKac μ D r y ≠ ∞) ∧
    Integrable (fun z => Real.exp (D.terminalLog (x + z)))
      (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    (∀ v : Iic q, Integrable (fun z =>
      D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal)
      (multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))) ∧
    Integrable (fun v : Iic q => ∫ z,
      D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal
        ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
      (occupationTimeMeasure q) ∧
    (feynmanKac μ D q x).toReal =
      (∫ z, Real.exp (D.terminalLog (x + z))
        ∂multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) +
      ∫ v : Iic q, (∫ z,
        D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal
          ∂multivariateGaussian 0 ((v.1 : ℝ) • (1 : Matrix ι ι ℝ)))
        ∂occupationTimeMeasure q := by
  -- Transfer the literal Brownian Duhamel identity to Gaussian endpoint integrals.
  obtain ⟨hterminal, hsections, houter, he⟩ := feynmanKac_brownian_duhamel D hB q hq x
  have hterm := brownian_gaussian_integral hB q hq
    (fun z => Real.exp (D.terminalLog (x + z)))
    (Real.continuous_exp.comp (D.terminalLog.continuous.comp (continuous_const.add continuous_id))) hterminal
  have hsection (v : Iic q) := brownian_gaussian_integral hB v.1 (v.2.trans hq)
    (fun z => D.potential (x + z) * (feynmanKac μ D (q - v.1) (x + z)).toReal)
    ((D.potential.continuous.comp (continuous_const.add continuous_id)).mul
      (((feynmanKac_spatial_derivatives_provider μ ℱ T D hB (q - v.1) (tsub_le_self.trans hq) 0 0 0).2.1.continuous).comp
        (continuous_const.add continuous_id))) (hsections v)
  refine ⟨fun r hr y => (feynmanKac_integrable_pos_provider μ ℱ T D hB r (hr.trans hq) y).2.2.2.1,
    hterm.1, fun v => (hsection v).1, ?_, ?_⟩
  · exact houter.congr (Filter.Eventually.of_forall fun v => (hsection v).2)
  · rw [he, hterm.2]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => (hsection v).2)

end PathLaws
