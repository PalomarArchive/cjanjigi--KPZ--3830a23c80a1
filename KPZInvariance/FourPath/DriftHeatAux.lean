module
public import KPZInvariance.FourPath.SmoothData
public import PathLaws.Brownian.FeynmanKacRegularity
public import PathLaws.Brownian.MaximalTail
public import GaussianAnalysis.HeatKernel.WeightedGradient
public import Mathlib.Analysis.Real.Pi.Bounds
public import PathLaws.Brownian.OccupationExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Convolution
namespace KPZInvariance.DriftHeatAux
/-- The six distinct pairs in the four-path potential of [BI-4.2]. -/
def fourPathEdges : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter (fun e => e.1 < e.2)
/-- There are six pair interactions in the four-path potential of [BI-4.2]. -/
theorem fourPathEdges_card : fourPathEdges.card = 6 := by decide
private theorem pair_eq (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (y : EuclideanSpace ℝ (Fin 4)) :
    (PathLaws.pairOccupationPotential
      (fun a => (⟨φ.covariance ε a, (φ.covariance_properties_provider ε).2.2.1 a⟩ : ℝ≥0))
      fourPathEdges (fun i => y i) : ℝ) = fourPathPotential φ ε y := by
  classical
  change ((∑ e ∈ fourPathEdges,
    (⟨φ.covariance ε (y e.2 - y e.1), (φ.covariance_properties_provider ε).2.2.1 _⟩ : ℝ≥0)) : ℝ) = _
  change (∑ e ∈ fourPathEdges, φ.covariance ε (y e.2 - y e.1)) = _
  unfold fourPathEdges fourPathPotential
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · simpa only [neg_sub] using (φ.covariance_properties_provider ε).2.1 (y i - y j)
  · rfl
/-- P7's exponential occupation bound applies to the literal four-path
potential, uniformly in scale and starts; [BI-4.2], [BI-4.6]. -/
theorem potential_exp_bound (T : ℝ≥0) (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a})
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ))))
    (hB : PathLaws.IsBrownianVectorOn ℱ 1 T
      (fun u w => PathLaws.brownianVectorEval u.1 w) μ)
    (x : EuclideanSpace ℝ (Fin 4)) (α : ℝ≥0) :
    (∀ᵐ w ∂μ, Integrable
      (fun u : Iic T => fourPathPotential φ ε (x + PathLaws.brownianVectorEval u.1 w))
      (PathLaws.occupationTimeMeasure T)) ∧
    Integrable (fun w => Real.exp ((α : ℝ) *
      ∫ u : Iic T, fourPathPotential φ ε (x + PathLaws.brownianVectorEval u.1 w)
        ∂PathLaws.occupationTimeMeasure T)) μ ∧
    (∫ w, Real.exp ((α : ℝ) *
      ∫ u : Iic T, fourPathPotential φ ε (x + PathLaws.brownianVectorEval u.1 w)
        ∂PathLaws.occupationTimeMeasure T) ∂μ) ≤
      PathLaws.occupationExponentialBound T ((fourPathEdges.card : ℝ≥0) * α) := by
  let V : ℝ → ℝ≥0 := fun a =>
    ⟨φ.covariance ε a, (φ.covariance_properties_provider ε).2.2.1 a⟩
  have hV : Measurable V :=
    (φ.covariance_properties_provider ε).1.continuous.measurable.subtype_mk
  have hmass : (∫⁻ a : ℝ, (V a : ℝ≥0∞)) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal
      (φ.covariance_properties_provider ε).2.2.2.2.1
      (Filter.Eventually.of_forall (φ.covariance_properties_provider ε).2.2.1)
    rw [(φ.covariance_properties_provider ε).2.2.2.2.2.1] at h
    have he (a : ℝ) : ENNReal.ofReal (φ.covariance ε a) = (V a : ℝ≥0∞) := by
      exact @ENNReal.ofReal_coe_nnreal (V a)
    simpa only [ENNReal.ofReal_one, he] using h.symm
  have hp := PathLaws.brownian_pair_potentialOccupationExponential_le_provider
    hB V hV hmass fourPathEdges (fun e he =>
      (Finset.mem_filter.mp he).2.ne) (fun i => x i) α
  have heq : (fun w => Real.exp ((α : ℝ) *
      (PathLaws.potentialOccupation (PathLaws.pairOccupationPotential V fourPathEdges)
        (fun (u : Iic T) i => x i + PathLaws.brownianVectorEval u.1 w i)).toReal)) =ᵐ[μ]
      (fun w => Real.exp ((α : ℝ) *
        ∫ u : Iic T, fourPathPotential φ ε (x + PathLaws.brownianVectorEval u.1 w)
          ∂PathLaws.occupationTimeMeasure T)) := by
    filter_upwards [hp.1] with w hw
    have hm : Measurable (fun u : Iic T =>
        fun i => x i + PathLaws.brownianVectorEval u.1 w i) := by
      apply Continuous.measurable
      apply continuous_pi
      intro i
      exact continuous_const.add ((w i).continuous.comp continuous_subtype_val)
    have hr := (PathLaws.potentialOccupation_real_formula_provider
      (PathLaws.pairOccupationPotential V fourPathEdges)
      (by unfold PathLaws.pairOccupationPotential; fun_prop) _ hm).2 hw.2
    rw [hr.2.1, ENNReal.toReal_ofReal (integral_nonneg (fun _ => NNReal.coe_nonneg _))]
    apply congrArg Real.exp
    apply congrArg (fun a : ℝ => (α : ℝ) * a)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => pair_eq φ ε (x + PathLaws.brownianVectorEval u.1 w)
  refine ⟨?_, hp.2.2.1.congr heq, (integral_congr_ae heq).symm.trans_le hp.2.2.2⟩
  filter_upwards [hp.1] with w hw
  exact hw.1.congr (Filter.Eventually.of_forall fun u =>
    pair_eq φ ε (x + PathLaws.brownianVectorEval u.1 w))
/-- The endpoint Gaussian exponential moment used with Cauchy–Schwarz in
[BI-4.6], uniform over the Brownian realization and the time slab. -/
theorem endpoint_exp_bound (T : ℝ≥0)
    (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ))))
    (hB : PathLaws.IsBrownianVectorOn ℱ 1 T
      (fun u w => PathLaws.brownianVectorEval u.1 w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (b : ℝ) :
    Integrable (fun w => Real.exp (b * ∑ i : Fin 4, |w i q|)) μ ∧
      (∫ w, Real.exp (b * ∑ i : Fin 4, |w i q|) ∂μ) ≤
        2 * Real.exp ((T : ℝ) * (4 * b) ^ 2 / 2) := by

  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    PathLaws.brownian_endpoint_exp_sum_abs_le hB q hq b
/-- The explicit P7 constant is increasing in the horizon, as used to
choose the [BI-4.6] constant before the remaining time. -/
theorem occupation_bound_mono {q T : ℝ≥0} (hq : q ≤ T) (α : ℝ≥0) :
    PathLaws.occupationExponentialBound q α ≤ PathLaws.occupationExponentialBound T α := by
  unfold PathLaws.occupationExponentialBound
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ T from hq) (by positivity)) Real.pi_pos.le
/-- Cauchy–Schwarz splits the two positive weights in [BI-4.6]. The final
arithmetic enlargement of the constant avoids square roots in its choice. -/
theorem integral_mul_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf2 : Integrable (fun w => f w ^ 2) μ) (hg2 : Integrable (fun w => g w ^ 2) μ)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfa : (∫ w, f w ^ 2 ∂μ) ≤ A) (hgb : (∫ w, g w ^ 2 ∂μ) ≤ B) :
    Integrable (fun w => f w * g w) μ ∧
      (∫ w, f w * g w ∂μ) ≤ A + B + 1 := by
  have hfl := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hgl := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg2
  have hconj : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn)
    (by simpa only [ENNReal.ofReal_ofNat] using hfl)
    (by simpa only [ENNReal.ofReal_ofNat] using hgl)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hm
  have hs := mul_le_mul (Real.sqrt_le_sqrt hfa) (Real.sqrt_le_sqrt hgb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : Real.sqrt A * Real.sqrt B ≤ A + B + 1 := by
    have hsq := sq_nonneg (Real.sqrt A - Real.sqrt B)
    rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsq
    linarith only [hsq, hA, hB]
  exact ⟨hfl.integrable_mul hgl, hm.trans (hs.trans he)⟩
open PathLaws GaussianAnalysis in
/-- Cauchy–Schwarz separates the running potential and terminal reward uniformly
in scale, Brownian realization and remaining time; [BI-4.6], [BI-4.8]. -/
theorem weight_moment_bound (T : ℝ≥0) (φ : RealMollifier) (p : ℝ) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 →
      ∀ (data : SmoothFeynmanKacData (Fin 4)),
        (∀ y, data.potential y = fourPathPotential φ ε y) →
        (∀ y, data.terminalLog y = fourPathTerminalLog φ ε y) →
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ))))
          (_hBrown : IsBrownianVectorOn ℱ 1 T
            (fun u w => brownianVectorEval u.1 w) μ)
          (q : ℝ≥0), q ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
            Integrable (fun w => feynmanKacWeight data q x w ^ p) μ ∧
            (∫ w, feynmanKacWeight data q x w ^ p ∂μ) ≤
              B * Real.exp (2 * p * ∑ i, |x i|) := by
  let α : ℝ≥0 := ⟨p, hp.le⟩
  let A := occupationExponentialBound T ((fourPathEdges.card : ℝ≥0) * (2 * α))
  let B := 2 * Real.exp ((T : ℝ) * (4 * (4 * p)) ^ 2 / 2)
  have hA : 0 ≤ A := by unfold A occupationExponentialBound; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨A + B + 1, by positivity, ?_⟩
  intro ε hε data hV hG μ ℱ hBrown q hq x
  let := hBrown.probability
  have hqBrown := hBrown.restrict_provider hq
  let F := fun w => Real.exp (p * ∫ u : Iic q, fourPathPotential φ ε (x + brownianVectorEval u.1 w) ∂occupationTimeMeasure q)
  let g := fun w : Fin 4 → C(ℝ≥0, ℝ) => Real.exp (2 * p * ∑ i, |w i q|)
  -- P7 bounds the squared potential factor uniformly in the scale.
  have hf := potential_exp_bound q φ ε μ ℱ hqBrown x α
  have hf2 := potential_exp_bound q φ ε μ ℱ hqBrown x (2 * α)
  have hff (w) : F w ^ 2 = Real.exp ((↑(2 * α) : ℝ) * ∫ u : Iic q, fourPathPotential φ ε (x + brownianVectorEval u.1 w) ∂occupationTimeMeasure q) := by
    dsimp only [F]
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    change 2 * (p * _) = 2 * p * _
    ring
  have hF2 : Integrable (fun w => F w ^ 2) μ := by simpa only [hff] using hf2.2.1
  have hFA : (∫ w, F w ^ 2 ∂μ) ≤ A := by
    simpa only [hff] using hf2.2.2.trans
      (occupation_bound_mono hq ((fourPathEdges.card : ℝ≥0) * (2 * α)))
  -- Gaussian endpoint moments bound the squared terminal factor.
  have hg := endpoint_exp_bound T μ ℱ hBrown q hq (2 * p)
  have hg2 := endpoint_exp_bound T μ ℱ hBrown q hq (4 * p)
  have hgg (w) : g w ^ 2 = Real.exp (4 * p * ∑ i, |w i q|) := by
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hG2 : Integrable (fun w => g w ^ 2) μ := by simpa only [hgg] using hg2.1
  have hGB : (∫ w, g w ^ 2 ∂μ) ≤ B := by simpa only [hgg] using hg2.2
  have hprod := integral_mul_bound hf.2.1 hg.1 hF2 hG2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) hA hB hFA hGB
  have hweight := feynmanKac_integrable_pos_provider μ ℱ T data hBrown q hq x
  have hm := (hweight.2.1 p hp).aestronglyMeasurable.aemeasurable.pow_const p
  have hpoint (w) : feynmanKacWeight data q x w ^ p ≤ Real.exp (2 * p * ∑ i, |x i|) * (F w * g w) := by
    have hterminal := (fourPathTerminalLog_growth_provider φ ε hε (x + brownianVectorEval q w)).2
    have htriangle : (∑ i : Fin 4, |x i + w i q|) ≤ (∑ i, |x i|) + ∑ i, |w i q| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun _ _ => abs_add_le _ _
    have ht : data.terminalLog (x + brownianVectorEval q w) ≤ 2 * ((∑ i, |x i|) + ∑ i, |w i q|) := by
      rw [hG]
      exact hterminal.trans (by simpa only [PiLp.add_apply, brownianVectorEval, PiLp.toLp_apply] using
          mul_le_mul_of_nonneg_left htriangle (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [feynmanKacWeight, F, g]
    simp_rw [hV]
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [ht, hp]
  have hi : Integrable (fun w => feynmanKacWeight data q x w ^ p) μ := (hprod.1.const_mul _).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ feynmanKacWeight data q x w ^ p from Real.rpow_nonneg (Real.exp_nonneg _) p)]
        exact hpoint w)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ w, Real.exp (2 * p * ∑ i, |x i|) * (F w * g w) ∂μ := integral_mono hi (hprod.1.const_mul _) hpoint
    _ = Real.exp (2 * p * ∑ i, |x i|) * ∫ w, F w * g w ∂μ := integral_const_mul _ _
    _ ≤ Real.exp (2 * p * ∑ i, |x i|) * (A + B + 1) := mul_le_mul_of_nonneg_left hprod.2 (Real.exp_nonneg _)
    _ = _ := mul_comm _ _
/-- The ordinary product Gaussian density gives the product Gaussian law,
allowing the coordinate heat estimates of [BI-4.6] to be used as expectations. -/
theorem gaussian_pi_density (n : ℕ) (v : ℝ) (hv : 0 < v) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨v, hv.le⟩) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun z => ENNReal.ofReal (GaussianAnalysis.productGaussianDensity v hv z)) := by
  let : IsProbabilityMeasure (gaussianReal 0 (⟨v, hv.le⟩ : ℝ≥0)) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let : ∀ _ : Fin n, SigmaFinite (gaussianReal 0 (⟨v, hv.le⟩ : ℝ≥0)) :=
    fun _ => IsFiniteMeasure.toSigmaFinite _
  apply Measure.pi_eq (μ := fun _ : Fin n => gaussianReal 0 ⟨v, hv.le⟩)
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable (GaussianAnalysis.productGaussianDensity (n := n) v hv)
      ((volume : Measure (Fin n → ℝ)).restrict (univ.pi s)) := by
    exact (GaussianAnalysis.integrable_productGaussianDensity_and_integral_provider n v hv).1.restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z => Finset.prod_nonneg
      (fun i _ => gaussianPDFReal_nonneg 0 ⟨v, hv.le⟩ (z i)))]
  change ENNReal.ofReal (∫ z : Fin n → ℝ, ∏ i, gaussianPDFReal 0 ⟨v, hv.le⟩ (z i)
    ∂(Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 ⟨v, hv.le⟩))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_of_var_ne_zero 0 (show (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 from by
    intro h; exact hv.ne' (congrArg (fun r : ℝ≥0 => (r : ℝ)) h)), withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianPDFReal 0 ⟨v, hv.le⟩).restrict
    (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 ⟨v, hv.le⟩))
/-- Distinct Gaussian coordinates have a variance-two difference, including
zero variance; the pair reduction in [BI-4.6]. -/
theorem gaussian_difference_law (v : ℝ≥0) (i j : Fin 4) (hij : i ≠ j) :
    HasLaw (fun z : Fin 4 → ℝ => z i - z j) (gaussianReal 0 (2 * v))
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 v)) := by
  let ν := fun _ : Fin 4 => gaussianReal 0 v
  have hl (k : Fin 4) := (measurePreserving_eval ν k).hasLaw
  have hn : HasLaw (fun z : Fin 4 → ℝ => -z j) (gaussianReal 0 v) (Measure.pi ν) := by
    simpa only [neg_zero, Pi.neg_def, Function.eval] using gaussianReal_neg (hl j)
  have hind := (iIndepFun_pi (μ := ν) (X := fun _ : Fin 4 => (id : ℝ → ℝ))
    (fun _ => measurable_id.aemeasurable)).indepFun hij
  have heq := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp measurable_id measurable_neg) (hl i) hn
  refine ⟨by fun_prop, ?_⟩
  simpa only [Pi.add_def, Function.comp_def, id_eq, zero_add, two_mul, sub_eq_add_neg] using heq
/-- One of the six difference directions has the mass-one Gaussian
convolution bound used in [BI-4.6]. -/
theorem pair_gaussian_bound (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (v : ℝ) (hv : 0 < v)
    (d : ℝ) (i j : Fin 4) (hij : i ≠ j) :
    Integrable (fun z : Fin 4 → ℝ => φ.covariance ε (d + (z i - z j)))
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩)) ∧
    (∫ z : Fin 4 → ℝ, φ.covariance ε (d + (z i - z j))
      ∂Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩)) ≤
        min (1 / Real.sqrt v) (φ.covariance ε 0) := by
  let : ∀ _ : Fin 4, IsProbabilityMeasure (gaussianReal 0 (⟨v, hv.le⟩ : ℝ≥0)) :=
    fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let V : ℝ → ℝ≥0 := fun a =>
    ⟨φ.covariance ε a, (φ.covariance_properties_provider ε).2.2.1 a⟩
  have hc := (φ.covariance_properties_provider ε).1.continuous
  have hn := (φ.covariance_properties_provider ε).2.2.1
  have hi : Integrable (fun z : Fin 4 → ℝ => φ.covariance ε (d + (z i - z j)))
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩)) := by
    apply (integrable_const (φ.covariance ε 0)).mono' (by fun_prop (disch := assumption))
    exact Filter.Eventually.of_forall fun z => by
      change |φ.covariance ε (d + (z i - z j))| ≤ _
      rw [abs_of_nonneg (hn _)]
      exact ((φ.covariance_estimates_provider ε).1 _).1
  refine ⟨hi, le_min ?_ ?_⟩
  · have hmass : (∫⁻ a : ℝ, (V a : ℝ≥0∞)) = 1 := by
      have he := ofReal_integral_eq_lintegral_ofReal
        (φ.covariance_properties_provider ε).2.2.2.2.1 (Filter.Eventually.of_forall hn)
      rw [(φ.covariance_properties_provider ε).2.2.2.2.2.1, ENNReal.ofReal_one] at he
      have hVeq (a : ℝ) : ENNReal.ofReal (φ.covariance ε a) = (V a : ℝ≥0∞) :=
        @ENNReal.ofReal_coe_nnreal (V a)
      simpa only [hVeq] using he.symm
    have hV : Measurable V := hc.measurable.subtype_mk
    have hl := gaussian_difference_law ⟨v, hv.le⟩ i j hij
    let vNN : ℝ≥0 := ⟨v, hv.le⟩
    have hp := PathLaws.OccupationExponentialAux.gaussian_potential_le V hV hmass
      (2 * vNN) (by
        apply mul_ne_zero (by norm_num)
        intro h
        exact hv.ne' (congrArg (fun r : ℝ≥0 => (r : ℝ)) h)) d
    have hh : ENNReal.ofReal (∫ z : Fin 4 → ℝ, φ.covariance ε (d + (z i - z j))
        ∂Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩)) ≤
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => hn _)]
      have hVeq (a : ℝ) : ENNReal.ofReal (φ.covariance ε a) = (V a : ℝ≥0∞) :=
        @ENNReal.ofReal_coe_nnreal (V a)
      simp_rw [hVeq]
      rw [hl.lintegral_comp (f := fun a => (V (d + a) : ℝ≥0∞)) (by fun_prop)]
      exact hp
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
    apply hreal.trans
    rw [one_div]
    apply inv_anti₀ (Real.sqrt_pos.mpr hv)
    apply Real.sqrt_le_sqrt
    nlinarith only [Real.pi_gt_three, hv]
  · calc
      _ ≤ ∫ _z : Fin 4 → ℝ, φ.covariance ε 0
          ∂Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩) :=
        integral_mono hi (integrable_const _) (fun z => ((φ.covariance_estimates_provider ε).1 _).1)
      _ = _ := by simp only [integral_const, probReal_univ, one_smul]
/-- Summing the six difference directions gives the enlarged heat
convolution estimate in [BI-4.6]. -/
theorem potential_density_bound (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ (v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 4)),
        Integrable (fun z : Fin 4 → ℝ =>
          GaussianAnalysis.productGaussianDensity v hv z *
            fourPathPotential φ ε (x + WithLp.toLp 2 z)) ∧
        (∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v hv z *
          fourPathPotential φ ε (x + WithLp.toLp 2 z)) ≤
            C * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ := by
  classical
  let K := max 1 |(φ.toFun ⋆ φ.toFun) 0|
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨6 * K, by dsimp only [K]; positivity, ?_⟩
  intro ε hε v hv x
  let ν := Measure.pi (fun _ : Fin 4 => gaussianReal 0 (⟨v, hv.le⟩ : ℝ≥0))
  let f := fun z : Fin 4 → ℝ => fourPathPotential φ ε (x + WithLp.toLp 2 z)
  let a := min (1 / Real.sqrt v) (φ.covariance ε 0)
  have hn : 0 ≤ a := le_min (by positivity)
    ((φ.covariance_properties_provider ε).2.2.1 0)
  have hp (i j : Fin 4) (hij : i < j) :=
    pair_gaussian_bound φ ε v hv (x i - x j) i j hij.ne
  have hf : f = fun z => ∑ i : Fin 4,
      ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        φ.covariance ε ((x i - x j) + (z i - z j)) := by
    funext z
    unfold f fourPathPotential
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (φ.covariance ε)
    simp only [PiLp.add_apply]
    ring
  have hi : Integrable f ν := by
    rw [hf]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j hj
    exact (hp i j (Finset.mem_filter.mp hj).2).1
  have hb : (∫ z, f z ∂ν) ≤ 6 * a := by
    rw [hf, integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j hj => (hp i j (Finset.mem_filter.mp hj).2).1))]
    calc
      _ = ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
          ∫ z, φ.covariance ε ((x i - x j) + (z i - z j)) ∂ν := by
        apply Finset.sum_congr rfl
        intro i _
        exact integral_finsetSum _ (fun j hj => (hp i j (Finset.mem_filter.mp hj).2).1)
      _ ≤ ∑ i : Fin 4, ∑ _j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), a :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          (hp i j (Finset.mem_filter.mp hj).2).2
      _ = 6 * a := by simp only [Finset.sum_filter]; norm_num [Fin.sum_univ_succ]; ring
  have hdcont : Continuous (GaussianAnalysis.productGaussianDensity (n := 4) v hv) := by
    unfold GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hdn (z : Fin 4 → ℝ) : 0 ≤ GaussianAnalysis.productGaussianDensity v hv z :=
    Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  have himeas := ENNReal.measurable_ofReal.comp hdcont.measurable
  have hif : Integrable (fun z => GaussianAnalysis.productGaussianDensity v hv z * f z) := by
    rw [show ν = (volume : Measure (Fin 4 → ℝ)).withDensity
      (fun z => ENNReal.ofReal (GaussianAnalysis.productGaussianDensity v hv z)) from gaussian_pi_density 4 v hv] at hi
    have hi' := (integrable_withDensity_iff_integrable_smul' himeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hdn _), smul_eq_mul] using hi'
  have heq : (∫ z, f z ∂ν) = ∫ z, GaussianAnalysis.productGaussianDensity v hv z * f z := by
    rw [show ν = (volume : Measure (Fin 4 → ℝ)).withDensity
      (fun z => ENNReal.ofReal (GaussianAnalysis.productGaussianDensity v hv z)) from gaussian_pi_density 4 v hv]
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hdn _), smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul himeas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
  refine ⟨hif, ?_⟩
  rw [← heq]
  have hscale : φ.covariance ε 0 ≤ K * (ε : ℝ)⁻¹ := by
    rw [(φ.covariance_scaling_provider ε).2.2.1, zero_div]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_right _ _)) (inv_nonneg.mpr ε.property.le)
  have ham : a ≤ K * min (1 / Real.sqrt v) (ε : ℝ)⁻¹ := by
    by_cases h : 1 / Real.sqrt v ≤ (ε : ℝ)⁻¹
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) hK)
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right _ _).trans hscale
  exact hb.trans (by nlinarith only [ham])
/-- Transport an integrable product-density integrand to the Euclidean Gaussian
law, exposing both integrability and the heat-integral identity in [BI-4.6]. -/
theorem gaussian_integral_density (v : ℝ) (hv : 0 < v)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) (hf : Continuous f)
    (hi : Integrable (fun z : Fin 4 → ℝ =>
      GaussianAnalysis.productGaussianDensity v hv z * f (WithLp.toLp 2 z))) :
    Integrable f (multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
    (∫ z, f z ∂multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      ∫ z : Fin 4 → ℝ, GaussianAnalysis.productGaussianDensity v hv z * f (WithLp.toLp 2 z) := by
  have hLp : MeasurePreserving (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩))
      (multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, PathLaws.VectorFiltrationAux.map_gaussian_pi ⟨v, hv.le⟩⟩
  have hd : Continuous (GaussianAnalysis.productGaussianDensity (n := 4) v hv) := by
    unfold GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hdn (z : Fin 4 → ℝ) : 0 ≤ GaussianAnalysis.productGaussianDensity v hv z :=
    Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)
  have hm := ENNReal.measurable_ofReal.comp hd.measurable
  have hfin : ∀ᵐ z : Fin 4 → ℝ, ENNReal.ofReal (GaussianAnalysis.productGaussianDensity v hv z) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hpi : Integrable (fun z : Fin 4 → ℝ => f (WithLp.toLp 2 z))
      (Measure.pi (fun _ : Fin 4 => gaussianReal 0 ⟨v, hv.le⟩)) := by
    rw [gaussian_pi_density 4 v hv]
    apply (integrable_withDensity_iff_integrable_smul' hm hfin).mpr
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hdn _), smul_eq_mul] using hi
  refine ⟨(hLp.integrable_comp hf.aestronglyMeasurable).mp hpi,
    (hLp.hasLaw.integral_comp hf.aestronglyMeasurable).symm.trans ?_⟩
  rw [gaussian_pi_density 4 v hv]
  simpa only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul, Function.comp_def] using
    integral_withDensity_eq_integral_toReal_smul (μ := volume) hm hfin (fun z => f (WithLp.toLp 2 z))
/-- Positive occupation times push forward to the literal interval `(0,q]`
in [BI-4.6]; the singular value at zero is excluded. -/
theorem positive_time_map (q : ℝ≥0) :
    MeasurePreserving (fun u : Iic q => (u.1 : ℝ))
      ((PathLaws.occupationTimeMeasure q).restrict {u : Iic q | 0 < u.1})
      (volume.restrict (Ioc 0 (q : ℝ))) := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.restrict_map (μ := PathLaws.occupationTimeMeasure q) (s := Ioi (0 : ℝ))
    (show Measurable (fun u : Iic q => (u.1 : ℝ)) by fun_prop) measurableSet_Ioi
  rw [PathLaws.OccupationExponential.map_occupationTimeMeasure q] at h
  rw [Measure.restrict_restrict measurableSet_Ioi] at h
  have he : Ioi (0 : ℝ) ∩ Icc 0 (q : ℝ) = Ioc 0 (q : ℝ) := by
    ext v
    exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1, hv.1.le, hv.2⟩⟩
  rw [he] at h
  exact h.symm
end KPZInvariance.DriftHeatAux

namespace KPZInvariance

private theorem inv_sqrt_rpow (v : ℝ) (hv : 0 ≤ v) :
    1 / Real.sqrt v = v ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hv, ← Real.sqrt_eq_rpow, one_div]

private theorem inv_sqrt_integrable (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun v : ℝ => 1 / Real.sqrt v) volume 0 b := by
  have hr := intervalIntegral.intervalIntegrable_rpow'
    (a := (0 : ℝ)) (b := b) (by norm_num : -1 < -(1 / 2 : ℝ))
  apply hr.congr
  intro v hv
  rw [uIoc_of_le hb] at hv
  exact (inv_sqrt_rpow v hv.1.le).symm
/-- The reciprocal-square-root majorant has integral twice the square root;
the short-time calculation in [BI-4.6]. -/
theorem integral_inv_sqrt (b : ℝ) (hb : 0 ≤ b) :
    IntervalIntegrable (fun v : ℝ => 1 / Real.sqrt v) volume 0 b ∧
    (∫ v : ℝ in 0..b, 1 / Real.sqrt v) = 2 * Real.sqrt b := by
  refine ⟨inv_sqrt_integrable b hb, ?_⟩
  rw [intervalIntegral.integral_congr (fun v hv => inv_sqrt_rpow v
    ((by simpa only [uIcc_of_le hb] using hv : v ∈ Icc 0 b).1))]
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  norm_num [← Real.sqrt_eq_rpow]
  ring
/-- Splitting the positive heat-time integral at ε² yields the logarithmic
factor in [BI-4.6]. No value of the singular integrand at zero is used. -/
theorem fourPath_heat_time_log_bound_provider (T : ℝ≥0) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ q : ℝ≥0, q ≤ T →
        IntegrableOn (fun v : ℝ =>
          (1 / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹)
          (Ioc 0 (q : ℝ)) ∧
        (∫ v : ℝ in Ioc 0 (q : ℝ),
          (1 / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹) ≤
          C * (1 + |Real.log (ε : ℝ)|) := by
  have _hT := hT
  let L : ℝ := max T 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (le_max_right _ _)
  refine ⟨2 + Real.log L, by positivity, ?_⟩
  intro ε hε q hq
  let e : ℝ := ε
  have he : 0 < e := ε.2
  have he1 : e ≤ 1 := hε
  have ha : 0 < e ^ 2 := sq_pos_of_pos he
  have haL : e ^ 2 ≤ L := (by nlinarith only [he.le, he1] : e ^ 2 ≤ 1).trans
    (le_max_right _ _)
  have hqL : (q : ℝ) ≤ L := (show (q : ℝ) ≤ T from hq).trans (le_max_left _ _)
  let f := fun v : ℝ => (1 / Real.sqrt v) * min (1 / Real.sqrt v) e⁻¹
  have hfn (v : ℝ) : 0 ≤ f v := by dsimp only [f]; positivity
  -- The fixed-scale square-root majorant supplies integrability at zero.
  have hfi : IntervalIntegrable f volume 0 L := by
    apply ((inv_sqrt_integrable L hL.le).mul_const e⁻¹).mono_fun'
      (by dsimp only [f]; fun_prop)
    exact Filter.Eventually.of_forall fun v => by
      change ‖f v‖ ≤ (1 / Real.sqrt v) * e⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (hfn v)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hfq : IntervalIntegrable f volume 0 (q : ℝ) :=
    hfi.mono_set' (by rw [uIoc_of_le hL.le, uIoc_of_le (show (0 : ℝ) ≤ (q : ℝ) from q.2)]; exact Ioc_subset_Ioc le_rfl hqL)
  refine ⟨hfq.1, ?_⟩
  change (∫ v in Ioc (0 : ℝ) (q : ℝ), f v) ≤ _
  rw [← intervalIntegral.integral_of_le (μ := volume) (f := f) (show (0 : ℝ) ≤ (q : ℝ) from q.2)]
  change (∫ v in (0 : ℝ)..(q : ℝ), f v) ≤ _
  have hmono := intervalIntegral.integral_mono_interval (f := f) le_rfl q.2 hqL
    (Filter.Eventually.of_forall hfn) hfi
  -- Split at ε². The early interval costs two, and the late interval a logarithm.
  have hfa : IntervalIntegrable f volume 0 (e ^ 2) :=
    hfi.mono_set' (by rw [uIoc_of_le hL.le, uIoc_of_le ha.le]; exact Ioc_subset_Ioc le_rfl haL)
  have hfb : IntervalIntegrable f volume (e ^ 2) L :=
    hfi.mono_set' (by rw [uIoc_of_le hL.le, uIoc_of_le haL]; exact Ioc_subset_Ioc ha.le le_rfl)
  have hsmall : (∫ v in (0 : ℝ)..e ^ 2, f v) ≤ 2 := by
    have hm := intervalIntegral.integral_mono_on ha.le hfa
      ((inv_sqrt_integrable (e ^ 2) ha.le).mul_const e⁻¹)
      (fun v _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [intervalIntegral.integral_mul_const, (integral_inv_sqrt _ ha.le).2,
      Real.sqrt_sq he.le] at hm
    have hc : 2 * e * e⁻¹ = 2 := by field_simp
    rwa [hc] at hm
  have hiinv : IntervalIntegrable (fun v : ℝ => v⁻¹) volume (e ^ 2) L :=
    intervalIntegral.intervalIntegrable_inv (fun v hv => by
      rw [uIcc_of_le haL] at hv
      exact (ha.trans_le hv.1).ne') continuousOn_id
  have hlarge : (∫ v in e ^ 2..L, f v) ≤ Real.log L - 2 * Real.log e := by
    have hm := intervalIntegral.integral_mono_on haL hfb hiinv (fun v hv => by
      have hvpos : 0 < v := ha.trans_le hv.1
      have hs := Real.sq_sqrt hvpos.le
      calc
        f v ≤ (1 / Real.sqrt v) * (1 / Real.sqrt v) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = v⁻¹ := by rw [one_div, ← mul_inv, ← pow_two, hs])
    rw [integral_inv_of_pos ha hL,
      Real.log_div hL.ne' ha.ne', Real.log_pow] at hm
    exact hm
  have htotal : (∫ v in (0 : ℝ)..L, f v) ≤ 2 + Real.log L - 2 * Real.log e := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hfa hfb]
    linarith only [hsmall, hlarge]
  have hloge : Real.log e ≤ 0 := Real.log_nonpos he.le he1
  have habs : |Real.log e| = -Real.log e := abs_of_nonpos hloge
  change (∫ v in (0 : ℝ)..(q : ℝ), f v) ≤ (2 + Real.log L) * (1 + |Real.log e|)
  rw [habs]
  apply (hmono.trans htotal).trans
  nlinarith only [mul_nonneg hlogL (neg_nonneg.mpr hloge)]

/-- Four coordinate partial bounds control the differential in [BI-4.6]. -/
theorem norm_le_four_partials (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i, |L (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤ M) : ‖L‖ ≤ 4 * M := by
  apply L.opNorm_le_bound (by positivity)
  intro u
  have heq : L u = ∑ i : Fin 4, u i * L (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    nth_rw 1 [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul]
  rw [heq, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin 4, |u i * L (EuclideanSpace.basisFun (Fin 4) ℝ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ‖u‖ * M := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i)
        (hb i) (abs_nonneg _) (norm_nonneg _)
    _ = 4 * M * ‖u‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The partition lower bound controls the logarithmic gradient in [BI-4.6]. -/
theorem norm_gradient_log_le {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f x) (hx : 1 ≤ f x) :
    ‖gradient (fun y => Real.log (f y)) x‖ ≤ ‖fderiv ℝ f x‖ := by
  have hpos : 0 < f x := lt_of_lt_of_le zero_lt_one hx
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).norm_map,
    toDual_gradient, fderiv.log hf hpos.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hpos).mpr hx)

end KPZInvariance
