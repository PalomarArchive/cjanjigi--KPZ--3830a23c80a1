module

public import PathLaws.Brownian.VectorFiltrationAux
public import GaussianAnalysis.HeatKernel.WeightedGradient
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-! # Differentiating positive-time heat convolutions

The kernel argument and the integrable inverse-square-root time bound used in
[BI-4.6]. The test needs only continuity and an exponential growth bound.
-/

@[expose] public section

namespace PathLaws.HeatConvolution

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem weighted_density_integrals (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : ℝ) (hv : 0 < v), v ≤ T →
      (Integrable (fun z : ι → ℝ => (∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j)) *
        Real.exp (a * ∑ j, |z j|)) ∧
        (∫ z : ι → ℝ, (∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j)) *
          Real.exp (a * ∑ j, |z j|)) ≤ K) ∧
      ∀ i : ι, Integrable (fun z : ι → ℝ =>
        (|z i| / v * ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j)) *
          Real.exp (a * ∑ j, |z j|)) ∧
        (∫ z : ι → ℝ, (|z i| / v * ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j)) *
          Real.exp (a * ∑ j, |z j|)) ≤ K / Real.sqrt v := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hp := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  obtain ⟨K, hK, hb⟩ := GaussianAnalysis.productGaussianDensity_weighted_integral_bounds_provider
    (Fintype.card ι) a T ha hT
  refine ⟨K, hK, fun v hv hvT => ?_⟩
  have hsum (z : Fin (Fintype.card ι) → ℝ) :
      (∑ j : ι, |(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e z) j|) = ∑ j, |z j| := by
    exact (e.sum_comp _).symm.trans (by simp only [MeasurableEquiv.piCongrLeft_apply_apply])
  have hprod (z : Fin (Fintype.card ι) → ℝ) :
      (∏ j : ι, gaussianPDFReal 0 ⟨v, hv.le⟩
        ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e z) j)) =
      ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j) := by
    exact (e.prod_comp _).symm.trans (by simp only [MeasurableEquiv.piCongrLeft_apply_apply])
  have hz := (hb v hv hvT).1
  have hz' : Integrable (fun z : ι → ℝ => (∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j)) *
      Real.exp (a * ∑ j, |z j|)) := by
    rw [← hp.integrable_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding]
    simpa only [Function.comp_def, hsum, hprod, PiLp.norm_eq_of_L1, Real.norm_eq_abs,
      GaussianAnalysis.productGaussianDensity] using hz.1
  refine ⟨⟨hz', ?_⟩, fun i => ?_⟩
  · rw [← hp.integral_comp']
    simpa only [hsum, hprod, PiLp.norm_eq_of_L1, Real.norm_eq_abs,
      GaussianAnalysis.productGaussianDensity] using hz.2
  · have hd := (hb v hv hvT).2 (e.symm i) |>.1
    have he (z : Fin (Fintype.card ι) → ℝ) :
        (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e z) i = z (e.symm i) := by
      simpa only [e.apply_symm_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e (x := z) (i := e.symm i)
    have hnonneg (z : Fin (Fintype.card ι) → ℝ) :
        0 ≤ ∏ j, gaussianPDFReal 0 ⟨v, hv.le⟩ (z j) :=
      Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 ⟨v, hv.le⟩ (z j)
    constructor
    · rw [← hp.integrable_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding]
      simpa only [Function.comp_def, hsum, hprod, he, PiLp.norm_eq_of_L1,
        Real.norm_eq_abs, GaussianAnalysis.productGaussianDensityDeriv,
        GaussianAnalysis.productGaussianDensity, abs_mul, abs_div, abs_neg,
        abs_of_pos hv, abs_of_nonneg (hnonneg _)] using hd.1
    · rw [← hp.integral_comp']
      simpa only [hsum, hprod, he, PiLp.norm_eq_of_L1, Real.norm_eq_abs,
        GaussianAnalysis.productGaussianDensityDeriv, GaussianAnalysis.productGaussianDensity,
        abs_mul, abs_div, abs_neg, abs_of_pos hv, abs_of_nonneg (hnonneg _)] using hd.2

omit [DecidableEq ι] in
private theorem gaussian_pi_density (v : ℝ≥0) (hv : 0 < v) :
    Measure.pi (fun _ : ι => gaussianReal 0 v) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun z => ENNReal.ofReal (∏ j, gaussianPDFReal 0 v (z j))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable (fun z : ι → ℝ => ∏ j, gaussianPDFReal 0 v (z j)) :=
    Integrable.fintype_prod (fun _ => integrable_gaussianPDFReal 0 v)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ fun z => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg 0 v (z j)))]
  change ENNReal.ofReal (∫ z : ι → ℝ, ∏ j, gaussianPDFReal 0 v (z j)
    ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (gaussianPDFReal_nonneg 0 v))]
  apply Finset.prod_congr rfl
  intro j _
  rw [gaussianReal_of_var_ne_zero 0 hv.ne', withDensity_apply _ (hs j)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 v).restrict
    (ae_of_all _ (gaussianPDFReal_nonneg 0 v))

/-- The positive-time Gaussian expectation is its ordinary density integral,
with the same test and displacement; the density representation in [BI-4.6]. -/
private theorem integral_density (v : ℝ≥0) (hv : 0 < v)
    (f : EuclideanSpace ℝ ι → ℝ) :
    (∫ z, f z ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ∫ z : ι → ℝ, (∏ j, gaussianPDFReal 0 v (z j)) * f (WithLp.toLp 2 z) := by
  have hp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi (fun _ : ι => gaussianReal 0 v))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, VectorFiltrationAux.map_gaussian_pi v⟩
  rw [← hp.integral_comp (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.measurableEmbedding,
    gaussian_pi_density v hv]
  have hm : Measurable (fun z : ι → ℝ => ENNReal.ofReal (∏ j, gaussianPDFReal 0 v (z j))) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg
    (fun j _ => gaussianPDFReal_nonneg 0 v (z j)))]


private theorem integrable_iff_density (v : ℝ≥0) (hv : 0 < v)
    (f : EuclideanSpace ℝ ι → ℝ) :
    Integrable f (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) ↔
      Integrable (fun z : ι → ℝ => (∏ j, gaussianPDFReal 0 v (z j)) * f (WithLp.toLp 2 z)) := by
  have hp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi (fun _ : ι => gaussianReal 0 v))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, VectorFiltrationAux.map_gaussian_pi v⟩
  rw [← hp.integrable_comp_emb (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.measurableEmbedding,
    gaussian_pi_density v hv]
  have hm : Measurable (fun z : ι → ℝ => ENNReal.ofReal (∏ j, gaussianPDFReal 0 v (z j))) := by
    fun_prop
  rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_def, smul_eq_mul]
  have hn (z : ι → ℝ) : 0 ≤ ∏ j, gaussianPDFReal 0 v (z j) :=
    Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (z j)
  simp only [ENNReal.toReal_ofReal (hn _)]

private theorem norm_toLp_le_sum (z : ι → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ ∑ j, |z j| := by
  have he : WithLp.toLp 2 z = ∑ j, EuclideanSpace.single j (z j) := by
    ext j
    simp [EuclideanSpace.single]
  rw [he]
  exact (norm_sum_le _ _).trans_eq (by simp only [PiLp.norm_single, Real.norm_eq_abs])

private theorem density_shift (v : ℝ≥0) (i : ι) (z : ι → ℝ) (t : ℝ) :
    (∏ j, gaussianPDFReal 0 v ((z - t • (Pi.single i (1 : ℝ) : ι → ℝ)) j)) =
      Real.exp (t * z i / (v : ℝ) - t ^ 2 / (2 * v)) * ∏ j, gaussianPDFReal 0 v (z j) := by
  have hscalar : gaussianPDFReal 0 v (z i - t) =
      Real.exp (t * z i / (v : ℝ) - t ^ 2 / (2 * v)) * gaussianPDFReal 0 v (z i) := by
    simp only [gaussianPDFReal, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    congr 1
    ring
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (f := fun j => gaussianPDFReal 0 v (z j)) _ (Finset.mem_univ i)]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [hscalar, mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), mul_zero, sub_zero]

/-- Positive-time heat convolution differentiates on the Gaussian kernel, without
any derivative of the continuous exponentially bounded test. This is the first
differentiation under the integral in [BI-4.6]. -/
theorem hasDerivAt_integral (v : ℝ≥0) (hv : 0 < v)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : Continuous f)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : ∀ z, ‖f z‖ ≤ C * Real.exp (a * ‖z‖))
    (x : EuclideanSpace ℝ ι) (i : ι) :
    Integrable (fun z => f (x + z))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    Integrable (fun z : EuclideanSpace ℝ ι => (z i / (v : ℝ)) * f (x + z))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) ∧
    HasDerivAt (fun t : ℝ => ∫ z, f (x + t • EuclideanSpace.single i 1 + z)
      ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)))
      (∫ z : EuclideanSpace ℝ ι, (z i / (v : ℝ)) * f (x + z)
        ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) 0 := by
  let p := fun z : ι → ℝ => ∏ j, gaussianPDFReal 0 v (z j)
  let S := fun z : ι → ℝ => ∑ j, |z j|
  let K := C * Real.exp (a * ‖x‖)
  let F := fun t (z : ι → ℝ) =>
    Real.exp (t * z i / (v : ℝ) - t ^ 2 / (2 * v)) * p z * f (x + WithLp.toLp 2 z)
  let F' := fun t (z : ι → ℝ) =>
    ((z i - t) / (v : ℝ)) * F t z
  have hvR : 0 < (v : ℝ) := hv
  have hp (z) : 0 ≤ p z := Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (z j)
  have hS (z) : |z i| ≤ S z := Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
  have hb' (z) : ‖f (x + WithLp.toLp 2 z)‖ ≤ K * Real.exp (a * S z) := by
    calc
      _ ≤ C * Real.exp (a * ‖x + WithLp.toLp 2 z‖) := hb _
      _ ≤ C * Real.exp (a * (‖x‖ + S z)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add_right (norm_toLp_le_sum z) _)) ha)) hC
      _ = K * Real.exp (a * S z) := by rw [mul_add, Real.exp_add, ← mul_assoc]
  have hc : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F, p, gaussianPDFReal]
    fun_prop
  have hdc : Continuous (Function.uncurry F') := by
    dsimp only [Function.uncurry, F', F, p, gaussianPDFReal]
    fun_prop
  obtain ⟨_, _, hb₀⟩ := weighted_density_integrals (ι := ι) a (v : ℝ) ha hvR
  have hval : Integrable (F 0) := by
    apply ((hb₀ v hvR le_rfl).1.1.const_mul K).mono'
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    apply ae_of_all
    intro z
    change ‖F 0 z‖ ≤ K * (p z * Real.exp (a * S z))
    dsimp only [F]
    rw [zero_mul, zero_div, zero_pow two_ne_zero, zero_div, sub_zero, Real.exp_zero,
      one_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp z)]
    exact (mul_le_mul_of_nonneg_left (hb' z) (hp z)).trans_eq (by ring)
  let b := a + 1 + (v : ℝ)⁻¹
  have hbnonneg : 0 ≤ b := by dsimp only [b]; positivity
  obtain ⟨_, _, hb₁⟩ := weighted_density_integrals (ι := ι) b (v : ℝ) hbnonneg hvR
  have hmajor : Integrable (fun z => (K / (v : ℝ)) * (p z * Real.exp (b * S z))) :=
    ((hb₁ v hvR le_rfl).1.1).const_mul _
  have hbound (z : ι → ℝ) (t : ℝ) (ht : t ∈ Metric.ball 0 1) :
      ‖F' t z‖ ≤ (K / (v : ℝ)) * (p z * Real.exp (b * S z)) := by
    have ht' : |t| ≤ 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ((Metric.mem_ball.mp ht).le)
    have hcoef : |z i - t| ≤ Real.exp (S z) :=
      (abs_sub _ _).trans ((add_le_add (hS z) ht').trans (Real.add_one_le_exp _))
    have hexp : t * z i / (v : ℝ) - t ^ 2 / (2 * v) ≤ S z / (v : ℝ) := by
      have htzi : t * z i ≤ S z := (le_abs_self _).trans
        ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ht').trans (hS z)))
      exact (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right htzi hv.le)
    dsimp only [F', F]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < (v : ℝ) from hv), Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_of_nonneg (hp z)]
    calc
      _ ≤ (Real.exp (S z) / (v : ℝ)) *
          (Real.exp (S z / (v : ℝ)) * p z * (K * Real.exp (a * S z))) := by
        gcongr
        · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hp z)) (norm_nonneg _)
        · exact mul_nonneg (Real.exp_nonneg _) (hp z)
        · exact hp z
        · exact hb' z
      _ = _ := by
        dsimp only [b]
        rw [show (a + 1 + (v : ℝ)⁻¹) * S z = S z + S z / (v : ℝ) + a * S z by ring,
          Real.exp_add, Real.exp_add]
        ring
  have hd (z : ι → ℝ) (t : ℝ) : HasDerivAt (fun s => F s z) (F' t z) t := by
    have hd₀ := ((((hasDerivAt_id t).mul_const (z i)).div_const (v : ℝ)).sub
      (((hasDerivAt_id t).pow 2).div_const (2 * v))).exp
    convert! (hd₀.mul_const (p z)).mul_const (f (x + WithLp.toLp 2 z)) using 1
    dsimp only [F, F', Pi.sub_apply, Pi.pow_apply, id_eq]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one]
    ring
  obtain ⟨hdi, hdint⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F')
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hval (hdc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ hbound) hmajor (ae_of_all _ fun z t _ => hd z t)
  -- Translate the volume variable so the test stays fixed during differentiation.
  have hfun (t : ℝ) : (∫ z, F t z) =
      ∫ z, f (x + t • EuclideanSpace.single i 1 + z)
        ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)) := by
    rw [integral_density v hv]
    calc
      _ = ∫ z : ι → ℝ, p (z - t • (Pi.single i (1 : ℝ) : ι → ℝ)) * f (x + WithLp.toLp 2 z) := by
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [show p (z - t • (Pi.single i (1 : ℝ) : ι → ℝ)) = _ from density_shift v i z t]
      _ = ∫ z : ι → ℝ, p z * f (x + t • EuclideanSpace.single i 1 + WithLp.toLp 2 z) := by
        rw [← integral_add_left_eq_self
          (fun z : ι → ℝ => p (z - t • (Pi.single i (1 : ℝ) : ι → ℝ)) *
            f (x + WithLp.toLp 2 z))
          (t • (Pi.single i (1 : ℝ) : ι → ℝ))]
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [add_sub_cancel_left]
        congr 2
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
          Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        ring
      _ = _ := rfl
  have hder : (∫ z, F' 0 z) =
      ∫ z : EuclideanSpace ℝ ι, (z i / (v : ℝ)) * f (x + z)
        ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)) := by
    rw [integral_density v hv]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [F', F, p]
    simp only [sub_zero, zero_mul, zero_div, zero_pow two_ne_zero, Real.exp_zero,
      one_mul]
    ring
  have hfi : Integrable (fun z => f (x + z))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) := by
    apply (integrable_iff_density v hv _).mpr
    simpa only [F, zero_mul, zero_div, zero_pow two_ne_zero, sub_zero, Real.exp_zero,
      one_mul] using hval
  have hfdi : Integrable (fun z : EuclideanSpace ℝ ι => (z i / (v : ℝ)) * f (x + z))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) := by
    apply (integrable_iff_density v hv _).mpr
    apply hdi.congr (ae_of_all _ fun z => ?_)
    dsimp only [F', F, p]
    simp only [sub_zero, zero_mul, zero_div, zero_pow two_ne_zero, Real.exp_zero, one_mul]
    ring
  refine ⟨hfi, hfdi, ?_⟩
  rw [hder] at hdint
  exact hdint.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hfun t).symm)


/-- The density absorption estimate gives a locally uniform inverse-square-root
bound for the heat derivative of every exponentially bounded continuous test.
This is the time majorant in [BI-4.6], before integration in time. -/
theorem integral_coordinate_bound (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : ℝ≥0), 0 < v → (v : ℝ) ≤ T →
      ∀ (f : EuclideanSpace ℝ ι → ℝ), Continuous f →
      ∀ C : ℝ, 0 ≤ C → (∀ z, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) →
      ∀ (x : EuclideanSpace ℝ ι) (i : ι),
      Integrable (fun z : EuclideanSpace ℝ ι => (z i / (v : ℝ)) * f (x + z))
        (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) ∧
      ‖∫ z : EuclideanSpace ℝ ι, (z i / (v : ℝ)) * f (x + z)
        ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))‖ ≤
        (C * Real.exp (a * ‖x‖) * K) / Real.sqrt v := by
  obtain ⟨K, hK, hbK⟩ := weighted_density_integrals (ι := ι) a T ha hT
  refine ⟨K, hK, fun v hv hvT f hf C hC hb x i => ?_⟩
  have hdi := (hasDerivAt_integral v hv f hf C a hC ha hb x i).2.1
  refine ⟨hdi, ?_⟩
  rw [integral_density v hv]
  let B := C * Real.exp (a * ‖x‖)
  have hb' (z : ι → ℝ) : ‖f (x + WithLp.toLp 2 z)‖ ≤ B * Real.exp (a * ∑ j, |z j|) := by
    calc
      _ ≤ C * Real.exp (a * ‖x + WithLp.toLp 2 z‖) := hb _
      _ ≤ C * Real.exp (a * (‖x‖ + ∑ j, |z j|)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add_right (norm_toLp_le_sum z) _)) ha)) hC
      _ = _ := by rw [mul_add, Real.exp_add, ← mul_assoc]
  have hmajor := ((hbK v hv hvT).2 i).1.const_mul B
  change Integrable (fun z : ι → ℝ => B * ((|z i| / (v : ℝ) *
    ∏ j, gaussianPDFReal 0 v (z j)) * Real.exp (a * ∑ j, |z j|))) at hmajor
  calc
    _ ≤ ∫ z : ι → ℝ, B * ((|z i| / (v : ℝ) * ∏ j, gaussianPDFReal 0 v (z j)) *
        Real.exp (a * ∑ j, |z j|)) := by
      apply norm_integral_le_of_norm_le hmajor (ae_of_all _ fun z => ?_)
      have hp : 0 ≤ ∏ j, gaussianPDFReal 0 v (z j) :=
        Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg 0 v (z j)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp, Real.norm_eq_abs,
        abs_div, abs_of_pos (show 0 < (v : ℝ) from hv)]
      change (∏ j, gaussianPDFReal 0 v (z j)) * (|z i| / (v : ℝ) * ‖f (x + WithLp.toLp 2 z)‖) ≤ _
      calc
        _ ≤ (∏ j, gaussianPDFReal 0 v (z j)) *
            (|z i| / (v : ℝ) * (B * Real.exp (a * ∑ j, |z j|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb' z)
            (div_nonneg (abs_nonneg _) hv.le)) hp
        _ = _ := by ring
    _ = B * ∫ z : ι → ℝ, (|z i| / (v : ℝ) * ∏ j, gaussianPDFReal 0 v (z j)) *
        Real.exp (a * ∑ j, |z j|) := integral_const_mul _ _
    _ ≤ B * (K / Real.sqrt v) :=
      mul_le_mul_of_nonneg_left ((hbK v hv hvT).2 i).2 (mul_nonneg hC (Real.exp_nonneg _))
    _ = _ := by ring

/-- Density transport preserves integrability and the literal Gaussian integral;
the positive-time heat representation used in [BI-4.6]. -/
theorem integral_eq_density (v : ℝ≥0) (hv : 0 < v)
    (f : EuclideanSpace ℝ ι → ℝ)
    (hf : Integrable f (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)))) :
    Integrable (fun z : ι → ℝ => (∏ j, gaussianPDFReal 0 v (z j)) * f (WithLp.toLp 2 z)) ∧
    (∫ z, f z ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ∫ z : ι → ℝ, (∏ j, gaussianPDFReal 0 v (z j)) * f (WithLp.toLp 2 z) :=
  ⟨(integrable_iff_density v hv f).mp hf, integral_density v hv f⟩

end PathLaws.HeatConvolution
