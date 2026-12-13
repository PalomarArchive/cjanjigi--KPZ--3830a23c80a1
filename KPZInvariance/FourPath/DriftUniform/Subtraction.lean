module

public import KPZInvariance.FourPath.DriftUniform.HeatPotential

@[expose] public section

/-! # Absolute integrability and short-time subtraction, [BI-4.6] -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZInvariance

/-- A continuous function with the partition's exponential envelope gives
an absolutely integrable differentiated heat integral on the time slab;
this justifies the signed subtraction in [BI-4.6]. -/
theorem fourPath_kernel_product_integrable (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ε : {a : ℝ // 0 < a}), (ε : ℝ) ≤ 1 →
    ∀ (H : Iic T → EuclideanSpace ℝ (Fin 4) → ℝ),
    Continuous (fun p : Iic T × EuclideanSpace ℝ (Fin 4) => H p.1 p.2) →
    ∀ P : ℝ, 0 ≤ P →
    (∀ r x, 0 ≤ H r x ∧ H r x ≤ P * Real.exp (2 * ∑ j : Fin 4, |x j|)) →
    ∀ (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
    let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
      GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
        fourPathPotential φ ε (x - WithLp.toLp 2 z) *
        H ⟨q - v.1.toNNReal, (tsub_le_self : q - v.1.toNNReal ≤ q).trans hq⟩
          (x - WithLp.toLp 2 z)
    (∀ v : Ioi (0 : ℝ), v.1 ≤ (q : ℝ) → Integrable (F v) ∧
      (∫ z, |F v z|) ≤ (P * Real.exp (2 * ∑ j : Fin 4, |x j|) * K) *
        ((1 / Real.sqrt v.1) * min (1 / Real.sqrt v.1) (ε : ℝ)⁻¹)) ∧
    IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, F v z)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
    IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |F v z|)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := by
  obtain ⟨K, hK, hk⟩ := fourPath_potential_heat_bounds_provider T hT φ
  refine ⟨K, hK, ?_⟩
  intro ε hε H hc P hP hb q hq x i
  obtain ⟨L, hL, hl⟩ := fourPath_heat_time_log_bound_provider T hT
  let r := fun v : Ioi (0 : ℝ) =>
    (⟨q - v.1.toNNReal, (tsub_le_self : q - v.1.toNNReal ≤ q).trans hq⟩ : Iic T)
  let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) * H (r v) (x - WithLp.toLp 2 z)
  let A := P * Real.exp (2 * ∑ j : Fin 4, |x j|)
  let f := fun v : ℝ => (1 / Real.sqrt v) * min (1 / Real.sqrt v) (ε : ℝ)⁻¹
  have hA : 0 ≤ A := mul_nonneg hP (Real.exp_pos _).le
  have hr : Continuous r := by fun_prop
  have hVcont := (fourPathPotential_smooth_provider φ ε hε).continuous
  have hρ : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) =>
      GaussianAnalysis.productGaussianDensityDeriv p.1.1 p.1.2 i p.2) := by
    unfold GaussianAnalysis.productGaussianDensityDeriv GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hFm : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => F p.1 p.2) := by
    apply (hρ.mul (hVcont.measurable.comp (by fun_prop))).mul
    exact hc.measurable.comp ((hr.measurable.comp measurable_fst).prodMk (by fun_prop))
  have hreflect (z : Fin 4 → ℝ) : fourPathPotential φ ε (x - WithLp.toLp 2 z) =
      fourPathPotential φ ε (-x + WithLp.toLp 2 z) := by
    calc
      _ = fourPathPotential φ ε (-(x - WithLp.toLp 2 z)) :=
        (DriftUniformAux.potential_neg φ ε _).symm
      _ = _ := congrArg (fourPathPotential φ ε) (by abel)
  -- Use the partition envelope in each positive-time spatial kernel.
  have hinner (v : Ioi (0 : ℝ)) (hvq : v.1 ≤ (q : ℝ)) :
      Integrable (F v) ∧ (∫ z, |F v z|) ≤ A * K * f v.1 := by
    have hvT : v.1 ≤ (T : ℝ) := hvq.trans (show (q : ℝ) ≤ T from hq)
    have hh := ((hk ε hε v.1 v.2 hvT (-x)).2.2 i)
    simp_rw [← hreflect] at hh
    have hcont : Continuous (H (r v)) := hc.comp (continuous_const.prodMk continuous_id)
    have hbabs (y) : |H (r v) y| ≤ P * Real.exp (2 * ∑ j : Fin 4, |y j|) := by
      rw [abs_of_nonneg (hb _ _).1]
      exact (hb _ _).2
    have hp := DriftUniformAux.kernel_exp_majorant φ ε hε v.1 v.2 x i (H (r v)) hcont P hP hbabs
      ((K / Real.sqrt v.1) * min (1 / Real.sqrt v.1) (ε : ℝ)⁻¹) hh.1 hh.2.1
    refine ⟨hp.1, ?_⟩
    convert hp.2 using 1
    dsimp only [A, f]
    ring
  -- Integrate the resulting fixed-scale time majorant.
  have hti := (DriftUniformAux.heat_time_map q).integrable_comp_of_integrable (hl ε hε q hq).1
  have hmajor : Integrable (fun v : Ioi (0 : ℝ) => A * K * f v.1)
      (fourPathHeatTimeMeasure.restrict {v | v.1 ≤ (q : ℝ)}) := hti.const_mul (A * K)
  have hmabs : AEStronglyMeasurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => |F p.1 p.2|)
      (fourPathHeatTimeMeasure.prod volume) := by
    simpa only [Real.norm_eq_abs] using hFm.aestronglyMeasurable.norm
  have houterAbs : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |F v z|)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := by
    apply hmajor.mono' hmabs.integral_prod_right'.restrict
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_subtype_coe measurable_const)] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => abs_nonneg (F v z))]
    exact (hinner v hv).2
  have houter : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, F v z)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure :=
    houterAbs.mono' hFm.aestronglyMeasurable.integral_prod_right'.restrict
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (F v))
  exact ⟨hinner, houter, houterAbs⟩

/-- The differentiated Duhamel integral splits after subtracting
`H(q-v,x)` inside its spatial convolution; [BI-4.6]. All signed
integrals are absolutely justified. Positive heat times avoid assigning
a value to a singular heat kernel at zero. The free term has its literal
Gaussian integrability and finiteness guards. -/
theorem fourPath_short_time_subtraction_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0
            (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ)))),
          PathLaws.IsBrownianVectorOn ℱ 1 T
            (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
          let H := fun q x => (PathLaws.feynmanKac μ D q x).toReal
          (∀ q : ℝ≥0, q ≤ T →
            Differentiable ℝ (H q) ∧
            ∀ x : EuclideanSpace ℝ (Fin 4),
              (∀ w, Integrable
                (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
                (PathLaws.occupationTimeMeasure q)) ∧
              Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
              PathLaws.feynmanKac μ D q x ≠ ∞ ∧ 1 ≤ H q x) ∧
          ∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
            Integrable (fun z => Real.exp (fourPathTerminalLog φ ε (x + z)))
              (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) ∧
            fourPathFreeHeat φ ε q x ≠ ∞ ∧
            ∀ i : Fin 4,
              let K := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
                  fourPathPotential φ ε (x - WithLp.toLp 2 z)
              let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                K v z * H (q - v.1.toNNReal) (x - WithLp.toLp 2 z)
              let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                K v z * (H (q - v.1.toNNReal) (x - WithLp.toLp 2 z) -
                  H (q - v.1.toNNReal) x)
              (∀ v : Ioi (0 : ℝ), v.1 ≤ (q : ℝ) →
                Integrable (K v) ∧ Integrable (F v) ∧ Integrable (B v) ∧
                fourPathHeatPotential φ ε v x ≠ ∞ ∧
                (∫ z, F v z) = (∫ z, B v z) +
                  H (q - v.1.toNNReal) x *
                    fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
                      (EuclideanSpace.basisFun (Fin 4) ℝ i)) ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, F v z)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |F v z|)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |B v z|)
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              IntegrableOn (fun v : Ioi (0 : ℝ) =>
                H (q - v.1.toNNReal) x *
                  fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
                    (EuclideanSpace.basisFun (Fin 4) ℝ i))
                {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
              fderiv ℝ (H q) x (EuclideanSpace.basisFun (Fin 4) ℝ i) =
                fderiv ℝ (fun y => (fourPathFreeHeat φ ε q y).toReal) x
                  (EuclideanSpace.basisFun (Fin 4) ℝ i) +
                ∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)},
                  (∫ z, F v z) ∂fourPathHeatTimeMeasure := by
  obtain ⟨P, hP, hp⟩ := fourPath_uniform_partition_bound_provider T hT φ
  obtain ⟨Q, hQ, hfree⟩ := fourPath_free_heat_gradient_bound_provider T hT φ
  obtain ⟨C, hC, hpot⟩ := fourPath_heat_potential_gradient_time_bound_provider φ
  obtain ⟨K₀, hK₀, hkernel⟩ := fourPath_kernel_product_integrable T hT φ
  intro ε hε
  obtain ⟨data, hV, hG, hI, hR, hd⟩ := hp ε hε
  refine ⟨data, hV, hG, hI, hR, ?_⟩
  intro μ ℱ hBrown
  let H := fun q x => (PathLaws.feynmanKac μ data q x).toReal
  have hpart := hd μ ℱ hBrown
  have hreg (q : ℝ≥0) (hq : q ≤ T) :=
    (PathLaws.feynmanKac_spatial_derivatives_provider μ ℱ T data hBrown q hq 0 0 0).2.1
  have hcH := (PathLaws.FeynmanKacRegularityInternal.feynmanKac_jet_continuity data hBrown).1
  have hbound (r : Iic T) (y : EuclideanSpace ℝ (Fin 4)) :
      0 ≤ H r.1 y ∧ H r.1 y ≤ P * Real.exp (2 * ∑ j : Fin 4, |y j|) :=
    ⟨ENNReal.toReal_nonneg, (hpart r.1 r.2 y).2.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · intro q hq
    exact ⟨(hreg q hq).differentiable (by norm_num), fun x =>
      ⟨(hpart q hq x).1, (hpart q hq x).2.1, (hpart q hq x).2.2.1,
        (hpart q hq x).2.2.2.2.1⟩⟩
  intro q hq x
  have hfr := hfree ε hε q hq
  refine ⟨hfr.1 x, (hfr.2.1 x).2.1, ?_⟩
  intro i
  let K := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z)
  let r := fun v : Ioi (0 : ℝ) =>
    (⟨q - v.1.toNNReal, (tsub_le_self : q - v.1.toNNReal ≤ q).trans hq⟩ : Iic T)
  let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) => K v z * H (r v).1 (x - WithLp.toLp 2 z)
  let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    K v z * (H (r v).1 (x - WithLp.toLp 2 z) - H (r v).1 x)
  let ν := fourPathHeatTimeMeasure.restrict {v : Ioi (0 : ℝ) | v.1 ≤ (q : ℝ)}
  have hr : Continuous r := by fun_prop
  have hVcont := (fourPathPotential_smooth_provider φ ε hε).continuous
  have hρ : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) =>
      GaussianAnalysis.productGaussianDensityDeriv p.1.1 p.1.2 i p.2) := by
    unfold GaussianAnalysis.productGaussianDensityDeriv GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hKm : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => K p.1 p.2) :=
    hρ.mul (hVcont.measurable.comp (by fun_prop))
  have hmap : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) =>
      (r p.1, x - WithLp.toLp 2 p.2)) := by fun_prop
  have hmapx : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => (r p.1, x)) := by fun_prop
  have hHm := hcH.measurable.comp hmap
  have hHxm := hcH.measurable.comp hmapx
  have hBm : AEStronglyMeasurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => B p.1 p.2)
      (fourPathHeatTimeMeasure.prod volume) := (hKm.mul (hHm.sub hHxm)).aestronglyMeasurable
  have habs := hkernel ε hε (fun r y => H r.1 y)
    hcH P hP.le hbound q hq x i
  have hFi (v : Ioi (0 : ℝ)) (hv : v.1 ≤ (q : ℝ)) : Integrable (F v) := (habs.1 v hv).1
  have hKi (v : Ioi (0 : ℝ)) : Integrable (K v) := (hpot ε hε).2.2.1 v x i |>.1
  have hBi (v : Ioi (0 : ℝ)) (hv : v.1 ≤ (q : ℝ)) : Integrable (B v) :=
    ((hFi v hv).sub ((hKi v).mul_const (H (r v).1 x))).congr (ae_of_all _ fun z => by
      dsimp only [F, B, Pi.sub_apply]
      ring)
  -- Subtract the spatially constant partition value inside the convolution.
  have hsplit (v : Ioi (0 : ℝ)) (hv : v.1 ≤ (q : ℝ)) :
      (∫ z, F v z) = (∫ z, B v z) + H (r v).1 x *
        fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
          (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    calc
      _ = ∫ z, B v z + K v z * H (r v).1 x := integral_congr_ae (ae_of_all _ fun z => by
        dsimp only [B, F]; ring)
      _ = (∫ z, B v z) + (∫ z, K v z) * H (r v).1 x := by
        rw [integral_add (hBi v hv) ((hKi v).mul_const _), integral_mul_const]
      _ = _ := by rw [← (hpot ε hε).2.2.1 v x i |>.2, mul_comm]
  have hFabs : Integrable (fun v => ∫ z, |F v z|) ν := habs.2.2
  have hFo : Integrable (fun v => ∫ z, F v z) ν := habs.2.1
  let A := P * Real.exp (2 * ∑ j : Fin 4, |x j|)
  have hA : 0 ≤ A := mul_nonneg hP.le (Real.exp_pos _).le
  have hBbound (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) : |B v z| ≤ (1 + A) * |F v z| := by
    have hy := (hpart (r v).1 (r v).2 (x - WithLp.toLp 2 z)).2.2.2.2.1
    have hx := (hpart (r v).1 (r v).2 x).2.2.2.2.1
    change 1 ≤ H (r v).1 (x - WithLp.toLp 2 z) at hy
    change 1 ≤ H (r v).1 x at hx
    have hxA : H (r v).1 x ≤ A := (hbound (r v) x).2
    have hxy : H (r v).1 x ≤ A * H (r v).1 (x - WithLp.toLp 2 z) :=
      hxA.trans (le_mul_of_one_le_right hA hy)
    have hdiff : |H (r v).1 (x - WithLp.toLp 2 z) - H (r v).1 x| ≤
        H (r v).1 (x - WithLp.toLp 2 z) + H (r v).1 x := by
      have hh := abs_add_le (H (r v).1 (x - WithLp.toLp 2 z)) (-H (r v).1 x)
      rw [abs_neg, abs_of_nonneg (le_trans zero_le_one hy), abs_of_nonneg (le_trans zero_le_one hx)] at hh
      convert! hh using 1
    change |K v z * (H (r v).1 (x - WithLp.toLp 2 z) - H (r v).1 x)| ≤
      (1 + A) * |K v z * H (r v).1 (x - WithLp.toLp 2 z)|
    rw [abs_mul (K v z) (_ - _), abs_mul (K v z) (H (r v).1 (x - WithLp.toLp 2 z)),
      abs_of_nonneg (le_trans zero_le_one hy)]
    calc
      _ ≤ |K v z| * (H (r v).1 (x - WithLp.toLp 2 z) + H (r v).1 x) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ ≤ |K v z| * (H (r v).1 (x - WithLp.toLp 2 z) + A * H (r v).1 (x - WithLp.toLp 2 z)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hxy _) (abs_nonneg _)
      _ = _ := by ring
  have hBabs : Integrable (fun v => ∫ z, |B v z|) ν := by
    apply (hFabs.const_mul (1 + A)).mono'
      (by simpa only [Real.norm_eq_abs] using hBm.norm.integral_prod_right'.restrict)
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_subtype_coe measurable_const)] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => abs_nonneg (B v z)),
      ← integral_const_mul]
    exact integral_mono (hBi v hv).abs ((hFi v hv).abs.const_mul _) (hBbound v)
  have hBo : Integrable (fun v => ∫ z, B v z) ν :=
    hBabs.mono' hBm.integral_prod_right'.restrict (ae_of_all _ fun v => by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (B v))
  have hco : Integrable (fun v : Ioi (0 : ℝ) => H (r v).1 x *
      fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)) ν := by
    apply (hFo.sub hBo).congr
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_subtype_coe measurable_const)] with v hv
    exact sub_eq_of_eq_add ((hsplit v hv).trans (add_comm _ _))
  refine ⟨fun v hv => ⟨hKi v, hFi v hv, hBi v hv, (hpot ε hε).1 v x |>.2.1, hsplit v hv⟩,
    hFo, hBo, hFabs, hBabs, hco, ?_⟩
  -- Transfer P17's differentiated Duhamel identity to the positive-time carrier.
  have hduh := PathLaws.feynmanKac_duhamel_fderiv_provider μ ℱ T data hBrown q hq x i
  let J := fun v : ℝ => ∫ z : EuclideanSpace ℝ (Fin 4),
    (z i / v) * data.potential (x + z) * H (q - v.toNNReal) (x + z)
      ∂multivariateGaussian 0 (v • (1 : Matrix (Fin 4) (Fin 4) ℝ))
  have hJi : Integrable (fun u : Iic q => J u.1)
      ((PathLaws.occupationTimeMeasure q).restrict {u : Iic q | 0 < u.1}) := by
    simpa only [J, Real.toNNReal_coe] using hduh.2.2.2.1
  have ht := DriftUniformAux.positive_time_transfer q J hJi
  have hJ (v : Ioi (0 : ℝ)) (hv : v.1 ≤ (q : ℝ)) : J v.1 = ∫ z, F v z := by
    let u : Iic q := ⟨v.1.toNNReal, (Real.toNNReal_le_iff_le_coe).mpr hv⟩
    have hu : 0 < u.1 := Real.toNNReal_pos.mpr v.2
    have huc : (u.1 : ℝ) = v.1 := Real.coe_toNNReal _ v.2.le
    have hi := hduh.2.2.1 u hu
    change Integrable (fun z : EuclideanSpace ℝ (Fin 4) =>
      (z i / (u.1 : ℝ)) * data.potential (x + z) * H (q - u.1) (x + z))
        (multivariateGaussian 0 ((u.1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) at hi
    rw [huc] at hi
    have hc := (hreg (r v).1 (r v).2).continuous
    have hi' : Integrable (fun z : EuclideanSpace ℝ (Fin 4) =>
        (z i / v.1) * (data.potential (x + z) * H (r v).1 (x + z)))
        (multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ))) := by
      convert! hi using 1
      funext z
      dsimp only [u, r, H]
      ring
    have hs := DriftUniformAux.gaussian_score_reflection v.1 v.2
      (fun y => data.potential y * H (r v).1 y) (by fun_prop) x i hi'
    have hJ' : J v.1 = ∫ z : EuclideanSpace ℝ (Fin 4),
        (z i / v.1) * (data.potential (x + z) * H (r v).1 (x + z))
          ∂multivariateGaussian 0 (v.1 • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by dsimp only [J, r, H]; ring
    apply hJ'.trans (hs.2.trans ?_)
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only [F, K]; rw [hV]; ring
  have htime : (∫ u : Iic q in {u | 0 < u.1}, J u.1 ∂PathLaws.occupationTimeMeasure q) =
      ∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)}, (∫ z, F v z) ∂fourPathHeatTimeMeasure := by
    apply ht.2.symm.trans
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_subtype_coe measurable_const)] with v hv
    exact hJ v hv
  have hGfun : (data.terminalLog : EuclideanSpace ℝ (Fin 4) → ℝ) = fourPathTerminalLog φ ε := funext hG
  have hfreeEq := (hfr.2.2.2 x i).2.1
  have htime' : (∫ u : Iic q in {u | 0 < u.1},
      (∫ z : EuclideanSpace ℝ (Fin 4), (z i / (u.1 : ℝ)) * data.potential (x + z) *
        (PathLaws.feynmanKac μ data (q - u.1) (x + z)).toReal
          ∂multivariateGaussian 0 ((u.1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
            ∂PathLaws.occupationTimeMeasure q) =
      ∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)}, (∫ z, F v z) ∂fourPathHeatTimeMeasure := by
    rw [← htime]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by simp only [J, H, Real.toNNReal_coe]
  rw [hduh.2.2.2.2]
  rw [htime', hGfun, ← hfreeEq]

end KPZInvariance
