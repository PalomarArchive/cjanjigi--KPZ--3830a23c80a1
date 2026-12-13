module

public import KPZInvariance.FourPath.DriftUniform.Subtraction

@[expose] public section

/-! # Weighted-gradient bootstrap and uniform drift bound, [BI-4.6] -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace KPZInvariance

/-- The segment estimate and A8's distance factor give the square-root
short-time bound, uniformly in scale; [BI-4.6]. -/
theorem fourPath_short_gradient_integral (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ H : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
        ∀ q, q ≤ T → Differentiable ℝ (f q)},
      Continuous (fun p : Iic T × EuclideanSpace ℝ (Fin 4) => H.1 p.1.1 p.2) →
      fourPathGradientSup T H ≠ ∞ →
      ∀ (q δ : ℝ≥0), q ≤ T → δ ≤ T →
      ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
        let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
          |GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z| *
            fourPathPotential φ ε (x - WithLp.toLp 2 z) *
            |H.1 (q - v.1.toNNReal) (x - WithLp.toLp 2 z) - H.1 (q - v.1.toNNReal) x|
        (∀ v : Ioi (0 : ℝ), v.1 ≤ ((min q δ : ℝ≥0) : ℝ) → Integrable (B v)) ∧
        IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
          {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)} fourPathHeatTimeMeasure ∧
        (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)},
          (∫ z, B v z) ∂fourPathHeatTimeMeasure) ≤
            C * (fourPathGradientSup T H).toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) *
              Real.sqrt (δ : ℝ) := by
  obtain ⟨K, hK, hk⟩ := fourPath_potential_heat_bounds_provider T hT φ
  refine ⟨2 * K, by positivity, ?_⟩
  intro ε hε H hcH hfin q δ hq hδ x i
  let r := fun v : Ioi (0 : ℝ) =>
    (⟨q - v.1.toNNReal, (tsub_le_self : q - v.1.toNNReal ≤ q).trans hq⟩ : Iic T)
  let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    |GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z| *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) *
      |H.1 (r v).1 (x - WithLp.toLp 2 z) - H.1 (r v).1 x|
  let A := (fourPathGradientSup T H).toReal * Real.exp (2 * ∑ j : Fin 4, |x j|)
  have hA : 0 ≤ A := mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hr : Continuous r := by fun_prop
  have hmap : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) =>
      (r p.1, x - WithLp.toLp 2 p.2)) := by fun_prop
  have hmapx : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => (r p.1, x)) := by fun_prop
  have hdiff := (hcH.measurable.comp hmap).sub (hcH.measurable.comp hmapx)
  have hρ : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) =>
      GaussianAnalysis.productGaussianDensityDeriv p.1.1 p.1.2 i p.2) := by
    unfold GaussianAnalysis.productGaussianDensityDeriv GaussianAnalysis.productGaussianDensity gaussianPDFReal
    fun_prop
  have hV := (fourPathPotential_smooth_provider φ ε hε).continuous
  have hBm : Measurable (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => B p.1 p.2) := by
    have hm := (hρ.norm.mul (hV.measurable.comp (show Measurable
      (fun p : Ioi (0 : ℝ) × (Fin 4 → ℝ) => x - WithLp.toLp 2 p.2) by fun_prop))).mul hdiff.norm
    simp only [Real.norm_eq_abs] at hm
    convert! hm using 1
  have hn (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) : 0 ≤ B v z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (fourPathPotential_nonneg_provider φ ε hε _)) (abs_nonneg _)
  -- Apply the weighted segment estimate to the spatial difference.
  have hinner (v : Ioi (0 : ℝ)) (hv : v.1 ≤ ((min q δ : ℝ≥0) : ℝ)) :
      Integrable (B v) ∧ (∫ z, B v z) ≤ (A * K) * (1 / Real.sqrt v.1) := by
    have hvT : v.1 ≤ (T : ℝ) := hv.trans (show ((min q δ : ℝ≥0) : ℝ) ≤ T from
      (min_le_right q δ).trans hδ)
    have hh := ((hk ε hε v.1 v.2 hvT (-x)).2.2 i)
    have hreflect (z : Fin 4 → ℝ) : fourPathPotential φ ε (-x + WithLp.toLp 2 z) =
        fourPathPotential φ ε (x - WithLp.toLp 2 z) := by
      rw [← DriftUniformAux.potential_neg φ ε (x - WithLp.toLp 2 z)]
      exact congrArg (fourPathPotential φ ε) (by abel)
    simp_rw [hreflect] at hh
    let m := fun z : Fin 4 → ℝ => |GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z| *
      (∑ j : Fin 4, |z j|) * Real.exp (2 * ∑ j : Fin 4, |z j|) *
        fourPathPotential φ ε (x - WithLp.toLp 2 z)
    have hmi : Integrable m := hh.2.2.1
    have hb (z : Fin 4 → ℝ) : B v z ≤ A * m z := by
      have hs := fourPathGradientSup_segment_bound T H hfin (r v).1 (r v).2 x (x - WithLp.toLp 2 z)
      have he : (∑ j : Fin 4, |(x - WithLp.toLp 2 z) j - x j|) = ∑ j : Fin 4, |z j| := by
        apply Finset.sum_congr rfl
        intro j _
        change |(x j - z j) - x j| = |z j|
        rw [sub_sub_cancel_left, abs_neg]
      rw [he] at hs
      convert mul_le_mul_of_nonneg_left hs (mul_nonneg
        (abs_nonneg (GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z))
        (fourPathPotential_nonneg_provider φ ε hε (x - WithLp.toLp 2 z))) using 1
      dsimp only [B, A, m]
      ring
    have hbi : Integrable (B v) := (hmi.const_mul A).mono'
      ((hBm.comp (show Measurable (fun z : Fin 4 → ℝ => (v, z)) by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hn v z)]; exact hb z)
    refine ⟨hbi, ?_⟩
    calc
      _ ≤ ∫ z, A * m z := integral_mono hbi (hmi.const_mul A) hb
      _ = A * ∫ z, m z := integral_const_mul _ _
      _ ≤ A * (K * min (1 / Real.sqrt v.1) (ε : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hh.2.2.2 hA
      _ ≤ A * (K * (1 / Real.sqrt v.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le) hA
      _ = _ := by ring
  -- Integrate the square-root time majorant over the short interval.
  have ht := DriftUniformAux.heat_time_sqrt (min q δ)
  have htEq : (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)},
      1 / Real.sqrt v.1 ∂fourPathHeatTimeMeasure) = 2 * Real.sqrt (min q δ : ℝ≥0) := ht.2
  have hmajor : Integrable (fun v : Ioi (0 : ℝ) => (A * K) * (1 / Real.sqrt v.1))
      (fourPathHeatTimeMeasure.restrict {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)}) := ht.1.const_mul _
  have houter : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
      {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)} fourPathHeatTimeMeasure := by
    apply hmajor.mono' hBm.aestronglyMeasurable.integral_prod_right'.restrict
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_subtype_coe measurable_const)] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hn v))]
    exact (hinner v hv).2
  refine ⟨fun v hv => (hinner v hv).1, houter, ?_⟩
  calc
    _ ≤ ∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)},
        (A * K) * (1 / Real.sqrt v.1) ∂fourPathHeatTimeMeasure := by
      apply integral_mono_ae houter hmajor
      filter_upwards [ae_restrict_mem (measurableSet_le measurable_subtype_coe measurable_const)] with v hv
      exact (hinner v hv).2
    _ = (A * K) * (2 * Real.sqrt (min q δ : ℝ≥0)) := by rw [integral_const_mul, htEq]
    _ ≤ (A * K) * (2 * Real.sqrt δ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show ((min q δ : ℝ≥0) : ℝ) ≤ δ from min_le_right _ _))
        (by norm_num)) (mul_nonneg hA hK.le)
    _ = _ := by dsimp only [A]; ring

/-- On heat times beyond `δ`, the original kernel estimate integrates to
`log(T/δ)` with the uniform partition envelope; [BI-4.6]. -/
theorem fourPath_long_gradient_integral (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∀ (H : Iic T → EuclideanSpace ℝ (Fin 4) → ℝ),
      Continuous (fun p : Iic T × EuclideanSpace ℝ (Fin 4) => H p.1 p.2) →
      ∀ P : ℝ, 0 ≤ P →
      (∀ r x, 0 ≤ H r x ∧ H r x ≤ P * Real.exp (2 * ∑ j : Fin 4, |x j|)) →
      ∀ (q δ : ℝ≥0) (hq : q ≤ T), 0 < δ → δ ≤ T →
      ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
        let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
          GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
            fourPathPotential φ ε (x - WithLp.toLp 2 z) *
            H ⟨q - v.1.toNNReal, (tsub_le_self : q - v.1.toNNReal ≤ q).trans hq⟩
              (x - WithLp.toLp 2 z)
        (∀ v : Ioi (0 : ℝ), v.1 ≤ (q : ℝ) → Integrable (F v)) ∧
        IntegrableOn (fun v : Ioi (0 : ℝ) => |∫ z, F v z|)
          {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure ∧
        (∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)},
          |∫ z, F v z| ∂fourPathHeatTimeMeasure) ≤
            P * Real.exp (2 * ∑ j : Fin 4, |x j|) * C * Real.log ((T : ℝ) / (δ : ℝ)) := by
  obtain ⟨K, hK, hk⟩ := fourPath_kernel_product_integrable T hT φ
  refine ⟨K, hK, ?_⟩
  intro ε hε H hcH P hP hb q δ hq hδ hδT x i
  let r := fun v : Ioi (0 : ℝ) =>
    (⟨q - v.1.toNNReal, (tsub_le_self : q - v.1.toNNReal ≤ q).trans hq⟩ : Iic T)
  let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z) * H (r v) (x - WithLp.toLp 2 z)
  let A := P * Real.exp (2 * ∑ j : Fin 4, |x j|) * K
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have habs := hk ε hε H hcH P hP hb q hq x i
  have hFo : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, F v z)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := habs.2.1
  -- Use the unsplit kernel beyond the time cutoff.
  have hpoint (v : Ioi (0 : ℝ)) (hvq : v.1 ≤ (q : ℝ)) : |∫ z, F v z| ≤ A * (v.1)⁻¹ := by
    have hp : (∫ z, |F v z|) ≤ A * ((1 / Real.sqrt v.1) * min (1 / Real.sqrt v.1) (ε : ℝ)⁻¹) :=
      (habs.1 v hvq).2
    calc
      _ ≤ ∫ z, |F v z| := abs_integral_le_integral_abs
      _ ≤ A * ((1 / Real.sqrt v.1) * min (1 / Real.sqrt v.1) (ε : ℝ)⁻¹) := hp
      _ ≤ A * ((1 / Real.sqrt v.1) * (1 / Real.sqrt v.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hA
      _ = _ := by rw [one_div, ← mul_inv, ← pow_two, Real.sq_sqrt v.2.le]
  -- Integrate the reciprocal-time majorant to obtain the logarithm.
  have ht := DriftUniformAux.heat_time_inv δ T hδ hδT
  have hti : IntegrableOn (fun v : Ioi (0 : ℝ) => (v.1)⁻¹)
      {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)} fourPathHeatTimeMeasure := ht.1
  have hte : (∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)},
      (v.1)⁻¹ ∂fourPathHeatTimeMeasure) = Real.log ((T : ℝ) / (δ : ℝ)) := ht.2
  have hsub : {v : Ioi (0 : ℝ) | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)} ⊆
      {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)} :=
    fun v hv => ⟨hv.1, hv.2.trans (show (q : ℝ) ≤ T from hq)⟩
  have hFa : IntegrableOn (fun v : Ioi (0 : ℝ) => |∫ z, F v z|)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := hFo.abs
  have hlong : IntegrableOn (fun v : Ioi (0 : ℝ) => |∫ z, F v z|)
      {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure :=
    hFa.mono_set (fun _ hv => hv.2)
  have hmajor := (hti.mono_set hsub).const_mul A
  refine ⟨fun v hv => (habs.1 v hv).1, hlong, ?_⟩
  calc
    _ ≤ ∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)},
        A * (v.1)⁻¹ ∂fourPathHeatTimeMeasure := by
      apply integral_mono_ae hlong hmajor
      filter_upwards [ae_restrict_mem (by measurability : MeasurableSet
        {v : Ioi (0 : ℝ) | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)})] with v hv
      exact hpoint v hv.2
    _ = A * ∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (q : ℝ)},
        (v.1)⁻¹ ∂fourPathHeatTimeMeasure := integral_const_mul _ _
    _ ≤ A * ∫ v : Ioi (0 : ℝ) in {v | (δ : ℝ) < v.1 ∧ v.1 ≤ (T : ℝ)},
        (v.1)⁻¹ ∂fourPathHeatTimeMeasure := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hti (ae_of_all _ fun v => inv_nonneg.mpr v.2.le)
        (ae_of_all _ hsub)) hA
    _ = _ := by rw [hte]

/-- The logarithmic estimate first proves `Mε < ∞`. The segment bound
and A8's extra distance factor control the subtracted short-time integral
by `C Mε exp(2|x|₁) sqrt δ`. The remaining terms give the displayed
bootstrap inequality; [BI-4.6]. Its constant precedes ε and δ, so a
single sufficiently small δ absorbs its last term for every scale. -/
theorem fourPath_gradient_bootstrap_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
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
          (∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ (Fin 4),
            (∀ w, Integrable
              (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
              (PathLaws.occupationTimeMeasure q)) ∧
            Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
            PathLaws.feynmanKac μ D q x ≠ ∞ ∧
            1 ≤ H q x ∧ H q x ≤ C * Real.exp (2 * ∑ i : Fin 4, |x i|)) ∧
          ∃ hH : ∀ q, q ≤ T → Differentiable ℝ (H q),
            let M := fourPathGradientSup T ⟨H, hH⟩
            M ≠ ∞ ∧
            (∀ q : ℝ≥0, q ≤ T → ∀ x y : EuclideanSpace ℝ (Fin 4),
              |H q y - H q x| ≤ M.toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) *
                (∑ j : Fin 4, |y j - x j|) *
                Real.exp (2 * ∑ j : Fin 4, |y j - x j|)) ∧
            ∀ δ : ℝ≥0, 0 < δ → δ ≤ T →
              (∀ q : ℝ≥0, q ≤ T → ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
                let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
                  |GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z| *
                    fourPathPotential φ ε (x - WithLp.toLp 2 z) *
                    |H (q - v.1.toNNReal) (x - WithLp.toLp 2 z) -
                      H (q - v.1.toNNReal) x|
                (∀ v : Ioi (0 : ℝ), v.1 ≤ ((min q δ : ℝ≥0) : ℝ) →
                  Integrable (B v)) ∧
                IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
                  {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)} fourPathHeatTimeMeasure ∧
                (∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)},
                  (∫ z, B v z) ∂fourPathHeatTimeMeasure) ≤
                    C * M.toReal * Real.exp (2 * ∑ j : Fin 4, |x j|) *
                      Real.sqrt (δ : ℝ)) ∧
              M.toReal ≤ C * (1 + Real.log ((T : ℝ) / (δ : ℝ))) +
                C * Real.sqrt (δ : ℝ) * M.toReal := by
  obtain ⟨P, hP, hp⟩ := fourPath_logarithmic_gradient_bound_provider T hT φ
  obtain ⟨F₀, hF₀, hf⟩ := fourPath_free_heat_gradient_bound_provider T hT φ
  obtain ⟨A₀, hA₀, ha⟩ := fourPath_heat_potential_gradient_time_bound_provider φ
  obtain ⟨S, hS, hs⟩ := fourPath_short_gradient_integral T hT φ
  obtain ⟨K, hK, hk⟩ := fourPath_long_gradient_integral T hT φ
  let C := P + F₀ + P * A₀ + P * K + S + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hPA : 0 < P * A₀ := mul_pos hP hA₀
  have hPK : 0 < P * K := mul_pos hP hK
  have hPC : P ≤ C := by dsimp only [C]; linarith only [hF₀, hPA, hPK, hS]
  have hSC : S ≤ C := by dsimp only [C]; linarith only [hP, hF₀, hPA, hPK]
  have hbase : F₀ + P * A₀ ≤ C := by dsimp only [C]; linarith only [hP, hPK, hS]
  have hPKC : P * K ≤ C := by dsimp only [C]; linarith only [hP, hF₀, hPA, hS]
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨D, hV, hG, hI, hR, hd⟩ := fourPath_short_time_subtraction_provider T hT φ ε hε
  obtain ⟨D', hV', hG', _, _, hd'⟩ := hp ε hε
  refine ⟨D, hV, hG, hI, hR, ?_⟩
  intro μ ℱ hBrown
  have heq (q : ℝ≥0) (x : EuclideanSpace ℝ (Fin 4)) :
      PathLaws.feynmanKac μ D' q x = PathLaws.feynmanKac μ D q x :=
    DriftUniformAux.feynmanKac_congr D' D
      (fun y => (hV' y).trans (hV y).symm) (fun y => (hG' y).trans (hG y).symm) μ q x
  have hlog := hd' μ ℱ hBrown
  simp_rw [heq] at hlog
  have hsub := hd μ ℱ hBrown
  let H := fun q x => (PathLaws.feynmanKac μ D q x).toReal
  have hH : ∀ q, q ≤ T → Differentiable ℝ (H q) := fun q hq => (hsub.1 q hq).1
  let X := (⟨H, hH⟩ : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
    ∀ q, q ≤ T → Differentiable ℝ (f q)})
  let M := fourPathGradientSup T X
  have hcH := (PathLaws.FeynmanKacRegularityInternal.feynmanKac_jet_continuity D hBrown).1
  have hupper (r : ℝ≥0) (hr : r ≤ T) (y : EuclideanSpace ℝ (Fin 4)) :
      H r y ≤ P * Real.exp (2 * ∑ j : Fin 4, |y j|) := (hlog r hr).2 y |>.2.2.2.2.2.1
  have hbound (r : Iic T) (y : EuclideanSpace ℝ (Fin 4)) :
      0 ≤ H r.1 y ∧ H r.1 y ≤ P * Real.exp (2 * ∑ j : Fin 4, |y j|) :=
    ⟨ENNReal.toReal_nonneg, hupper r.1 r.2 y⟩
  -- The existing logarithmic bound proves finiteness before any absorption.
  have hfin : M ≠ ∞ := fourPathGradientSup_finite T X (P * (1 + |Real.log (ε : ℝ)|))
    (fun q hq x => by
      have hh := (hlog q hq).2 x |>.2.2.2.2.2.2.1
      convert hh using 1
      ring)
  refine ⟨?_, hH, hfin, ?_, ?_⟩
  · intro q hq x
    have hh := (hsub.1 q hq).2 x
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2,
      (hupper q hq x).trans (mul_le_mul_of_nonneg_right hPC (Real.exp_pos _).le)⟩
  · exact fun q hq x y => fourPathGradientSup_segment_bound T X hfin q hq x y
  intro δ hδ hδT
  have hlogδ : 0 ≤ Real.log ((T : ℝ) / (δ : ℝ)) := Real.log_nonneg
    ((one_le_div (show (0 : ℝ) < δ from hδ)).mpr (show (δ : ℝ) ≤ T from hδT))
  refine ⟨?_, ?_⟩
  · intro q hq x i
    have hh := hs ε hε X hcH hfin q δ hq hδT x i
    refine ⟨hh.1, hh.2.1, hh.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSC ENNReal.toReal_nonneg)
        (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  let Z := C * (1 + Real.log ((T : ℝ) / (δ : ℝ))) + C * Real.sqrt (δ : ℝ) * M.toReal
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  apply fourPathGradientSup_toReal_le T X Z hZ
  intro q hq x i
  let E := Real.exp (2 * ∑ j : Fin 4, |x j|)
  have hE : 0 < E := Real.exp_pos _
  let k := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z *
      fourPathPotential φ ε (x - WithLp.toLp 2 z)
  let F := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    k v z * H (q - v.1.toNNReal) (x - WithLp.toLp 2 z)
  let B := fun (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) =>
    k v z * (H (q - v.1.toNNReal) (x - WithLp.toLp 2 z) - H (q - v.1.toNNReal) x)
  let D₀ := fun v : Ioi (0 : ℝ) => H (q - v.1.toNNReal) x *
    fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
      (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let A := {v : Ioi (0 : ℝ) | v.1 ≤ ((min q δ : ℝ≥0) : ℝ)}
  have hAm : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  have hAsub : A ⊆ {v : Ioi (0 : ℝ) | v.1 ≤ (q : ℝ)} :=
    fun _ hv => hv.trans (show ((min q δ : ℝ≥0) : ℝ) ≤ q from min_le_left _ _)
  have hdata := (hsub.2 q hq x).2.2 i
  have hFi : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, F v z)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := hdata.2.1
  have hBi : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, B v z)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := hdata.2.2.1
  have hDi : IntegrableOn D₀ {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := hdata.2.2.2.2.2.1
  -- Apply the segment estimate to the short-time spatial difference.
  have hshort := hs ε hε X hcH hfin q δ hq hδT x i
  have hBabsEq (v : Ioi (0 : ℝ)) (z : Fin 4 → ℝ) : |B v z| =
      |GaussianAnalysis.productGaussianDensityDeriv v.1 v.2 i z| *
        fourPathPotential φ ε (x - WithLp.toLp 2 z) *
        |H (q - v.1.toNNReal) (x - WithLp.toLp 2 z) - H (q - v.1.toNNReal) x| := by
    dsimp only [B, k]
    rw [abs_mul, abs_mul, abs_of_nonneg (fourPathPotential_nonneg_provider φ ε hε _)]
  have hBabsI : IntegrableOn (fun v : Ioi (0 : ℝ) => ∫ z, |B v z|) A fourPathHeatTimeMeasure :=
    hshort.2.1.congr (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun z => (hBabsEq v z).symm))
  have hBnorm : IntegrableOn (fun v : Ioi (0 : ℝ) => |∫ z, B v z|)
      {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := hBi.abs
  have hshortBound : (∫ v in A, |∫ z, B v z| ∂fourPathHeatTimeMeasure) ≤
      S * M.toReal * E * Real.sqrt (δ : ℝ) := by
    apply (integral_mono (hBnorm.mono_set hAsub) hBabsI
      (fun _ => abs_integral_le_integral_abs)).trans
    have he : (∫ v in A, (∫ z, |B v z|) ∂fourPathHeatTimeMeasure) = _ :=
      integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun z => hBabsEq v z))
    exact he.trans_le hshort.2.2
  -- P8 controls the subtracted constant value by the partition envelope.
  have hpot := (ha ε hε).2.2.2 x i
  let g := fun v : Ioi (0 : ℝ) => |fderiv ℝ (fun y => (fourPathHeatPotential φ ε v y).toReal) x
    (EuclideanSpace.basisFun (Fin 4) ℝ i)|
  have hgi : Integrable g fourPathHeatTimeMeasure := hpot.1
  have hDnorm : IntegrableOn (fun v => |D₀ v|) {v | v.1 ≤ (q : ℝ)} fourPathHeatTimeMeasure := hDi.abs
  have hcorrBound : (∫ v in A, |D₀ v| ∂fourPathHeatTimeMeasure) ≤ (P * E) * A₀ := by
    calc
      _ ≤ ∫ v in A, (P * E) * g v ∂fourPathHeatTimeMeasure := by
        apply setIntegral_mono_on (hDnorm.mono_set hAsub) (hgi.const_mul (P * E)).restrict hAm
        intro v _
        dsimp only [D₀, g]
        have hHn : 0 ≤ H (q - v.1.toNNReal) x := ENNReal.toReal_nonneg
        rw [abs_mul, abs_of_nonneg hHn]
        exact mul_le_mul_of_nonneg_right (hupper _ ((tsub_le_self : q - v.1.toNNReal ≤ q).trans hq) x)
          (abs_nonneg _)
      _ = (P * E) * ∫ v in A, g v ∂fourPathHeatTimeMeasure := integral_const_mul _ _
      _ ≤ (P * E) * ∫ v, g v ∂fourPathHeatTimeMeasure := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hgi (ae_of_all _ fun v => abs_nonneg _)) (mul_nonneg hP.le hE.le)
      _ ≤ (P * E) * A₀ := mul_le_mul_of_nonneg_left hpot.2 (mul_nonneg hP.le hE.le)
  -- The unsplit kernel is used on the long-time part.
  have hlong := hk ε hε (fun r y => H r.1 y) hcH P hP.le hbound q δ hq hδ hδT x i
  have hsplit := DriftUniformAux.heat_integral_split_bound q δ
    (fun v => ∫ z, F v z) (fun v => ∫ z, B v z) D₀ hFi hBi hDi
    (fun v hv => (hdata.1 v hv).2.2.2.2)
    (S * M.toReal * E * Real.sqrt (δ : ℝ)) ((P * E) * A₀)
    (P * E * K * Real.log ((T : ℝ) / (δ : ℝ))) hshortBound hcorrBound hlong.2.2
  have hsplit' : |∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)},
      (∫ z, F v z) ∂fourPathHeatTimeMeasure| ≤
      S * M.toReal * E * Real.sqrt (δ : ℝ) + (P * E) * A₀ +
        P * E * K * Real.log ((T : ℝ) / (δ : ℝ)) := hsplit
  have hfree := (hf ε hε q hq).2.2.2 x i |>.2.2
  rw [hdata.2.2.2.2.2.2]
  calc
    _ ≤ |fderiv ℝ (fun y => (fourPathFreeHeat φ ε q y).toReal) x
        (EuclideanSpace.basisFun (Fin 4) ℝ i)| +
        |∫ v : Ioi (0 : ℝ) in {v | v.1 ≤ (q : ℝ)}, (∫ z, F v z) ∂fourPathHeatTimeMeasure| := abs_add_le _ _
    _ ≤ F₀ * E + (S * M.toReal * E * Real.sqrt (δ : ℝ) + (P * E) * A₀ +
        P * E * K * Real.log ((T : ℝ) / (δ : ℝ))) := add_le_add hfree hsplit'
    _ = (F₀ + P * A₀) * E + (P * K) * E * Real.log ((T : ℝ) / (δ : ℝ)) +
        S * Real.sqrt (δ : ℝ) * M.toReal * E := by ring
    _ ≤ C * E + C * E * Real.log ((T : ℝ) / (δ : ℝ)) +
        C * Real.sqrt (δ : ℝ) * M.toReal * E := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hbase hE.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPKC hE.le) hlogδ))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSC (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg) hE.le)
    _ = Z * E := by dsimp only [Z]; ring

/-- Absorb the short-time contribution and divide by H ≥ 1 to obtain
`‖U_q(x)‖ ≤ C exp(2|x|₁)`, uniformly in scale and on the closed time
slab; [BI-4.6]. All regularity, path integrability and partition guards
are conclusions. K13 applies this at `q = T-v` and the four path positions
in [BI-4.8], with the same constant for all positions and times. -/
theorem fourPath_uniform_drift_bound_provider
    (T : ℝ≥0) (hT : 0 < T) (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, (ε : ℝ) ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        D.growthIntercept = 0 ∧ D.growthRate = 2 ∧
        ∀ (μ : Measure (Fin 4 → C(ℝ≥0, ℝ)))
          (ℱ : Filtration ℝ≥0
            (inferInstance : MeasurableSpace (Fin 4 → C(ℝ≥0, ℝ)))),
          PathLaws.IsBrownianVectorOn ℱ 1 T
            (fun u w => PathLaws.brownianVectorEval u.1 w) μ →
          ∀ q : ℝ≥0, q ≤ T →
            ContDiff ℝ 2 (fun y => (PathLaws.feynmanKac μ D q y).toReal) ∧
            ∀ x : EuclideanSpace ℝ (Fin 4),
              (∀ w, Integrable
                (fun u : Iic q => D.potential (x + PathLaws.brownianVectorEval u.1 w))
                (PathLaws.occupationTimeMeasure q)) ∧
              Integrable (PathLaws.feynmanKacWeight D q x) μ ∧
              PathLaws.feynmanKac μ D q x ≠ ∞ ∧
              (PathLaws.feynmanKac μ D q x).toReal =
                ∫ w, PathLaws.feynmanKacWeight D q x w ∂μ ∧
              1 ≤ (PathLaws.feynmanKac μ D q x).toReal ∧
              (PathLaws.feynmanKac μ D q x).toReal ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) ∧
              ‖fderiv ℝ (fun y => (PathLaws.feynmanKac μ D q y).toReal) x‖ ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) ∧
              ‖gradient (fun y => Real.log (PathLaws.feynmanKac μ D q y).toReal) x‖ ≤
                C * Real.exp (2 * ∑ i : Fin 4, |x i|) := by
  obtain ⟨P, hP, hp⟩ := fourPath_gradient_bootstrap_provider T hT φ
  let a : ℝ≥0 := ⟨((2 * P)⁻¹) ^ 2, sq_nonneg _⟩
  let δ := min T a
  have ha : 0 < (2 * P)⁻¹ := inv_pos.mpr (by positivity)
  have hδ : 0 < δ := lt_min hT (show (0 : ℝ≥0) < a from sq_pos_of_pos ha)
  have hδT : δ ≤ T := min_le_left _ _
  -- Choose one scale-independent short-time cutoff and absorb its coefficient.
  have hcoeff : P * Real.sqrt (δ : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ P * Real.sqrt (((2 * P)⁻¹) ^ 2) := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (show (δ : ℝ) ≤ ((2 * P)⁻¹) ^ 2 from min_le_right T a)) hP.le
      _ = P * (2 * P)⁻¹ := by rw [Real.sqrt_sq ha.le]
      _ = 1 / 2 := by field_simp
  have hlog : 0 ≤ Real.log ((T : ℝ) / (δ : ℝ)) :=
    Real.log_nonneg ((one_le_div (show (0 : ℝ) < δ from hδ)).mpr (show (δ : ℝ) ≤ T from hδT))
  let B := 2 * P * (1 + Real.log ((T : ℝ) / (δ : ℝ)))
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := P + 4 * B + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hPC : P ≤ C := by dsimp only [C]; linarith only [hB]
  have hBC : 4 * B ≤ C := by dsimp only [C]; linarith only [hP]
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨D, hV, hG, hI, hR, hd⟩ := hp ε hε
  refine ⟨D, hV, hG, hI, hR, ?_⟩
  intro μ ℱ hBrown
  let H := fun q x => (PathLaws.feynmanKac μ D q x).toReal
  obtain ⟨hg, hH, hfin, hseg, hb⟩ := hd μ ℱ hBrown
  let X := (⟨H, hH⟩ : {f : ℝ≥0 → EuclideanSpace ℝ (Fin 4) → ℝ //
    ∀ q, q ≤ T → Differentiable ℝ (f q)})
  let M := fourPathGradientSup T X
  have hM : M.toReal ≤ B := by
    have hh := (hb δ hδ hδT).2
    change M.toReal ≤ P * (1 + Real.log ((T : ℝ) / (δ : ℝ))) +
      P * Real.sqrt (δ : ℝ) * M.toReal at hh
    have hm := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ M.toReal from ENNReal.toReal_nonneg)
    dsimp only [B]
    linarith only [hh, hm]
  intro q hq
  have hreg := (PathLaws.feynmanKac_spatial_derivatives_provider μ ℱ T D hBrown q hq 0 0 0).2.1
  refine ⟨hreg, ?_⟩
  intro x
  have hx := hg q hq x
  have he := (PathLaws.feynmanKac_integrable_pos_provider μ ℱ T D hBrown q hq x).2.2.2.2
  let E := Real.exp (2 * ∑ j : Fin 4, |x j|)
  have hE : 0 < E := Real.exp_pos _
  have hcoord (i : Fin 4) : |fderiv ℝ (H q) x (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤ B * E :=
    (fourPathGradientSup_partial_le T X hfin q hq x i).trans
      (mul_le_mul_of_nonneg_right hM hE.le)
  have hnorm : ‖fderiv ℝ (H q) x‖ ≤ C * E := by
    apply (norm_le_four_partials _ (B * E) (by positivity) hcoord).trans
    convert mul_le_mul_of_nonneg_right hBC hE.le using 1
    ring
  refine ⟨hx.1, hx.2.1, hx.2.2.1, he, hx.2.2.2.1,
    hx.2.2.2.2.trans (mul_le_mul_of_nonneg_right hPC hE.le), hnorm, ?_⟩
  -- H ≥ 1 controls the logarithmic derivative with the same spatial envelope.
  exact (norm_gradient_log_le (hreg.differentiable (by norm_num) x) hx.2.2.2.1).trans hnorm

end KPZInvariance
