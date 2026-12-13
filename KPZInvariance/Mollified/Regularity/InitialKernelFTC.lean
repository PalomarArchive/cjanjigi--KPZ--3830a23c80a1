module

public import KPZInvariance.Mollified.Regularity.Calculus
public import KPZInvariance.Mollified.Regularity.IntegralMoments

/-! Initial-noise Hilbert FTC construction for [BI-5.2]. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace KPZInvariance

/-- The second spatial derivative of the mollified initial height is the
Gaussian translate of the derivative of the mollifier; [BI-5.2]. -/
theorem mollified_initial_second_realization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y : ℝ, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (y : ℝ) :
    (fun ω => deriv (mollifiedSlope φ ε (S.B ω)) y) =ᵐ[P]
      (ζ (GaussianAnalysis.reflectedTranslateL2 (deriv (φ.rescale ε))
        ((φ.rescale_properties_provider ε).1.continuous_deriv (by simp))
        (rescale_hasCompactSupport_provider φ ε).deriv y) : Ω → ℝ) := by
  apply ae_derivative_of_L2_derivative P (fun x => ζ (φ.slopeTest ε x))
    (fun x ω => mollifiedSlope φ ε (S.B ω) x)
    (fun ω => deriv (mollifiedSlope φ ε (S.B ω)) y) y _
    (fun x => ((mollified_initial_realization_provider P S ζ hζ φ ε x).2).symm)
  · exact ζ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      (GaussianAnalysis.hasDerivAt_reflectedTranslateL2
        (φ.rescale_properties_provider ε).1 (rescale_hasCompactSupport_provider φ ε) y)
  · intro ω
    have hh := (mollifiedHeight_smooth_provider φ ε (S.B ω)).2.1
    exact ((contDiff_infty_iff_deriv.mp hh).2.differentiable (by simp) y).hasDerivAt

/-- Apply the two Hilbert fundamental-theorem identities to the matched
initial kernels and retain all finite derivative moments; [BI-5.2]. -/
theorem mollified_initial_kernel_c1_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (T : ℝ≥0) (ν : StandardWienerLaw) :
    ∃ J V : C(ℝ≥0, ℝ) × Ω → C(ℝ, ℝ), ∃ U : ℝ × (C(ℝ≥0, ℝ) × Ω) → ℝ,
      Measurable J ∧ Measurable V ∧ Measurable U ∧
      (∀ θ, ContDiff ℝ 1 (J θ)) ∧ (∀ θ x, HasDerivAt (J θ : ℝ → ℝ) (V θ x) x) ∧
      (∀ᵐ θ ∂ν.1.toMeasure.prod P, ∀ x, IntervalIntegrable (fun y => U (y, θ)) volume 0 x ∧
        V θ x = V θ 0 + ∫ y in 0..x, U (y, θ)) ∧
      (∀ x, ∀ᵐ θ ∂ν.1.toMeasure.prod P,
        J θ x = mollifiedHeight φ ε (S.B θ.2) (x + θ.1 T) ∧
        V θ x = mollifiedSlope φ ε (S.B θ.2) (x + θ.1 T)) ∧
      (∀ q : ℝ, 0 < q → MemLp (fun θ => V θ 0) (ENNReal.ofReal q) (ν.1.toMeasure.prod P)) ∧
      ∀ (q : ℝ), 0 < q → ∀ n : ℕ,
        MemLp (fun z => V z.2 z.1) (ENNReal.ofReal q)
          ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) ∧
        MemLp U (ENNReal.ofReal q)
          ((volume.restrict (Icc (-(n : ℝ)) n)).prod (ν.1.toMeasure.prod P)) := by
  let f := φ.rescale ε
  have hf := (φ.rescale_properties_provider ε).1
  have hc := rescale_hasCompactSupport_provider φ ε
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  -- The matched initial height is smooth on every continuous Brownian profile.
  let J := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => mollifiedHeight φ ε (S.B q.2.2) (q.1 + q.2.1 T)
  let V := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => mollifiedSlope φ ε (S.B q.2.2) (q.1 + q.2.1 T)
  let U := fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => deriv (mollifiedSlope φ ε (S.B q.2.2)) (q.1 + q.2.1 T)
  have mB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  have mt : Measurable (fun q : ℝ × (C(ℝ≥0, ℝ) × Ω) => q.1 + q.2.1 T) :=
    measurable_fst.add ((ContinuousMap.measurable_eval T).comp measurable_snd.fst)
  have mJ : Measurable J := (mollifiedHeight_joint_measurable φ ε).comp ((mB.comp measurable_snd.snd).prodMk mt)
  have mV : Measurable V := (mollifiedSlope_joint_measurable φ ε).comp ((mB.comp measurable_snd.snd).prodMk mt)
  have hslope (B : C(ℝ, ℝ)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifiedSlope φ ε B) :=
    (contDiff_infty_iff_deriv.mp (mollifiedHeight_smooth_provider φ ε B).2.1).2
  have hdV (θ : C(ℝ≥0, ℝ) × Ω) (x : ℝ) : HasDerivAt (fun y => V (y, θ)) (U (x, θ)) x := by
    simpa only [V, U, Function.comp_def, id_eq, mul_one] using ((hslope (S.B θ.2)).differentiable (by simp) (x + θ.1 T)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (θ.1 T))
  have mU : Measurable U := by
    have hh := measurable_deriv_sections V mV (fun θ x => (hdV θ x).differentiableAt)
    simpa only [show (fun q => deriv (fun x => V (x, q.2)) q.1) = U from
      funext fun q => (hdV q.2 q.1).deriv] using hh
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  let j₂ := GaussianAnalysis.reflectedTranslateL2 (deriv f) hf'.continuous hc.deriv
  have hv (x : ℝ) (w : C(ℝ≥0, ℝ)) : (fun ω => V (x, (w, ω))) =ᵐ[P]
      (ζ (φ.slopeTest ε (x + w T)) : Ω → ℝ) :=
    (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε (x + w T)).2
  have hu (x : ℝ) (w : C(ℝ≥0, ℝ)) : (fun ω => U (x, (w, ω))) =ᵐ[P]
      (ζ (j₂ (x + w T)) : Ω → ℝ) :=
    mollified_initial_second_realization P S ζ hζ.2.1 φ ε (x + w T)
  have hvLp (q : ℝ) (hq : 0 < q) (r : ℝ) := gaussian_spatial_memLp ν.1.toMeasure P
    (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1 V mV (fun q => φ.slopeTest ε (q.1 + q.2 T)) hv
    (φ.covariance ε 0) (fun x w => ((φ.intervalTest_properties_provider ε).2.2.2 _).le) q hq r
  have huLp (q : ℝ) (hq : 0 < q) (r : ℝ) := gaussian_spatial_memLp ν.1.toMeasure P
    (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1 U mU (fun q => j₂ (q.1 + q.2 T)) hu
    (∫ z, deriv f z ^ 2) (fun x w => (norm_sq_reflectedTranslate _ _ _ _).2.le) q hq r
  -- Both initial derivatives now pass through the same Hilbert FTC construction.
  let j₀ := fun q : ℝ × C(ℝ≥0, ℝ) => φ.intervalTest ε (q.1 + q.2 T)
  let j₁ := fun q : ℝ × C(ℝ≥0, ℝ) => φ.slopeTest ε (q.1 + q.2 T)
  let j₂ := fun q : ℝ × C(ℝ≥0, ℝ) => j₂ (q.1 + q.2 T)
  have hj₀ (w : C(ℝ≥0, ℝ)) (x : ℝ) :
      HasDerivAt (fun y => j₀ (y, w)) (j₁ (x, w)) x := by
    simpa only [j₀, j₁, Function.comp_def, id_eq, one_smul] using
      ((φ.intervalTest_properties_provider ε).2.1 (x + w T)).scomp x
        (show HasDerivAt (fun y : ℝ => y + w T) 1 x from
          (hasDerivAt_id x).add_const (w T))
  have hslopeTest (y : ℝ) : φ.slopeTest ε y =
      GaussianAnalysis.reflectedTranslateL2 f hf.continuous hc y := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm
  have hj₁ (w : C(ℝ≥0, ℝ)) (x : ℝ) :
      HasDerivAt (fun y => j₁ (y, w)) (j₂ (x, w)) x := by
    dsimp only [j₁]
    simp_rw [hslopeTest]
    simpa only [j₂, Function.comp_def, id_eq, one_smul] using
      (GaussianAnalysis.hasDerivAt_reflectedTranslateL2 hf hc (x + w T)).scomp x
        ((hasDerivAt_id x).add_const (w T))
  have hc₁ (w : C(ℝ≥0, ℝ)) : Continuous (fun x => j₁ (x, w)) :=
    (GaussianAnalysis.contDiff_reflectedTranslateL2 hf hc).continuous.comp
      (show Continuous (fun x : ℝ => x + w T) from continuous_id.add continuous_const)
  have hc₂ (w : C(ℝ≥0, ℝ)) : Continuous (fun x => j₂ (x, w)) :=
    (GaussianAnalysis.contDiff_reflectedTranslateL2 hf' hc.deriv).continuous.comp
      (show Continuous (fun x : ℝ => x + w T) from continuous_id.add continuous_const)
  have hj (x : ℝ) (w : C(ℝ≥0, ℝ)) : (fun ω => J (x, (w, ω))) =ᵐ[P]
      (ζ (j₀ (x, w)) : Ω → ℝ) :=
    (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε (x + w T)).1
  obtain ⟨A, D, mA, mD, hA, hdA, hlocal, hp, hr⟩ := isonormal_kernel_c1_version
    ν.1.toMeasure P (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1
    j₀ j₁ j₂ hj₀ hj₁ hc₁ hc₂ J V U mJ mV mU hj hv hu
    (∫ z, deriv f z ^ 2) (fun x w => (norm_sq_reflectedTranslate _ _ _ _).2.le)
  have mDf : Measurable (fun z : ℝ × (C(ℝ≥0, ℝ) × Ω) => D z.2 z.1) :=
    continuous_eval.measurable.comp ((mD.comp measurable_snd).prodMk measurable_fst)
  have hrD : (fun z => D z.2 z.1) =ᵐ[(volume : Measure ℝ).prod (ν.1.toMeasure.prod P)] V :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mDf mV)).mpr
      (Filter.Eventually.of_forall fun x => (hr x).mono fun θ hθ => hθ.2)
  refine ⟨A, D, U, mA, mD, mU, hA, hdA, ?_, hr, ?_, ?_⟩
  · filter_upwards [hp, hr 0, hlocal] with θ hpθ h0 hi
    intro x
    exact ⟨hi 0 x, by rw [hpθ x, h0.2]⟩
  · intro q hq
    have hh := gaussian_parameter_memLp P (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1 ν.1.toMeasure
      (fun θ => V (0, θ)) (mV.comp (f := fun θ => (0, θ)) measurable_prodMk_left)
      (fun w => j₁ (0, w)) (hv 0) (φ.covariance ε 0)
      (fun w => ((φ.intervalTest_properties_provider ε).2.2.2 _).le) q hq
    exact (memLp_congr_ae ((hr 0).mono fun θ hθ => hθ.2)).mpr hh
  · intro q hq n
    exact ⟨(memLp_congr_ae (hrD.filter_mono (ae_mono
      (Measure.prod_mono Measure.restrict_le_self le_rfl)))).mpr (hvLp q hq n), huLp q hq n⟩

end KPZInvariance
