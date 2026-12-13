module

public import PathLaws.Frozen.BI.P19StoppedProduct.FeynmanKacTilt
public import PathLaws.Brownian.FeynmanKacStoppedProductMoments
public import PathLaws.Brownian.FeynmanKacCoordinateMartingale

@[expose] public section

/-! # Stopped products under a smooth Feynman–Kac tilt -/

namespace PathLaws
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The normalized terminal weight is positive, integrable and mean one. This establishes the probability and equivalence part of [BI-4.5]. -/
theorem feynmanKacTilt_probability_and_equivalence {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))) (T : ℝ≥0) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ)
    (x : EuclideanSpace ℝ ι) :
    ∃ hZ : 0 < feynmanKac μ D T x ∧ feynmanKac μ D T x ≠ ∞,
      let ρ := fun w => feynmanKacWeight D T x w / (feynmanKac μ D T x).toReal
      Integrable ρ μ ∧ (∀ w, 0 < ρ w) ∧ (∫ w, ρ w ∂μ) = 1 ∧ IsProbabilityMeasure (feynmanKacTilt μ D T ⟨x, hZ⟩) ∧ μ ≪ feynmanKacTilt μ D T ⟨x, hZ⟩ ∧ feynmanKacTilt μ D T ⟨x, hZ⟩ ≪ μ := by
  -- The partition is the ordinary integral of the positive terminal weight.
  obtain ⟨hw, _, hpos, hfinite, hvalue⟩ := feynmanKac_integrable_pos_provider μ ℱ T D hB T le_rfl x
  have hreal : 0 < (feynmanKac μ D T x).toReal := ENNReal.toReal_pos hpos.ne' hfinite
  let ρ := fun w => feynmanKacWeight D T x w / (feynmanKac μ D T x).toReal
  have hρint : Integrable ρ μ := hw.div_const _
  have hρpos (w) : 0 < ρ w := div_pos (Real.exp_pos _) hreal
  -- Normalize before invoking the general positive-density measure theorem.
  have hρone : (∫ w, ρ w ∂μ) = 1 := by
    rw [integral_div, ← hvalue, div_self hreal.ne']
  have hQ := probability_and_equivalence_of_density hρint (Filter.Eventually.of_forall hρpos) hρone
  exact ⟨⟨hpos, hfinite⟩, hρint, hρpos, hρone, hQ⟩
/-- Inserting the terminal Feynman–Kac weight and dividing by the partition is integration under the tilt. Integrability transfers with the same weight;
this is the final change of measure in [BI-4.5]. -/
theorem feynmanKacTilt_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : {y : EuclideanSpace ℝ ι //
      0 < feynmanKac μ D T y ∧ feynmanKac μ D T y ≠ ∞})
    (F : (ι → C(ℝ≥0, ℝ)) → ℝ) (hF : Integrable F (feynmanKacTilt μ D T x)) :
    Integrable (fun w => feynmanKacWeight D T x.1 w * F w) μ ∧ (∫ w, feynmanKacWeight D T x.1 w * F w ∂μ) / (feynmanKac μ D T x.1).toReal = ∫ w, F w ∂feynmanKacTilt μ D T x := by
  have hreal : 0 < (feynmanKac μ D T x.1).toReal := ENNReal.toReal_pos x.2.1.ne' x.2.2
  have hw := (feynmanKac_integrable_pos_provider μ ℱ T D hB T le_rfl x.1).1
  let ρ := fun w => feynmanKacWeight D T x.1 w / (feynmanKac μ D T x.1).toReal
  have hρint : Integrable ρ μ := hw.div_const _
  have hρpos : ∀ᵐ w ∂μ, 0 < ρ w := Filter.Eventually.of_forall fun w => div_pos (Real.exp_pos _) hreal
  -- The general density formula supplies both weighted integrability and equality.
  obtain ⟨hint, heq⟩ := setIntegral_positive_density hρint hρpos F hF (s := univ) MeasurableSet.univ
  have hmul : Integrable (fun w => feynmanKacWeight D T x.1 w * F w) μ := by
    convert hint.const_mul (feynmanKac μ D T x.1).toReal using 1
    funext w
    dsimp only [ρ, smul_eq_mul]
    field_simp
  refine ⟨hmul, ?_⟩
  simp only [Measure.restrict_univ, smul_eq_mul] at heq
  change (∫ w, feynmanKacWeight D T x.1 w * F w ∂μ) / (feynmanKac μ D T x.1).toReal = ∫ w, F w ∂μ.withDensity (fun w => ENNReal.ofReal (ρ w))
  rw [heq, ← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    dsimp only [ρ]
    ring
/-- The explicit Feynman–Kac conditional-density formula is an adapted, positive, mean-one true martingale. This is the conditional-expectation part of the density argument of [BI-4.5]. -/
theorem feynmanKac_density_martingale {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι) :
    let Z := feynmanKac μ D T x
    let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
    let L := fun (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
        (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal
    (∀ u, Measurable[ℱ u.1] (L u)) ∧ (∀ w, ∀ u, 0 < L u w) ∧ Martingale L (finiteHorizonFiltration ℱ T) μ ∧ (∀ u, Integrable (L u) μ ∧ (∫ w, L u w ∂μ) = 1 ∧ μ[ρ | ℱ u.1] =ᵐ[μ] L u) := by
  let := hB.probability
  dsimp only
  let Z := feynmanKac μ D T x
  let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
  let L := fun (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
      (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal
  obtain ⟨hZ, hρint, hρpos, hρone, _⟩ := feynmanKacTilt_probability_and_equivalence μ ℱ T D hB x
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hZ.1.ne' hZ.2
  -- The running integral is a measurable function of the observed prefix.
  have hmeas (u : Iic T) : Measurable[ℱ u.1] (L u) := by
    have hpast : Measurable[ℱ u.1] (FeynmanKacRegularityAux.vectorPathOn (ι := ι) u.1) := by
      let : MeasurableSpace (ι → C(ℝ≥0, ℝ)) := ℱ u.1
      exact ContinuousMap.measurable_iff_eval.2 fun v => (hB.adapted ⟨v.1, v.2.trans u.2⟩).mono (ℱ.mono v.2) le_rfl
    have hp := (FeynmanKacRegularityAux.measurable_continuousPathIntegral D.potential u.1 x).comp hpast
    have hc := (feynmanKac_spatial_derivatives_provider μ ℱ T D hB (T - u.1) tsub_le_self x 0 0).2.1.continuous
    exact (hp.exp.mul (hc.measurable.comp (measurable_const.add (hB.adapted u)))).div_const _
  -- Positivity holds pathwise, since all remaining-horizon partitions are positive.
  have hpos (w) (u : Iic T) : 0 < L u w := by
    have hq := feynmanKac_integrable_pos_provider μ ℱ T D hB (T - u.1) tsub_le_self (x + brownianVectorEval u.1 w)
    exact div_pos (mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hq.2.2.1.ne' hq.2.2.2.1)) hz
  -- Markov splitting identifies this literal formula with the terminal conditional density.
  have hcond (u : Iic T) : μ[ρ | ℱ u.1] =ᵐ[μ] L u := by
    have he := (feynmanKac_condExp_provider μ ℱ T D hB u.1 u.2 x).2.2.2.2
    have hs := condExp_smul (μ := μ) (Z.toReal)⁻¹ (feynmanKacWeight D T x) (ℱ u.1)
    have hρ : ρ = (Z.toReal)⁻¹ • feynmanKacWeight D T x := by
      funext w
      simp only [ρ, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hρ]
    filter_upwards [hs, he] with w hs he
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [he]
    dsimp only [L]
    simp only [div_eq_mul_inv, mul_comm]
  have hm := density_martingale_of_condExp_provider ℱ T ρ hρint (Filter.Eventually.of_forall hρpos) hρone L hmeas hcond
  exact ⟨hmeas, hpos, hm.1, fun u => ⟨(hm.2.1 u).1, (hm.2.1 u).2.1, hcond u⟩⟩
/-- The literal conditional density has a local Brownian integral representation with its spatial differential. This applies the backward partition PDE in the density step of [BI-4.5]. -/
theorem feynmanKac_local_density_integrals {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι) :
    let Z := feynmanKac μ D T x
    let L := fun (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
        (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal
    let K := fun i (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) / Z.toReal *
        fderiv ℝ (fun y => (feynmanKac μ D (T - u.1) y).toReal) (x + brownianVectorEval u.1 w) (EuclideanSpace.single i 1)
    ∃ I : ι → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ, (∀ i, IsLocalBrownianIntegral hB i (K i) (I i)) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, L u w = 1 + ∑ i, I i u w) := by
  classical
  let Z := feynmanKac μ D T x
  let L := fun (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
      (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal
  let K := fun i (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) / Z.toReal *
      fderiv ℝ (fun y => (feynmanKac μ D (T - u.1) y).toReal) (x + brownianVectorEval u.1 w) (EuclideanSpace.single i 1)
  obtain ⟨hpos, H, heq, hreg, _⟩ := feynmanKac_pde_closed_slab_provider μ ℱ T hT D hB
  have hz : 0 < Z.toReal := ENNReal.toReal_pos (hpos T le_rfl x).1.ne' (hpos T le_rfl x).2
  let F0 := C12Function.ofClosedSlabBackward H _ hreg
  let F1 := F0.translate x
  let F := F1.linear F1 Z.toReal⁻¹ 0
  let V : (ι → C(ℝ≥0, ℝ)) → C(Iic T, ℝ) := fun w => ⟨fun u => D.potential (x + brownianVectorEval u.1 w), D.potential.continuous.comp
        (continuous_const.add (FeynmanKacRegularityAux.vectorPathOn T w).continuous)⟩
  have hV u : Measurable[ℱ u.1] (fun w => V w u) := D.potential.continuous.measurable.comp (measurable_const.add (hB.adapted u))
  have hcancel u w : F.generator 1 u (brownianVectorEval u.1 w) = -V w u * F.toFun (u.1 : ℝ) (brownianVectorEval u.1 w) := by
    rw [C12Function.linear_generator, C12Function.translate_generator, C12Function.ofClosedSlabBackward_generator]
    dsimp only [F, F1, F0, C12Function.linear, C12Function.translate, C12Function.ofClosedSlabBackward, V, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨I, hI, hformula⟩ := ito_integrating_factor_local hB F V hV hcancel
  have hH (u : Iic T) : H ((T : ℝ) - (u.1 : ℝ)) = fun y => (feynmanKac μ D (T - u.1) y).toReal := by
    rw [← NNReal.coe_sub u.2]
    exact funext fun y => heq _ tsub_le_self y
  have hprefix (u : Iic T) (w : ι → C(ℝ≥0, ℝ)) : (∫ v in Iic u, V w v ∂occupationTimeMeasure T) = ∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1 :=
    (time_integral_restrictHorizon u (V w) (V w).continuous).2.2.symm
  have hvalue (u : Iic T) (w : ι → C(ℝ≥0, ℝ)) : Real.exp (∫ v in Iic u, V w v ∂occupationTimeMeasure T) * F.toFun (u.1 : ℝ) (brownianVectorEval u.1 w) = L u w := by
    rw [hprefix]
    dsimp only [F, F1, F0, C12Function.linear, C12Function.translate, C12Function.ofClosedSlabBackward, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hH]
    dsimp only [L]
    ring
  have hcoeff (i : ι) (u : Iic T) (w : ι → C(ℝ≥0, ℝ)) : Real.exp (∫ v in Iic u, V w v ∂occupationTimeMeasure T) *
        F.gradient u (brownianVectorEval u.1 w) (EuclideanSpace.single i 1) = K i u w := by
    rw [C12Function.linear_gradient, C12Function.translate_gradient, hprefix]
    simp only [zero_smul, add_zero, smul_apply, smul_eq_mul]
    change _ * (Z.toReal⁻¹ * fderiv ℝ (H ((T : ℝ) - (u.1 : ℝ))) _ _) = _
    rw [hH]
    dsimp only [K]
    ring
  have hlocal i : IsLocalBrownianIntegral hB i (K i) (I i) := by
    simpa only [hcoeff] using hI i
  refine ⟨I, hlocal, ?_⟩
  filter_upwards [hformula, hB.zero, ae_all_iff.mpr (fun i => (hlocal i).initial_zero)] with w hw hb hi
  intro u
  have hh := hw ⟨0, T.2⟩ u (bot_le : 0 ≤ u.1)
  rw [hvalue, hvalue] at hh
  have hzero : L ⟨0, T.2⟩ w = 1 := by
    simp only [L, tsub_zero, hb, add_zero, OccupationExponential.occupationTimeMeasure_zero, integral_zero_measure, Real.exp_zero, one_mul]
    exact div_self hz.ne'
  simp only [hzero, hi, sub_zero] at hh
  change L u w = 1 + ∑ i, I i u w
  linarith only [hh]
/-- The Feynman–Kac density, corrected-coordinate martingales and unchanged
coordinate brackets at every prefix are established before the exponential test identifies
the tilted Brownian law. This records all change-of-measure stages of
[BI-4.5] for the same density and drift witnesses. -/
theorem feynmanKac_density_coordinate_prefix_stage {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    0 < Z ∧ Z ≠ ∞ ∧ (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧ (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w))
      (occupationTimeMeasure T)) ∧ Integrable (feynmanKacWeight D T x) μ ∧ Integrable ρ μ ∧ (∫ w, ρ w ∂μ) = 1 ∧ IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧ ∃ (L : Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
      (U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι)), (∀ w, ∀ u : Iic T, Integrable (fun v : Iic u.1 => D.potential (x + brownianVectorEval v.1 w)) (occupationTimeMeasure u.1) ∧
        L u w = Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
          (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal) ∧ (∀ w, ∀ u : Iic T, U w u = gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal)
          (x + brownianVectorEval u.1 w)) ∧ (∀ u : Iic T, Measurable[ℱ u.1] (L u) ∧ Measurable[ℱ u.1] (fun w => U w u)) ∧ Martingale L (finiteHorizonFiltration ℱ T) μ ∧
      (∀ u : Iic T, MemLp (L u) 2 μ ∧ Integrable (L u) μ ∧ (∫ w, L u w ∂μ) = 1 ∧ μ[ρ | ℱ u.1] =ᵐ[μ] L u) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, 0 < L u w) ∧ (∃ (f : ι → elementaryIntegralDomain ℱ T μ)
        (I : ι → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ), (∀ i, ∀ᵐ z ∂timeProbabilityMeasure T μ, ∀ hz : z.1 ≤ T, (f i).1 z = L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i) ∧
        (∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, L u w = 1 + ∑ i, I i u w)) ∧ (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v)
        ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧ (∀ i, Martingale (fun u w => L u w * driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U u w i)
          (finiteHorizonFiltration ℱ T) μ ∧
        Martingale (fun u w => driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U u w i)
          (finiteHorizonFiltration ℱ T) Q) ∧
      (∀ (u : Iic T) (p : ℕ → TimePartition u.1),
        Filter.Tendsto (fun n => (p n).mesh) Filter.atTop (nhds 0) → ∀ i j,
        let inc := fun v : Iic u.1 => (⟨v.1, v.2.trans u.2⟩ : Iic T)
        TendstoInMeasure Q (fun n w => ∑ k : Fin (p n).count,
          (driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U (inc ((p n).point k.succ)) w i -
            driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U (inc ((p n).point k.castSucc)) w i) *
          (driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U (inc ((p n).point k.succ)) w j -
            driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U (inc ((p n).point k.castSucc)) w j))
          Filter.atTop (fun _ => (if i = j then 1 else 0) * (u.1 : ℝ))) ∧ IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T
        (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q := by
  classical
  let := hB.probability
  let Z := feynmanKac μ D T x
  let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
  let L := fun (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
      (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal
  let K := fun i (u : Iic T) w => Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) / Z.toReal *
      fderiv ℝ (fun y => (feynmanKac μ D (T - u.1) y).toReal) (x + brownianVectorEval u.1 w) (EuclideanSpace.single i 1)
  obtain ⟨hZ, hρint, hρpos, hρone, hQ, hμQ, hQμ⟩ := feynmanKacTilt_probability_and_equivalence μ ℱ T D hB x
  obtain ⟨U, hU, hUa, hUt⟩ := feynmanKac_exists_continuous_log_gradient μ ℱ T hT D hB x
  obtain ⟨hLa, hLpos, hLm, hmean⟩ := feynmanKac_density_martingale μ ℱ T D hB x
  obtain ⟨I, hlocal, hLint⟩ := feynmanKac_local_density_integrals μ ℱ T hT D hB x
  -- The logarithmic gradient identifies the local coefficients with L * U.
  have hKU (i : ι) (u : Iic T) (w : ι → C(ℝ≥0, ℝ)) : K i u w = L u w * U w u i := by
    rw [hU, feynmanKac_log_gradient_coordinate μ ℱ T D hB _ tsub_le_self]
    have hp := feynmanKac_integrable_pos_provider μ ℱ T D hB (T - u.1) tsub_le_self (x + brownianVectorEval u.1 w)
    have hz := (ENNReal.toReal_pos hp.2.2.1.ne' hp.2.2.2.1).ne'
    dsimp only [K, L]
    field_simp
  have hIlocal i : IsLocalBrownianIntegral hB i (fun u w => L u w * U w u i) (I i) := by
    have hl : IsLocalBrownianIntegral hB i (K i) (I i) := hlocal i
    have he : K i = fun u w => L u w * U w u i :=
      funext fun u => funext fun w => hKU i u w
    rw [← he]
    exact hl
  -- The common local representation gives continuous density paths.
  have hLc : ∀ᵐ w ∂μ, Continuous (fun u => L u w) := by
    filter_upwards [hLint, ae_all_iff.mpr (fun i => (hIlocal i).2.1)] with w hw hi
    have he : (fun u => L u w) = fun u => 1 + ∑ i, I i u w := funext hw
    rw [he]
    exact continuous_const.add (continuous_finsetSum _ (fun i _ => hi i))
  have hw := feynmanKac_integrable_pos_provider μ ℱ T D hB T le_rfl x
  have hρmem : MemLp ρ 2 μ := by
    have hm : MemLp (feynmanKacWeight D T x) 2 μ := by
      simpa only [ENNReal.ofReal_ofNat] using hw.2.1 2 (by norm_num)
    simpa only [ρ, div_eq_mul_inv] using hm.mul_const Z.toReal⁻¹
  have hLmem (u : Iic T) : MemLp (L u) 2 μ := (hρmem.condExp (m := ℱ u.1) one_le_two).ae_eq (hmean u).2.2
  have hLsq := martingale_integrable_sq_time hLm hLc (hLmem ⟨T, le_rfl⟩)
  obtain ⟨C, hC, hCbound⟩ := feynmanKac_log_gradient_coordinate_bound μ ℱ T D hB
  have hUbound i u w : |U w u i| ≤ C := by rw [hU]; exact hCbound _ tsub_le_self _ i
  have hHa i u : Measurable[ℱ u.1] (fun w => L u w * U w u i) := (hLa u).mul (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable).comp (hUa u))
  have hHc i : ∀ᵐ w ∂μ, Continuous (fun u => L u w * U w u i) := by
    filter_upwards [hLc] with w hc
    exact hc.mul ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp (U w).continuous)
  -- Bounded U and the terminal L² density make every coefficient square integrable in time.
  have hHsq i : Integrable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => if hz : z.1 ≤ T then (L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i) ^ 2 else 0) (timeProbabilityMeasure T μ) := by
    let H := fun v w => if hv : v ≤ T then L ⟨v, hv⟩ w * U w ⟨v, hv⟩ i else 0
    have he (u : Iic T) : H u.1 = fun w => L u w * U w u i := by
      funext w
      dsimp only [H]
      split
      · rfl
      · rename_i hu
        exact (hu u.2).elim
    have hHa' : IsContinuousAdaptedOn ℱ T μ H := ⟨fun u => by rw [he]; exact hHa i u, by simpa only [he] using hHc i⟩
    have hm : AEStronglyMeasurable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => if hz : z.1 ≤ T then (L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i) ^ 2 else 0) (timeProbabilityMeasure T μ) := by
      have hh := ((aestronglyMeasurable_predictable_of_continuous_adapted hHa').mono (predictable_le_product ℱ)).pow 2
      convert! hh using 1
      funext z
      change _ = (H z.1 z.2) ^ 2
      dsimp only [H]
      split
      · rfl
      · simp only [zero_pow two_ne_zero]
    apply (hLsq.const_mul (C ^ 2)).mono' hm
    exact Filter.Eventually.of_forall fun z => by
      split
      · rename_i hz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hb : (U z.2 ⟨z.1, hz⟩ i) ^ 2 ≤ C ^ 2 := by
          nlinarith only [hUbound i ⟨z.1, hz⟩ z.2, hC, le_abs_self (U z.2 ⟨z.1, hz⟩ i), neg_le_abs (U z.2 ⟨z.1, hz⟩ i)]
        exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (mul_comm _ _)
      · simp only [norm_zero, mul_zero, le_refl]
  choose f hf hIf _ using fun i => (hIlocal i).of_integrable_sq_provider (hHa i) (hHc i) (hHsq i)
  -- At the terminal endpoint the literal density is exactly the normalized weight.
  have hterminal : L ⟨T, le_rfl⟩ = ρ := by
    funext w
    dsimp only [L, ρ]
    rw [tsub_self, FeynmanKacRegularityInternal.feynmanKac_initial_value D hB, ← Real.exp_add]
    rfl
  -- First apply the coordinate product rule and Bayes, using the exponential prefix envelope.
  have hproducts i k := feynmanKac_coordinate_product_integrable_sq D hB x L hLa hLc
    (fun _ _ => rfl) U hUa C hC (fun u w i => hUbound i u w) i k
  have hcoordinate i := density_coordinate_martingale hB L hLa
    (Filter.Eventually.of_forall fun w u => hLpos w u) U hUa f hf I hIf hLint i (fun k => (hproducts i k).2)
  simp only [hterminal] at hcoordinate
  let : IsProbabilityMeasure (feynmanKacTilt μ D T ⟨x, hZ⟩) := hQ
  -- Establish every prefix bracket for these same Q and U witnesses before the exponential test.
  have hbracket u p hp i j := driftCorrectedProcess_coordinate_bracket_prefix hB U hUa hQμ u p hp i j
  -- The exponential test now identifies the conditional Gaussian increments, as in generic P18.
  have hβ := isBrownianVectorOn_of_explicitDensity_provider hB L hLa (Filter.Eventually.of_forall fun w u => hLpos w u) U hUa f hf I hIf hLint
  rw [hterminal] at hβ
  refine ⟨hZ, hZ.1, hZ.2, ?_, ?_, hw.1, hρint, hρone, hQ, hμQ, hQμ, L, U, ?_, hU, ?_, hLm, ?_, ?_, ⟨f, I, hf, hIf, hLint⟩, hUt, hcoordinate, hbracket, hβ⟩
  · exact fun q y => ⟨(feynmanKac_integrable_pos_provider μ ℱ T D hB q.1 q.2 y).2.2.1, (feynmanKac_integrable_pos_provider μ ℱ T D hB q.1 q.2 y).2.2.2.1⟩
  · exact fun w => feynmanKac_time_integrable_provider D T x w
  · exact fun w u => ⟨feynmanKac_time_integrable_provider D u.1 x w, rfl⟩
  · exact fun u => ⟨hLa u, hUa u⟩
  · exact fun u => ⟨hLmem u, (hmean u).1, (hmean u).2.1, (hmean u).2.2⟩
  · exact Filter.Eventually.of_forall fun w u => hLpos w u
/-- The Feynman–Kac density, corrected-coordinate martingales and unchanged
coordinate brackets are established before the exponential test identifies
the tilted Brownian law. This records all change-of-measure stages of
[BI-4.5] for the same density and drift witnesses. -/
theorem feynmanKac_density_coordinate_stage {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    0 < Z ∧ Z ≠ ∞ ∧ (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧ (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w))
      (occupationTimeMeasure T)) ∧ Integrable (feynmanKacWeight D T x) μ ∧ Integrable ρ μ ∧ (∫ w, ρ w ∂μ) = 1 ∧ IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧ ∃ (L : Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
      (U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι)), (∀ w, ∀ u : Iic T, Integrable (fun v : Iic u.1 => D.potential (x + brownianVectorEval v.1 w)) (occupationTimeMeasure u.1) ∧
        L u w = Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
          (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal) ∧ (∀ w, ∀ u : Iic T, U w u = gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal)
          (x + brownianVectorEval u.1 w)) ∧ (∀ u : Iic T, Measurable[ℱ u.1] (L u) ∧ Measurable[ℱ u.1] (fun w => U w u)) ∧ Martingale L (finiteHorizonFiltration ℱ T) μ ∧
      (∀ u : Iic T, MemLp (L u) 2 μ ∧ Integrable (L u) μ ∧ (∫ w, L u w ∂μ) = 1 ∧ μ[ρ | ℱ u.1] =ᵐ[μ] L u) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, 0 < L u w) ∧ (∃ (f : ι → elementaryIntegralDomain ℱ T μ)
        (I : ι → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ), (∀ i, ∀ᵐ z ∂timeProbabilityMeasure T μ, ∀ hz : z.1 ≤ T, (f i).1 z = L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i) ∧
        (∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, L u w = 1 + ∑ i, I i u w)) ∧ (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v)
        ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧ (∀ i, Martingale (fun u w => L u w * driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U u w i)
          (finiteHorizonFiltration ℱ T) μ ∧
        Martingale (fun u w => driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U u w i)
          (finiteHorizonFiltration ℱ T) Q) ∧
      (∀ (p : ℕ → TimePartition T), Filter.Tendsto (fun n => (p n).mesh) Filter.atTop (nhds 0) → ∀ i j,
        TendstoInMeasure Q (fun n w => ∑ k : Fin (p n).count,
          (driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U ((p n).point k.succ) w i -
            driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U ((p n).point k.castSucc) w i) *
          (driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U ((p n).point k.succ) w j -
            driftCorrectedProcess (fun v w => brownianVectorEval v.1 w) U ((p n).point k.castSucc) w j))
          Filter.atTop (fun _ => (if i = j then 1 else 0) * (T : ℝ))) ∧ IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T
        (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q := by
  obtain ⟨hZ, hp, hfin, hall, hpot, hw, hρ, hρone, hQ, hμQ, hQμ, L, U, hL, hU, hmeas, hLm, hLmom, hLpos, hI, hUt, hcoordinate, hprefix, hβ⟩ :=
    feynmanKac_density_coordinate_prefix_stage μ ℱ T hT D hB x
  have hbracket p hp i j := hprefix ⟨T, le_rfl⟩ p hp i j
  exact ⟨hZ, hp, hfin, hall, hpot, hw, hρ, hρone, hQ, hμQ, hQμ, L, U, hL, hU, hmeas, hLm, hLmom, hLpos, hI, hUt, hcoordinate, hbracket, hβ⟩
/-- The smooth Feynman–Kac terminal density defines an equivalent probability. Its explicit conditional-density process is a true mean-one martingale, with
continuous L² integral coefficients `L * U`. Subtracting the logarithmic gradient drift gives standard vector Brownian motion in the same filtration.
This is the density and change-of-measure step of [BI-4.5], for P19 and K10. Neither the density representation nor the tilted Brownian law is assumed. -/
theorem feynmanKac_density_and_brownian_provider {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let ρ := fun w => feynmanKacWeight D T x w / Z.toReal
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    0 < Z ∧ Z ≠ ∞ ∧ (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧ (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w))
      (occupationTimeMeasure T)) ∧ Integrable (feynmanKacWeight D T x) μ ∧ Integrable ρ μ ∧ (∫ w, ρ w ∂μ) = 1 ∧ IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧ ∃ (L : Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
      (U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι)), (∀ w, ∀ u : Iic T, Integrable (fun v : Iic u.1 => D.potential (x + brownianVectorEval v.1 w)) (occupationTimeMeasure u.1) ∧
        L u w = Real.exp (∫ v : Iic u.1, D.potential (x + brownianVectorEval v.1 w) ∂occupationTimeMeasure u.1) *
          (feynmanKac μ D (T - u.1) (x + brownianVectorEval u.1 w)).toReal / Z.toReal) ∧ (∀ w, ∀ u : Iic T, U w u = gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal)
          (x + brownianVectorEval u.1 w)) ∧ (∀ u : Iic T, Measurable[ℱ u.1] (L u) ∧ Measurable[ℱ u.1] (fun w => U w u)) ∧ Martingale L (finiteHorizonFiltration ℱ T) μ ∧
      (∀ u : Iic T, MemLp (L u) 2 μ ∧ Integrable (L u) μ ∧ (∫ w, L u w ∂μ) = 1 ∧ μ[ρ | ℱ u.1] =ᵐ[μ] L u) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, 0 < L u w) ∧ (∃ (f : ι → elementaryIntegralDomain ℱ T μ)
        (I : ι → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ), (∀ i, ∀ᵐ z ∂timeProbabilityMeasure T μ, ∀ hz : z.1 ≤ T, (f i).1 z = L ⟨z.1, hz⟩ z.2 * U z.2 ⟨z.1, hz⟩ i) ∧
        (∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) ∧ (∀ᵐ w ∂μ, ∀ u : Iic T, L u w = 1 + ∑ i, I i u w)) ∧ (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v)
        ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧ IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T
        (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q := by
  obtain ⟨hZ, hp, hfin, hall, hpot, hw, hρ, hρone, hQ, hμQ, hQμ, L, U, hL, hU, hmeas, hLm, hLmom, hLpos, hI, hUt, _, _, hβ⟩ :=
    feynmanKac_density_coordinate_stage μ ℱ T hT D hB x
  exact ⟨hZ, hp, hfin, hall, hpot, hw, hρ, hρone, hQ, hμQ, hQμ, L, U, hL, hU, hmeas, hLm, hLmom, hLpos, hI, hUt, hβ⟩
/-- Bounded continuous adapted integrands under a smooth tilt have stopped Brownian integral versions, variance-two isometry, and zero cross expectation
for disjoint coordinate pairs. Both integrands can be arbitrary functions of the whole path history, and all four stops use the same specified filtration.
This is the general orthogonality step of [BI-4.5]; K10 takes the integrands to be the smooth covariance kernels evaluated at the coordinate differences. -/
theorem feynmanKac_stopped_disjoint_pair_moments_provider {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))) (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι) (p : Fin 2 → Fin 2 → ι) (hp : Function.Injective (Function.uncurry p))
    (H : Fin 2 → ℝ≥0 → (ι → C(ℝ≥0, ℝ)) → ℝ) (hH : ∀ j, IsContinuousAdaptedOn ℱ T μ (H j)) (hHbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ v : Iic T, ∀ w, |H j v.1 w| ≤ C)
    (σ τ : Fin 2 → (ι → C(ℝ≥0, ℝ)) → Iic T) (hσ : ∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0))) (hτ : ∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0)))
    (hστ : ∀ j w, σ j w ≤ τ j w) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    0 < Z ∧ Z ≠ ∞ ∧ IsProbabilityMeasure Q ∧ (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧
    (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w)) (occupationTimeMeasure T)) ∧ Integrable (feynmanKacWeight D T x) μ ∧
    ∃ U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι), (∀ w, ∀ u : Iic T, U w u = gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal) (x + brownianVectorEval u.1 w)) ∧
      (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v) ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧ ∃ hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T
        (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q, ∃ (f : Fin 2 → elementaryIntegralDomain ℱ T Q)
        (I : Fin 2 → Fin 2 → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
        (M : Fin 2 → (ι → C(ℝ≥0, ℝ)) → ℝ), (∀ j, ∀ᵐ z ∂timeProbabilityMeasure T Q, (f j).1 z = stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ∧
        (∀ j k, IsContinuousBrownianIntegral hβ (p j k) (f j) (I j k)) ∧ (∀ j w, M j w = I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w) ∧
        (∀ j, MemLp (M j) 2 Q ∧ Integrable (M j) Q ∧ (∫ w, M j w ∂Q) = 0) ∧ (∀ j, MemLp (fun z => stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) 2 (timeProbabilityMeasure T Q) ∧
          Integrable (fun z => (stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ^ 2) (timeProbabilityMeasure T Q) ∧ Integrable (fun w => (M j w) ^ 2) Q ∧ (∫ w, (M j w) ^ 2 ∂Q) = 2 * ∫ z,
            (stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ^ 2 ∂timeProbabilityMeasure T Q) ∧ Integrable (fun w => M 0 w * M 1 w) Q ∧ (∫ w, M 0 w * M 1 w ∂Q) = 0 := by
  classical
  let τordered j w : {v : Iic T // σ j w ≤ v} := ⟨τ j w, hστ j w⟩
  obtain ⟨hZ, hzpos, hzfin, hall, hpot, hweight, _, _, hQ, _, hQμ, _L, U, _, hU, _, _, _, _, _, hUt, hβ⟩ := feynmanKac_density_and_brownian_provider μ ℱ T hT D hB x
  let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
  let : IsProbabilityMeasure Q := hQ
  obtain ⟨C, hC, hbound⟩ := hHbound
  have hHQ j : IsContinuousAdaptedOn ℱ T Q (H j) := ⟨(hH j).1, hQμ.ae_le (hH j).2⟩
  obtain ⟨f, I, hf, hI, _⟩ := exists_stopped_pair_integrals hβ p H hHQ C hC hbound σ (fun j w => (τordered j w).1) hσ hτ
  obtain ⟨hMm, hMsq, hMM, hMMzero⟩ := stopped_pair_moments_of_integrals hβ p hp H σ τ f I hf hI
  exact ⟨hZ, hzpos, hzfin, hQ, hall, hpot, hweight, U, hU, hUt, hβ, f, I, _, hf, hI, fun _ _ => rfl, hMm, hMsq, hMM, hMMzero⟩
/-- Under a smooth Feynman–Kac tilt, the same stopped continuous-path functional decomposes as its drift integral plus its Brownian integral.
All three terms are square integrable. The Brownian terms have variance-two isometry and zero cross expectation for disjoint driving coordinate pairs,
even when their integrands and stopping times observe the entire vector. The final identity is the normalized stopped product used by K10 in
[BI-4.5], with the Brownian terms retained as in Gu–Quastel Lemma 4.3 v2. -/
theorem feynmanKac_stopped_product_provider {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (ι → C(ℝ≥0, ℝ))) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι) (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) μ) (x : EuclideanSpace ℝ ι)
    (p : Fin 2 → Fin 2 → ι) (hp : Function.Injective (Function.uncurry p)) (r : Fin 2 → ℝ → ℝ) (hr : ∀ j, ContDiff ℝ 2 (r j)) (hrbound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      |deriv (r j) z| + |deriv (deriv (r j)) z| ≤ C)
    (σ τ : Fin 2 → (ι → C(ℝ≥0, ℝ)) → Iic T) (hσ : ∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0))) (hτ : ∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0)))
    (hστ : ∀ j w, σ j w ≤ τ j w) :
    let Z := feynmanKac μ D T x
    ∃ hZ : 0 < Z ∧ Z ≠ ∞,
    let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
    let d := fun (j : Fin 2) (w : ι → C(ℝ≥0, ℝ)) => (⟨fun v : Iic T => (x + brownianVectorEval v.1 w) (p j 1) - (x + brownianVectorEval v.1 w) (p j 0), by
          change Continuous (fun v : Iic T => (x (p j 1) + w (p j 1) v.1) - (x (p j 0) + w (p j 0) v.1))
          fun_prop⟩ : C(Iic T, ℝ))
    0 < Z ∧ Z ≠ ∞ ∧ IsProbabilityMeasure Q ∧ μ ≪ Q ∧ Q ≪ μ ∧ (∀ q : Iic T, ∀ y, 0 < feynmanKac μ D q.1 y ∧ feynmanKac μ D q.1 y ≠ ∞) ∧
    (∀ w, Integrable (fun v : Iic T => D.potential (x + brownianVectorEval v.1 w)) (occupationTimeMeasure T)) ∧ Integrable (feynmanKacWeight D T x) μ ∧
    ∃ U : (ι → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ ι), (∀ w, ∀ u : Iic T, U w u = gradient (fun y => Real.log (feynmanKac μ D (T - u.1) y).toReal) (x + brownianVectorEval u.1 w)) ∧
      (∀ u : Iic T, Measurable[ℱ u.1] (fun w => U w u)) ∧ (∀ w, ∀ u : Iic T, Integrable (fun v : Iic T => U w v) ((occupationTimeMeasure T).restrict {v | v ≤ u})) ∧
      ∃ hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T (driftCorrectedProcess (fun u w => brownianVectorEval u.1 w) U) Q, ∃ (f : Fin 2 → elementaryIntegralDomain ℱ T Q)
        (I : Fin 2 → Fin 2 → Iic T → (ι → C(ℝ≥0, ℝ)) → ℝ)
        (A M J : Fin 2 → (ι → C(ℝ≥0, ℝ)) → ℝ), (∀ j, ∀ᵐ z ∂timeProbabilityMeasure T Q, (f j).1 z = stoppedIntervalIntegrand (fun v w => deriv (r j) ((x + brownianVectorEval v w) (p j 1) -
                (x + brownianVectorEval v w) (p j 0))) (σ j) (τ j) z.1 z.2) ∧ (∀ j k, IsContinuousBrownianIntegral hβ (p j k) (f j) (I j k)) ∧
        (∀ j w, M j w = I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w) ∧ (∀ j w, Integrable (fun v : Iic T => deriv (r j) (d j w v) * (U w v (p j 1) - U w v (p j 0)))
            ((occupationTimeMeasure T).restrict {v | σ j w < v ∧ v ≤ τ j w}) ∧ A j w = stoppedDriftFunctional ⟨r j, hr j⟩ (d j w)
            ⟨fun v => U w v (p j 1) - U w v (p j 0), ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 1)).comp (U w).continuous).sub
                ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 0)).comp (U w).continuous)⟩
            (σ j w) ⟨τ j w, hστ j w⟩) ∧ (∀ j w, Integrable (fun v : Iic T => deriv (deriv (r j)) (d j w v))
            ((occupationTimeMeasure T).restrict {v | σ j w < v ∧ v ≤ τ j w}) ∧ J j w = stoppedItoFunctional ⟨r j, hr j⟩ (d j w)
            (σ j w) ⟨τ j w, hστ j w⟩) ∧ (∀ j, MemLp (A j) 2 Q ∧ MemLp (M j) 2 Q ∧ MemLp (J j) 2 Q) ∧ (∀ᵐ w ∂Q, ∀ j, J j w = A j w + M j w) ∧ (∀ j, Integrable (M j) Q ∧ (∫ w, M j w ∂Q) = 0) ∧
        (∀ j, (∀ w, Integrable (fun v : Iic T => (deriv (r j) (d j w v)) ^ 2) ((occupationTimeMeasure T).restrict {v | σ j w < v ∧ v ≤ τ j w})) ∧
          Integrable (fun w => ∫ v : Iic T in {v | σ j w < v ∧ v ≤ τ j w}, (deriv (r j) (d j w v)) ^ 2 ∂occupationTimeMeasure T) Q ∧ Integrable (fun w => (M j w) ^ 2) Q ∧
          (∫ w, (M j w) ^ 2 ∂Q) = 2 * ∫ w, (∫ v : Iic T in {v | σ j w < v ∧ v ≤ τ j w}, (deriv (r j) (d j w v)) ^ 2 ∂occupationTimeMeasure T) ∂Q) ∧ Integrable (fun w => M 0 w * M 1 w) Q ∧
        (∫ w, M 0 w * M 1 w ∂Q) = 0 ∧ Integrable (fun w => J 0 w * J 1 w) Q ∧ Integrable (fun w => feynmanKacWeight D T x w * (J 0 w * J 1 w)) μ ∧
        Integrable (fun w => (A 0 w + M 0 w) * (A 1 w + M 1 w)) Q ∧ (∫ w, feynmanKacWeight D T x w * (J 0 w * J 1 w) ∂μ) / Z.toReal = ∫ w, (A 0 w + M 0 w) * (A 1 w + M 1 w) ∂Q := by
  classical
  let B : Iic T → (ι → C(ℝ≥0, ℝ)) → EuclideanSpace ℝ ι := fun u w => brownianVectorEval u.1 w
  let d := fun (j : Fin 2) (w : ι → C(ℝ≥0, ℝ)) => (⟨fun v : Iic T => (x + B v w) (p j 1) - (x + B v w) (p j 0), by
      change Continuous (fun v : Iic T => (x (p j 1) + w (p j 1) v.1) - (x (p j 0) + w (p j 0) v.1))
      fun_prop⟩ : C(Iic T, ℝ))
  let H : Fin 2 → ℝ≥0 → (ι → C(ℝ≥0, ℝ)) → ℝ := fun j v w => deriv (r j) ((x + brownianVectorEval v w) (p j 1) - (x + brownianVectorEval v w) (p j 0))
  have hkernel j : Continuous (fun y : EuclideanSpace ℝ ι => deriv (r j) ((x + y) (p j 1) - (x + y) (p j 0))) := ((hr j).continuous_deriv (by norm_num)).comp (by fun_prop)
  have hHc j w : Continuous (fun u : Iic T => H j u.1 w) := (hkernel j).comp (FeynmanKacRegularityAux.vectorPathOn T w).continuous
  have hH j : IsContinuousAdaptedOn ℱ T μ (H j) := ⟨fun u => (hkernel j).measurable.comp (hB.adapted u), Filter.Eventually.of_forall (hHc j)⟩
  choose Cr hCr hrb using hrbound
  have hfirst j z : |deriv (r j) z| ≤ Cr j := (le_add_of_nonneg_right (abs_nonneg _)).trans (hrb j z)
  have hHbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ v : Iic T, ∀ w, |H j v.1 w| ≤ C := by
    refine ⟨∑ j, Cr j, Finset.sum_nonneg (fun j _ => hCr j), ?_⟩
    intro j v w
    exact (hfirst j _).trans (Finset.single_le_sum (fun k _ => hCr k) (Finset.mem_univ j))
  obtain ⟨hZ, hzpos, hzfin, hall, hpot, hweight, _, _, hQ, hμQ, hQμ, _L, U, _, hU, hmeas, _, _, _, _, hUt, hβ⟩ :=
    feynmanKac_density_and_brownian_provider μ ℱ T hT D hB x
  let Q := feynmanKacTilt μ D T ⟨x, hZ⟩
  let : IsProbabilityMeasure Q := hQ
  have hUa u : Measurable[ℱ u.1] (fun w => U w u) := (hmeas u).2
  have hHQ j : IsContinuousAdaptedOn ℱ T Q (H j) := ⟨(hH j).1, hQμ.ae_le (hH j).2⟩
  obtain ⟨C, hC, hbound⟩ := hHbound
  obtain ⟨f, I, hf, hI, _⟩ := exists_stopped_pair_integrals hβ p H hHQ C hC hbound σ τ hσ hτ
  let M := fun j w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w
  have hMdef j w : M j w = I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w := rfl
  let DU := fun j w => (⟨fun v : Iic T => U w v (p j 1) - U w v (p j 0), ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 1)).comp (U w).continuous).sub
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 0)).comp (U w).continuous)⟩ : C(Iic T, ℝ))
  let A := fun j w => stoppedDriftFunctional ⟨r j, hr j⟩ (d j w) (DU j w) (σ j w) ⟨τ j w, hστ j w⟩
  let J := fun j w => stoppedItoFunctional ⟨r j, hr j⟩ (d j w) (σ j w) ⟨τ j w, hστ j w⟩
  have hHnative j u w : H j u.1 w = deriv (r j) (d j w u) := rfl
  have hpair j : p j 1 ≠ p j 0 := by
    intro he
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd (hp (a₁ := (j, 1)) (a₂ := (j, 0)) he))
  -- Apply stopped Itô to these same drift, Brownian and masked integral versions.
  have hstopped j := stopped_ito_difference_of_bounded_integrand B
    (fun w => (FeynmanKacRegularityAux.vectorPathOn T w).continuous) U hUa hβ
    (r j) (hr j) (x (p j 1) - x (p j 0)) (p j 1) (p j 0) (hpair j)
    (d j) (fun w u => by
      change (x (p j 1) + B u w (p j 1)) - (x (p j 0) + B u w (p j 0)) = _
      ring) (H j) (hHQ j) (hHnative j) (Cr j) (hCr j) (fun _ _ => hfirst j _)
    (σ j) (τ j) (hσ j) (hτ j) (hστ j) (f j) (hf j) (I j 1) (I j 0) (hI j 1) (hI j 0)
  have hdecomp j : ∀ᵐ w ∂Q, J j w = A j w + M j w := by
    filter_upwards [(hstopped j).2] with w hw
    rw [hMdef]
    exact hw
  -- Assemble the moments on these same drift and stopped integral versions.
  obtain ⟨CU, hCU, hbU⟩ := feynmanKac_log_gradient_coordinate_bound μ ℱ T D hB
  have hUbound w u i : |U w u i| ≤ CU := by rw [hU]; exact hbU _ tsub_le_self _ i
  obtain ⟨hAint, hLp, hMmean, hsq, hMM, hMMzero, hJJ, hAJ, hproduct⟩ :=
    stopped_pair_moments_of_decomposition hβ p hp U hUa CU hCU hUbound
      H hHQ hHc Cr hCr (fun j _ _ => hfirst j _) σ τ hσ hτ f I hf hI
      A J (fun _ _ => rfl) hdecomp
  have hweighted := feynmanKacTilt_integral μ ℱ T D hB ⟨x, hZ⟩
    (fun w => J 0 w * J 1 w) hJJ
  refine ⟨hZ, hzpos, hzfin, hQ, hμQ, hQμ, hall, hpot, hweight, U, hU, hUa, hUt,
    hβ, f, I, A, M, J, hf, hI, hMdef, ?_, ?_, hLp, ae_all_iff.mpr hdecomp,
    hMmean, ?_, hMM, hMMzero, hJJ, hweighted.1, hAJ, hweighted.2.trans hproduct⟩
  · intro j w
    refine ⟨?_, rfl⟩
    simpa only [hHnative, Set.Ioc] using hAint j w
  · exact fun j w => ⟨((hstopped j).1 w).1, rfl⟩
  · simpa only [hHnative, Set.Ioc] using hsq

end PathLaws
end
